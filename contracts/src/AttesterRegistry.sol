// SPDX-License-Identifier: MIT
pragma solidity 0.8.37;

import {Initializable} from "@openzeppelin/contracts-upgradeable/proxy/utils/Initializable.sol";
import {Ownable2StepUpgradeable} from "@openzeppelin/contracts-upgradeable/access/Ownable2StepUpgradeable.sol";
import {UUPSUpgradeable} from "@openzeppelin/contracts-upgradeable/proxy/utils/UUPSUpgradeable.sol";
import {EIP712Upgradeable} from "@openzeppelin/contracts-upgradeable/utils/cryptography/EIP712Upgradeable.sol";
import {ECDSA} from "@openzeppelin/contracts/utils/cryptography/ECDSA.sol";
import {CborElement, LibCborElement} from "nitro-validator/CborDecode.sol";
import {LibBytes} from "nitro-validator/LibBytes.sol";
import {NitroValidator} from "nitro-validator/NitroValidator.sol";

/// @title AttesterRegistry
/// @dev UUPS proxy; future implementations must retain this namespace. Upgrades are owner-only.
/// @notice The attesters: keys held by AWS Nitro Enclaves that run an allowed image, which re-checks the witness of
///         every statement it signs. Every proof the protocol takes needs an attester's EIP-712 signature over the
///         same statement beside it, so a broken proof system alone moves nothing.
///         Anyone registers a key, with the attestation document its enclave made for it: the owner chooses which
///         images sign, never which enclaves, so no operator can refuse a user a signature that the user's own
///         enclave would give.
contract AttesterRegistry layout at erc7201("zerc20.storage.AttesterRegistry")
    is
    Initializable,
    Ownable2StepUpgradeable,
    UUPSUpgradeable,
    EIP712Upgradeable
{
    using LibBytes for bytes;
    using LibCborElement for CborElement;

    /// @dev A PCR0 is a SHA-384 digest.
    uint256 private constant PCR0_LENGTH = 48;
    /// @dev keccak256 of 48 zero bytes: what an enclave started in debug mode measures, whatever its image. Its
    ///      host reads its memory, so it is never an image.
    bytes32 private constant DEBUG_IMAGE = keccak256(new bytes(PCR0_LENGTH));
    /// @dev How old a document registers a key: long enough to send it by hand to a slow chain, and short enough
    ///      that a key registers only while its enclave most likely still runs.
    uint256 private constant MAX_DOCUMENT_AGE = 60 minutes;

    /// @custom:oz-upgrades-unsafe-allow state-variable-immutable
    NitroValidator private immutable VALIDATOR;

    /// @dev Complete project-owned storage. Append new fields at the end only.
    /// @custom:storage-location erc7201:zerc20.storage.AttesterRegistry
    struct RegistryStorage {
        // The images whose enclaves sign, by keccak256 of their PCR0.
        mapping(bytes32 image => bool) images;
        // The image each registered key's enclave runs; zero for a key never registered.
        mapping(address attester => bytes32 image) imageOf;
    }

    RegistryStorage private _registryStorage;

    event ImageAllowed(bytes32 indexed image, bytes pcr0);
    event ImageRevoked(bytes32 indexed image);
    event AttesterRegistered(address indexed attester, bytes32 indexed image);

    error ZeroAddress();
    error InvalidPcr0();
    error UnknownImage(bytes32 image);
    error NoAttesterKey();
    error StaleDocument(uint256 madeAt);
    error UnauthorizedAttestation(address signer);

    /// @custom:oz-upgrades-unsafe-allow constructor
    constructor(NitroValidator validator_) {
        require(address(validator_) != address(0), ZeroAddress());
        VALIDATOR = validator_;
        _disableInitializers();
    }

    /// @param pcr0s The images allowed from the start: their enclaves register before anything asks the registry,
    ///        so a Verifier that turns to it finds its attesters there.
    function initialize(address owner_, bytes[] calldata pcr0s) external initializer {
        __Ownable_init(owner_);
        __EIP712_init("zERC20 Attester", "1");
        for (uint256 i; i < pcr0s.length; ++i) {
            _allowImage(pcr0s[i]);
        }
    }

    // ---- views ---------------------------------------------------------------------------------

    /// @notice Checks a document's signature and its certificates up to the AWS Nitro root.
    function validator() external view returns (NitroValidator) {
        return VALIDATOR;
    }

    function imageAllowed(bytes32 image) external view returns (bool) {
        return _registryStorage.images[image];
    }

    /// @notice The image `attester`'s enclave runs, allowed now or not; zero for a key never registered.
    function imageOf(address attester) external view returns (bytes32) {
        return _registryStorage.imageOf[attester];
    }

    /// @notice Whether `attester` signs now: registered, by an enclave whose image is allowed.
    function isAttester(address attester) public view returns (bool) {
        RegistryStorage storage $ = _registryStorage;
        return $.images[$.imageOf[attester]];
    }

    /// @notice Reverts unless `signature` is an attester's, over the EIP-712 struct hash `statement` in this
    ///         contract's domain.
    /// @dev One domain for every statement, since each is a struct of its own type. A statement needs no nonce:
    ///      what it authorizes happens once, by the nullifiers it spends or the root state it leaves.
    function check(bytes32 statement, bytes calldata signature) external view {
        address signer = ECDSA.recover(_hashTypedDataV4(statement), signature);
        require(isAttester(signer), UnauthorizedAttestation(signer));
    }

    // ---- images --------------------------------------------------------------------------------

    /// @notice Allow the image that measures `pcr0`: whatever its enclaves sign counts from now on, so its source
    ///         is what stands beside every proof.
    function allowImage(bytes calldata pcr0) external onlyOwner {
        _allowImage(pcr0);
    }

    function _allowImage(bytes calldata pcr0) private {
        bytes32 image = keccak256(pcr0);
        require(pcr0.length == PCR0_LENGTH && image != DEBUG_IMAGE, InvalidPcr0());
        _registryStorage.images[image] = true;
        emit ImageAllowed(image, pcr0);
    }

    /// @notice Revoke an image, e.g. one found to sign what it should not: every key registered for it stops
    ///         counting at once, whoever runs its enclave. Stop-only, so it can be instant.
    /// @dev No single key can be revoked: that would let its caller pick which enclaves sign.
    function revokeImage(bytes32 image) external onlyOwner {
        _registryStorage.images[image] = false;
        emit ImageRevoked(image);
    }

    // ---- attesters -----------------------------------------------------------------------------

    /// @notice Register the key an enclave of an allowed image holds, with the attestation document the enclave
    ///         made for it: `attestationTbs` and `signature` as the validator's `decodeAttestationTbs` gives them, and
    ///         the inverse hints of the document's signature. The document's certificates must be in the
    ///         validator's cache already.
    /// @dev The document names the key in `user_data`, as its 20-byte address. An image puts nothing else there,
    ///      so a document of an allowed image always names a key that only its enclave holds.
    ///      A key lives only in its enclave's memory, so registering one again changes nothing, and a document
    ///      needs no nonce.
    function register(bytes memory attestationTbs, bytes calldata signature, bytes calldata hints)
        external
        returns (address attester)
    {
        NitroValidator.Ptrs memory doc = VALIDATOR.validateAttestationWithHints(attestationTbs, signature, hints);
        CborElement pcr0 = doc.pcrs[0];
        require(!pcr0.isNull() && pcr0.length() == PCR0_LENGTH, InvalidPcr0());
        bytes32 image = attestationTbs.keccak(pcr0.start(), PCR0_LENGTH);
        RegistryStorage storage $ = _registryStorage;
        require($.images[image], UnknownImage(image));

        uint256 madeAt = doc.timestamp / 1000; // a document's time is in milliseconds
        require(madeAt <= block.timestamp && block.timestamp < madeAt + MAX_DOCUMENT_AGE, StaleDocument(madeAt));
        require(doc.userData.length() == 20, NoAttesterKey());
        // casting to 'bytes20' is safe because the slice is 20 bytes long
        // forge-lint: disable-next-line(unsafe-typecast)
        attester = address(bytes20(attestationTbs.slice(doc.userData.start(), 20)));
        $.imageOf[attester] = image;
        emit AttesterRegistered(attester, image);
    }

    function _authorizeUpgrade(address) internal override onlyOwner {}
}
