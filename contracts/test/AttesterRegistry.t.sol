// SPDX-License-Identifier: MIT
pragma solidity 0.8.37;

import {OwnableUpgradeable} from "@openzeppelin/contracts-upgradeable/access/OwnableUpgradeable.sol";
import {ERC1967Proxy} from "@openzeppelin/contracts/proxy/ERC1967/ERC1967Proxy.sol";
import {stdJson} from "forge-std/StdJson.sol";
import {CborElement, LibCborElement} from "nitro-validator/CborDecode.sol";
import {NitroValidator} from "nitro-validator/NitroValidator.sol";
import {AttesterRegistry} from "../src/AttesterRegistry.sol";
import {DEV_PCR0, devDocument} from "./mocks/DevNitroValidator.sol";
import {ProtocolTest} from "./utils/ProtocolTest.sol";

contract AttesterRegistryTest is ProtocolTest {
    bytes32 constant DEV_IMAGE = keccak256(DEV_PCR0);
    // forge-lint: disable-next-line(unsafe-typecast)
    bytes constant OTHER_PCR0 = abi.encodePacked(bytes32("another image"), bytes16(0)); // the name fits 32 bytes

    function test_anyoneRegistersTheKeyOfAnAllowedImagesEnclave() public {
        address key = makeAddr("enclave key");
        assertFalse(registry.isAttester(key));

        vm.expectEmit(address(registry));
        emit AttesterRegistry.AttesterRegistered(key, DEV_IMAGE);
        vm.prank(alice); // not the owner, nor the enclave's operator
        assertEq(registry.register(devDocument(key), "", ""), key);
        assertTrue(registry.isAttester(key));
        assertEq(registry.imageOf(key), DEV_IMAGE);

        // A second document of the same enclave leaves its key as it is.
        vm.prank(bob);
        registry.register(devDocument(key), "", "");
        assertTrue(registry.isAttester(key));
    }

    function test_aDocumentOfAnImageNotAllowedRegistersNothing() public {
        address key = makeAddr("enclave key");
        bytes memory document = abi.encodePacked(OTHER_PCR0, key);
        vm.expectRevert(abi.encodeWithSelector(AttesterRegistry.UnknownImage.selector, keccak256(OTHER_PCR0)));
        registry.register(document, "", "");

        registry.allowImage(OTHER_PCR0);
        registry.register(document, "", "");
        assertEq(registry.imageOf(key), keccak256(OTHER_PCR0));
    }

    function test_aDocumentMustNameA20ByteKey() public {
        // An image that leaves user data empty, or puts something else there, attests no signing key.
        vm.expectRevert(AttesterRegistry.NoAttesterKey.selector);
        registry.register(DEV_PCR0, "", "");
        vm.expectRevert(AttesterRegistry.NoAttesterKey.selector);
        registry.register(abi.encodePacked(DEV_PCR0, bytes32(uint256(1))), "", "");
    }

    function test_onlyADocumentMadeWithinTheLastHourRegisters() public {
        uint64 made = 1_800_000_000;
        vm.warp(made);
        address key = makeAddr("enclave key");
        bytes memory document = devDocument(key);

        _validatorAnswers(_ptrs((made + 1) * 1000, 48)); // a second ahead of the chain
        vm.expectRevert(abi.encodeWithSelector(AttesterRegistry.StaleDocument.selector, made + 1));
        registry.register(document, "", "");

        _validatorAnswers(_ptrs(made * 1000, 48));
        vm.warp(made + 60 minutes);
        vm.expectRevert(abi.encodeWithSelector(AttesterRegistry.StaleDocument.selector, made));
        registry.register(document, "", "");
        vm.warp(made + 60 minutes - 1);
        registry.register(document, "", "");
        assertTrue(registry.isAttester(key));
    }

    function test_aDocumentWithoutAFullPcr0RegistersNothing() public {
        bytes memory document = devDocument(makeAddr("enclave key"));
        NitroValidator.Ptrs memory doc = _ptrs(uint64(block.timestamp) * 1000, 48);
        doc.pcrs[0] = LibCborElement.toCborElement(0xf6, 0, 0); // null
        _validatorAnswers(doc);
        vm.expectRevert(AttesterRegistry.InvalidPcr0.selector);
        registry.register(document, "", "");
        _validatorAnswers(_ptrs(uint64(block.timestamp) * 1000, 32)); // a SHA-256 digest
        vm.expectRevert(AttesterRegistry.InvalidPcr0.selector);
        registry.register(document, "", "");
    }

    function test_theOwnerAllowsImagesButNeverADebugEnclaves() public {
        vm.prank(alice);
        vm.expectRevert(abi.encodeWithSelector(OwnableUpgradeable.OwnableUnauthorizedAccount.selector, alice));
        registry.allowImage(OTHER_PCR0);

        // A debug enclave measures zeros whatever it runs, and its host reads its memory.
        vm.expectRevert(AttesterRegistry.InvalidPcr0.selector);
        registry.allowImage(new bytes(48));
        vm.expectRevert(AttesterRegistry.InvalidPcr0.selector);
        registry.allowImage(new bytes(32));

        vm.expectEmit(address(registry));
        emit AttesterRegistry.ImageAllowed(keccak256(OTHER_PCR0), OTHER_PCR0);
        registry.allowImage(OTHER_PCR0);
        assertTrue(registry.imageAllowed(keccak256(OTHER_PCR0)));
    }

    function test_revokingAnImageStopsEveryKeyOfItAndOnlyThose() public {
        address other = makeAddr("other image's key");
        registry.allowImage(OTHER_PCR0);
        registry.register(abi.encodePacked(OTHER_PCR0, other), "", "");

        vm.prank(alice);
        vm.expectRevert(abi.encodeWithSelector(OwnableUpgradeable.OwnableUnauthorizedAccount.selector, alice));
        registry.revokeImage(DEV_IMAGE);

        vm.expectEmit(address(registry));
        emit AttesterRegistry.ImageRevoked(DEV_IMAGE);
        registry.revokeImage(DEV_IMAGE);
        assertFalse(registry.isAttester(attester));
        assertTrue(registry.isAttester(other));
        vm.expectRevert(abi.encodeWithSelector(AttesterRegistry.UnknownImage.selector, DEV_IMAGE));
        registry.register(devDocument(makeAddr("late key")), "", "");

        // Its keys stay recorded, so allowing the image again takes them back without their documents.
        registry.allowImage(DEV_PCR0);
        assertTrue(registry.isAttester(attester));
    }

    function test_aKeyNeverRegisteredIsNoAttester() public view {
        assertEq(registry.imageOf(alice), bytes32(0));
        assertFalse(registry.imageAllowed(bytes32(0)));
        assertFalse(registry.isAttester(alice));
    }

    /// @dev A document whose PCR0 is its first `pcr0Length` bytes and whose user data is the 20 bytes after 48.
    function _ptrs(uint64 timestamp, uint256 pcr0Length) private pure returns (NitroValidator.Ptrs memory doc) {
        doc.timestamp = timestamp;
        doc.pcrs = new CborElement[](32);
        doc.pcrs[0] = LibCborElement.toCborElement(0x40, 0, pcr0Length);
        doc.userData = LibCborElement.toCborElement(0x40, 48, 20);
    }

    function _validatorAnswers(NitroValidator.Ptrs memory doc) private {
        vm.mockCall(
            address(registry.validator()),
            abi.encodeWithSelector(NitroValidator.validateAttestationWithHints.selector),
            abi.encode(doc)
        );
    }
}

/// @notice A document an AWS Nitro enclave made, through the validator as it is deployed: the registry reads the same
///         fields from it as from an attester's, a PCR0 and a signing key's address as user data.
contract AttesterRegistryNitroTest is ProtocolTest {
    using stdJson for string;

    /// A transaction's gas limit on Ethereum.
    uint256 constant TRANSACTION_GAS = 1 << 24;

    function test_anEnclavesOwnDocumentRegistersItsKeyWithinOneTransactionsGas() public {
        // forge-lint: disable-next-line(unsafe-cheatcode) the fixture
        string memory json = vm.readFile(string.concat(vm.projectRoot(), "/test/fixtures/nitro-attestation.json"));
        address key = json.readAddress(".attester");
        bytes memory pcr0 = json.readBytes(".pcr0");
        vm.warp(json.readUint(".madeAt") + 1);

        NitroValidator validator = _nitroValidator(address(this));
        bytes[] memory images = new bytes[](1);
        images[0] = pcr0;
        AttesterRegistry real = AttesterRegistry(
            address(
                new ERC1967Proxy(
                    address(new AttesterRegistry(validator)),
                    abi.encodeCall(AttesterRegistry.initialize, (address(this), images))
                )
            )
        );
        bytes memory tbs = json.readBytes(".attestationTbs");
        bytes memory signature = json.readBytes(".signature");
        bytes memory hints = json.readBytes(".hints");

        // The validator takes a document only once it holds every certificate above it.
        vm.expectRevert();
        real.register(tbs, signature, hints);
        bytes[] memory certificates = json.readBytesArray(".certificates");
        for (uint256 i; i < certificates.length; ++i) {
            (bool cached,) = address(validator.certManager()).call(certificates[i]);
            assertTrue(cached);
        }

        vm.prank(alice);
        uint256 gas = gasleft();
        assertEq(real.register(tbs, signature, hints), key);
        gas -= gasleft();
        assertTrue(real.isAttester(key));
        assertEq(real.imageOf(key), keccak256(pcr0));
        // The call's execution, as this EVM prices it. A transaction pays 0.6M more for its 32 kB of calldata, and
        // 1.4M more where modular exponentiation costs what Osaka charges for it.
        assertLt(gas, TRANSACTION_GAS - 2_500_000);

        // The same document, an hour on, is too old, whatever its certificates say.
        vm.warp(json.readUint(".madeAt") + 60 minutes);
        vm.expectRevert(abi.encodeWithSelector(AttesterRegistry.StaleDocument.selector, json.readUint(".madeAt")));
        real.register(tbs, signature, hints);
    }
}
