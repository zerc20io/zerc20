// SPDX-License-Identifier: MIT
pragma solidity 0.8.37;

import {CborElement, LibCborElement} from "nitro-validator/CborDecode.sol";
import {NitroValidator} from "nitro-validator/NitroValidator.sol";

/// @dev The image a `DevNitroValidator`'s documents measure: no enclave's.
// forge-lint: disable-next-line(unsafe-typecast)
bytes constant DEV_PCR0 = abi.encodePacked(bytes32("zerc20 dev enclave"), bytes16(0)); // the name fits 32 bytes

/// @dev Takes any document, unsigned, as made now: a PCR0 followed by the document's user data. Tests, and a local
///      chain, whose attester has no enclave to make a real one.
contract DevNitroValidator {
    function validateAttestationWithHints(bytes memory attestationTbs, bytes memory, bytes memory)
        external
        view
        returns (NitroValidator.Ptrs memory doc)
    {
        doc.timestamp = uint64(block.timestamp) * 1000;
        doc.pcrs = new CborElement[](32);
        doc.pcrs[0] = LibCborElement.toCborElement(0x40, 0, 48);
        doc.userData = LibCborElement.toCborElement(0x40, 48, attestationTbs.length - 48);
    }
}

/// @dev The document a `DevNitroValidator` takes as `attester`'s, of the image `DEV_PCR0`.
function devDocument(address attester) pure returns (bytes memory) {
    return abi.encodePacked(DEV_PCR0, attester);
}
