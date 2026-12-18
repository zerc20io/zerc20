// SPDX-License-Identifier: MIT
pragma solidity 0.8.37;

import {Script, console} from "forge-std/Script.sol";
import {VmSafe} from "forge-std/Vm.sol";
import {stdJson} from "forge-std/StdJson.sol";
import {AccessManager} from "@openzeppelin/contracts/access/manager/AccessManager.sol";
import {ICertManager} from "nitro-validator/ICertManager.sol";
import {NitroValidator} from "nitro-validator/NitroValidator.sol";
import {UUPSUpgradeable} from "@openzeppelin/contracts-upgradeable/proxy/utils/UUPSUpgradeable.sol";
import {AttesterRegistry} from "../src/AttesterRegistry.sol";
import {CommitmentLedger} from "../src/CommitmentLedger.sol";
import {Verifier} from "../src/Verifier.sol";
import {ProtocolDeployer} from "./ProtocolDeployer.sol";

/// @title AddAttesterRegistry
/// @notice Puts the attester registry in place on a chain that deployments/<chainId>.json names, whose ledger and
///         Verifier are older than it:
///
///   forge script script/AddAttesterRegistry.s.sol --rpc-url $RPC_URL --broadcast --private-key $PRIVATE_KEY
///
///   ATTESTER_PCR0S comma-separated PCR0s (0x, 48 bytes) of the attester images a registry made here allows
///
/// The broadcaster must be the deployment's deployer, whose CREATE3 namespace puts the registry where Deploy does. It
/// deploys the validator of attestation documents, the registry, owned by the AccessManager and allowing the images
/// from its start, and the implementations of the ledger and the Verifier that name it. Nothing asks the registry
/// yet, so enclaves register with it first. It goes live by the admin's calls, in one AccessManager multicall: both
/// upgrades, from which on every proof needs a registered attester's signature, then the roles of Deploy. A
/// broadcaster who is an admin with no delay sends that call. For an admin with a delay the script returns two, and
/// logs them: `schedule` to send first, and `execute` once the delay has passed and an attester is registered.
/// A broadcast writes the new addresses into deployments/<chainId>.json: the two implementations are the ones the
/// proxies run once the admin's calls are through.
contract AddAttesterRegistry is Script, ProtocolDeployer {
    using stdJson for string;

    struct Added {
        address nitroValidator;
        // The block the registry is created after, from which its events are read; zero where it stood already.
        uint256 registryStartBlock;
        address registry;
        address registryImpl;
        address ledgerImpl;
        address verifierImpl;
        // What an admin with a delay sends to the AccessManager, `schedule` first; empty once the broadcaster has
        // sent the calls itself.
        bytes schedule;
        bytes execute;
    }

    function run() external returns (Added memory a) {
        string memory file = string.concat(vm.projectRoot(), "/deployments/", vm.toString(block.chainid), ".json");
        // forge-lint: disable-next-line(unsafe-cheatcode) the deployment it adds to
        string memory json = vm.readFile(file);
        a = add(
            json.readString(".deploySalt"),
            json.readAddress(".deployer"),
            AccessManager(json.readAddress(".accessManager")),
            Verifier(json.readAddress(".verifier")),
            CommitmentLedger(json.readAddress(".ledger")),
            vm.envBytes("ATTESTER_PCR0S", ",")
        );
        if (a.schedule.length != 0) {
            console.log("from the admin, to the AccessManager", json.readAddress(".accessManager"), "with no value:");
            console.log("first");
            console.logBytes(a.schedule);
            console.log("then, once its delay has passed and an attester is registered");
            console.logBytes(a.execute);
        }
        if (!vm.isContext(VmSafe.ForgeContext.ScriptBroadcast)) return a;
        vm.writeJson(vm.toString(a.nitroValidator), file, ".nitroValidator");
        vm.writeJson(vm.toString(a.registry), file, ".attesterRegistry");
        if (a.registryStartBlock != 0) {
            vm.writeJson(vm.toString(a.registryStartBlock), file, ".attesterRegistryStartBlock");
        }
        vm.writeJson(vm.toString(a.registryImpl), file, ".attesterRegistryImpl");
        vm.writeJson(vm.toString(a.ledgerImpl), file, ".ledgerImpl");
        vm.writeJson(vm.toString(a.verifierImpl), file, ".verifierImpl");
    }

    function add(
        string memory salt,
        address expectedDeployer,
        AccessManager manager,
        Verifier verifier,
        CommitmentLedger ledger,
        bytes[] memory images
    ) public returns (Added memory a) {
        deploySalt = salt;
        _broadcastAs(expectedDeployer);
        a.registry = _instanceAddress("AttesterRegistry");
        if (a.registry.code.length == 0) {
            a.registryStartBlock = block.number;
            a.nitroValidator = address(_nitroValidator(address(manager)));
            a.registryImpl = _code(abi.encodePacked(type(AttesterRegistry).creationCode, abi.encode(a.nitroValidator)));
            _proxy(
                "AttesterRegistry",
                a.registryImpl,
                abi.encodeCall(AttesterRegistry.initialize, (address(manager), images))
            );
        } else {
            a.nitroValidator = address(AttesterRegistry(a.registry).validator());
            a.registryImpl = _code(abi.encodePacked(type(AttesterRegistry).creationCode, abi.encode(a.nitroValidator)));
        }
        a.ledgerImpl = _code(abi.encodePacked(type(CommitmentLedger).creationCode, abi.encode(a.registry)));
        a.verifierImpl = _code(abi.encodePacked(type(Verifier).creationCode, abi.encode(a.registry)));

        address certificates = address(NitroValidator(a.nitroValidator).certManager());
        address[] memory targets = new address[](6);
        bytes[] memory calls = new bytes[](6);
        (targets[0], calls[0]) = (address(ledger), abi.encodeCall(UUPSUpgradeable.upgradeToAndCall, (a.ledgerImpl, "")));
        (targets[1], calls[1]) =
        (address(verifier), abi.encodeCall(UUPSUpgradeable.upgradeToAndCall, (a.verifierImpl, "")));
        (targets[2], calls[2]) =
        (address(manager), _role(a.registry, AttesterRegistry.allowImage.selector, OPERATOR_ROLE));
        (targets[3], calls[3]) =
        (address(manager), _role(a.registry, AttesterRegistry.revokeImage.selector, PAUSER_ROLE));
        (targets[4], calls[4]) = (address(manager), _role(certificates, ICertManager.revokeCert.selector, PAUSER_ROLE));
        (targets[5], calls[5]) = (address(manager), _role(certificates, ICertManager.revokeCerts.selector, PAUSER_ROLE));

        bytes[] memory schedule = new bytes[](calls.length);
        bytes[] memory execute = new bytes[](calls.length);
        for (uint256 i; i < calls.length; ++i) {
            schedule[i] = abi.encodeCall(AccessManager.schedule, (targets[i], calls[i], 0));
            execute[i] = abi.encodeCall(AccessManager.execute, (targets[i], calls[i]));
        }
        (bool admin, uint32 delay) = manager.hasRole(manager.ADMIN_ROLE(), deployer);
        if (admin && delay == 0) {
            manager.multicall(execute);
        } else {
            a.schedule = abi.encodeCall(manager.multicall, (schedule));
            a.execute = abi.encodeCall(manager.multicall, (execute));
        }
        vm.stopBroadcast();
    }

    function _role(address target, bytes4 selector, uint64 role) private pure returns (bytes memory) {
        bytes4[] memory selectors = new bytes4[](1);
        selectors[0] = selector;
        return abi.encodeCall(AccessManager.setTargetFunctionRole, (target, selectors, role));
    }
}
