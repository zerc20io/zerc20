// SPDX-License-Identifier: MIT
pragma solidity 0.8.37;

import {Test} from "forge-std/Test.sol";
import {AccessManager} from "@openzeppelin/contracts/access/manager/AccessManager.sol";
import {ERC1967Utils} from "@openzeppelin/contracts/proxy/ERC1967/ERC1967Utils.sol";
import {UUPSUpgradeable} from "@openzeppelin/contracts-upgradeable/proxy/utils/UUPSUpgradeable.sol";
import {AttesterRegistry} from "../src/AttesterRegistry.sol";
import {CommitmentLedger} from "../src/CommitmentLedger.sol";
import {Verifier} from "../src/Verifier.sol";
import {AddAttesterRegistry} from "../script/AddAttesterRegistry.s.sol";
import {CREATE3_FACTORY, CREATE3_FACTORY_CODE} from "../script/Create3Factory.sol";
import {Deploy} from "../script/Deploy.s.sol";
import {ProtocolDeployer} from "../script/ProtocolDeployer.sol";
import {ICertManager} from "nitro-validator/ICertManager.sol";
import {NitroValidator} from "nitro-validator/NitroValidator.sol";
import {DEV_PCR0} from "./mocks/DevNitroValidator.sol";

/// @dev The deployment is Deploy's, with its ledger and Verifier put back on implementations that name another
///      registry: they stand in for the ones older than the registry. The script runs under a salt of its own,
///      where no registry is yet.
contract AddAttesterRegistryTest is Test {
    // forge-lint: disable-next-line(unsafe-typecast)
    bytes constant NEW_PCR0 = abi.encodePacked(bytes32("a later image"), bytes16(0)); // the name fits 32 bytes
    AttesterRegistry constant NONE = AttesterRegistry(address(0xDEAD));
    Deploy.Deployment d;
    AccessManager m;

    function setUp() public {
        vm.etch(CREATE3_FACTORY, CREATE3_FACTORY_CODE);
        d = new Deploy().deploy("test.add", false);
        m = AccessManager(d.accessManager);
        address oldLedger = address(new CommitmentLedger(NONE));
        address oldVerifier = address(new Verifier(NONE));
        vm.startPrank(d.deployer);
        m.execute(d.ledger, abi.encodeCall(UUPSUpgradeable.upgradeToAndCall, (oldLedger, "")));
        m.execute(d.verifier, abi.encodeCall(UUPSUpgradeable.upgradeToAndCall, (oldVerifier, "")));
        vm.stopPrank();
    }

    function _add() internal returns (AddAttesterRegistry.Added memory) {
        return _add(new AddAttesterRegistry(), d.deployer);
    }

    function _add(AddAttesterRegistry script, address deployer) internal returns (AddAttesterRegistry.Added memory) {
        bytes[] memory images = new bytes[](1);
        images[0] = NEW_PCR0;
        return script.add("test.added", deployer, m, Verifier(d.verifier), CommitmentLedger(d.ledger), images);
    }

    function test_onlyTheDeployerAddsSinceAnothersRegistryIsNotAtTheDeploymentsAddress() public {
        AddAttesterRegistry script = new AddAttesterRegistry();
        vm.expectPartialRevert(ProtocolDeployer.NotTheDeployer.selector);
        _add(script, address(0xBAD));
    }

    /// @dev What the script deploys stands before any admin call: a registry the AccessManager owns, which takes the
    ///      enclaves of the named image.
    function _assertDeployed(AddAttesterRegistry.Added memory a) internal view {
        AttesterRegistry registry = AttesterRegistry(a.registry);
        assertTrue(a.registry != d.attesterRegistry && a.registry.code.length != 0);
        assertEq(registry.owner(), address(m));
        assertEq(a.registryStartBlock, block.number);
        assertEq(address(registry.validator()), a.nitroValidator);
        assertTrue(registry.imageAllowed(keccak256(NEW_PCR0)));
        assertFalse(registry.imageAllowed(keccak256(DEV_PCR0)));
    }

    function _assertAdded(AddAttesterRegistry.Added memory a) internal view {
        _assertDeployed(a);
        assertEq(address(uint160(uint256(vm.load(d.ledger, ERC1967Utils.IMPLEMENTATION_SLOT)))), a.ledgerImpl);
        assertEq(address(uint160(uint256(vm.load(d.verifier, ERC1967Utils.IMPLEMENTATION_SLOT)))), a.verifierImpl);
        assertEq(address(Verifier(d.verifier).registry()), a.registry);
        assertEq(address(CommitmentLedger(d.ledger).registry()), a.registry);
        assertEq(m.getTargetFunctionRole(a.registry, AttesterRegistry.allowImage.selector), 1);
        assertEq(m.getTargetFunctionRole(a.registry, AttesterRegistry.revokeImage.selector), 2);
        address certificates = address(NitroValidator(a.nitroValidator).certManager());
        assertEq(m.getTargetFunctionRole(certificates, ICertManager.revokeCert.selector), 2);
        assertEq(m.getTargetFunctionRole(certificates, ICertManager.revokeCerts.selector), 2);
        assertEq(m.getTargetFunctionRole(certificates, ICertManager.unrevokeCert.selector), m.ADMIN_ROLE());
    }

    function test_aPauserRevokesACertificateAtOnceAndOnlyTheAdminTakesItBack() public {
        ICertManager certificates = NitroValidator(_add().nitroValidator).certManager();
        address pauser = makeAddr("pauser");
        vm.prank(d.deployer);
        m.grantRole(2, pauser, 0);
        bytes32 id = keccak256("a zonal certificate");

        vm.startPrank(pauser);
        m.execute(address(certificates), abi.encodeCall(ICertManager.revokeCert, (id)));
        assertTrue(certificates.isRevoked(id));
        vm.expectRevert();
        m.execute(address(certificates), abi.encodeCall(ICertManager.unrevokeCert, (id)));
        vm.stopPrank();

        vm.prank(d.deployer);
        m.execute(address(certificates), abi.encodeCall(ICertManager.unrevokeCert, (id)));
        assertFalse(certificates.isRevoked(id));
    }

    function test_anAdminWithNoDelaySendsTheCallsItself() public {
        AddAttesterRegistry.Added memory a = _add();
        assertEq(a.schedule.length, 0);
        assertEq(a.execute.length, 0);
        _assertAdded(a);
    }

    function test_anAdminWithADelaySchedulesThenExecutesWhatTheScriptReturns() public {
        address gov = makeAddr("governance");
        vm.startPrank(d.deployer);
        m.grantRole(m.ADMIN_ROLE(), gov, 1 days);
        m.revokeRole(1, d.deployer);
        m.revokeRole(2, d.deployer);
        m.renounceRole(m.ADMIN_ROLE(), d.deployer);
        vm.stopPrank();

        AddAttesterRegistry.Added memory a = _add();
        _assertDeployed(a);
        assertEq(address(Verifier(d.verifier).registry()), address(NONE)); // nothing asks it yet

        vm.startPrank(gov);
        (bool ok,) = address(m).call(a.execute);
        assertFalse(ok); // not scheduled
        (ok,) = address(m).call(a.schedule);
        assertTrue(ok);
        (ok,) = address(m).call(a.execute);
        assertFalse(ok); // not ready
        vm.warp(block.timestamp + 1 days);
        (ok,) = address(m).call(a.execute);
        assertTrue(ok);
        vm.stopPrank();
        _assertAdded(a);
    }
}
