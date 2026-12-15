#!/usr/bin/env python3
"""Freshness check for the generated completeness-direction perm modules.

Each generator in GENS emits one or more Lean modules from other Lean sources, so any input
can move. A mirror that is not regenerated keeps compiling against old text. This script runs
each generator into a shadow tree and compares the output with the committed module byte
for byte, which is the right signal because each output is wholly a function of its inputs.
It exits 1 if any module is stale, missing, or its generator fails.
"""
import glob
import os
import subprocess
import sys
import tempfile

ROOT = os.environ.get("SPECIE_ROOT", os.getcwd())

GENS = [
    ("ci/lean/gen_perm_raw_complete.py",
     ["formal/Specie/Block/PermToGen.lean", "formal/Specie/Block/GenToRaw.lean",
      "formal/Specie/Block/PermRawComplete.lean"],
     ["Gen/GenPermRaw.lean", "Gen/GenPermConnect.lean", "Gen/GenPerm.lean", "Gen/GenPermConnectBase.lean"]
     + ["Gen/GenPermConnectBeg%d.lean" % k for k in range(4)]
     + ["Gen/GenPermConnectEnd%d.lean" % k for k in range(4)]
     + ["Gen/GenPermConnectPart.lean"]),
    ("ci/lean/gen_perm_raw_carried.py",
     ["formal/Specie/Block/PermRawCarried.lean"],
     ["Machines/BlockPermLift.lean", "Machines/ExpandLiftRaw.lean"]),
    ("ci/lean/gen_anchor_sat.py",
     ["formal/Specie/Machines/AnchorSat.lean"],
     ["Machines/AuthorizationModP.lean"]),
    ("ci/lean/gen_anchors_of.py",
     ["formal/Specie/Machines/AnchorsOf.lean"],
     ["Machines/AnchorSat.lean", "Machines/ColBuilder.lean"]),
    ("ci/lean/gen_env_of.py",
     ["formal/Specie/Machines/EnvOf.lean"],
     ["Machines/LayoutInstance.lean", "Machines/LayoutJoint.lean", "Machines/ColBuilder.lean"]),
    ("ci/lean/gen_ledger.py",
     ["formal/Specie/Machines/GateLedger.lean"],
     ["Machines/AuthorizationModP.lean"]),
    ("ci/lean/gen_modpremises.py",
     ["formal/Specie/Machines/ModPremisesOf.lean"],
     ["Machines/AuthorizationModP.lean"]),
    ("ci/lean/gen_hold_sat.py",
     ["formal/Specie/Machines/HoldSat.lean", "formal/Specie/HoldSatResidual.txt"],
     ["Machines/AuthorizationModP.lean", "Machines/ColBuilder.lean"]),
    ("ci/lean/gen_pub_weld.py",
     ["formal/Specie/Machines/PubWeldSat.lean"],
     ["Machines/AuthorizationModP.lean"]),
    ("ci/lean/gen_bit_sat.py",
     ["formal/Specie/Machines/BitSat.lean"],
     ["Machines/AuthorizationModP.lean"]),
    ("ci/lean/gen_bundles_from_proofs.py",
     ["formal/Specie/Machines/BundlesFromProofs.lean"],
     []),
    ("ci/lean/gen_bits_at.py",
     ["formal/Specie/Machines/BitsAtWitness.lean"],
     []),
    ("ci/lean/gen_bits_of.py",
     ["formal/Specie/Machines/BitsOf.lean"],
     []),
    ("ci/lean/gen_bools_of.py",
     ["formal/Specie/Machines/BoolsOf.lean"],
     []),
    ("ci/lean/gen_col_built.py",
     ["formal/Specie/Block/ColBuilt.lean"],
     []),
    ("ci/lean/gen_hold_guards_of.py",
     ["formal/Specie/Machines/HoldGuardsOf.lean"],
     []),
    ("ci/lean/gen_op_excl.py",
     ["formal/Specie/Machines/OpExcl.lean"],
     []),
    ("ci/lean/gen_owed_of.py",
     ["formal/Specie/Machines/OwedOf.lean"],
     []),
    ("ci/lean/gen_range_of.py",
     ["formal/Specie/Block/RangeOf.lean"],
     []),
    ("ci/lean/gen_range_witness.py",
     ["formal/Specie/Block/RangeWitness.lean"],
     []),
    ("ci/lean/gen_wit_cond.py",
     ["formal/Specie/Machines/WitnessCond.lean"],
     []),
    ("ci/lean/gen_witness_complete.py",
     ["formal/Specie/Machines/WitnessComplete.lean"],
     []),
    ("ci/lean/gen_witness_input.py",
     ["formal/Specie/Machines/WitnessInput.lean"],
     []),
    ("ci/lean/gen_witness_of.py",
     ["formal/Specie/Machines/WitnessOf.lean"],
     []),
    ("ci/lean/gen_witness_perm.py",
     ["formal/Specie/Machines/WitnessPerm.lean"],
     []),
    ("ci/lean/gen_wit_bool.py",
     ["formal/Specie/Gen/WitnessBool.lean"],
     []),
    ("ci/lean/gen_deriv_from_ledger.py",
     ["formal/Specie/Gen/DerivFromLedger.lean"],
     []),
    ("ci/lean/gen_air_columns.py",
     ["formal/Specie/Gen/AirColumns.lean"],
     []),
    ("ci/lean/gen_pub_of_block.py",
     ["formal/Specie/Gen/PubOfBlock.lean"],
     []),
    ("ci/lean/gen_def_bridge.py",
     ["formal/Specie/Machines/DefBridge.lean"]
     + ["formal/Specie/Machines/DefBridge%d.lean" % i for i in range(8)]
     + ["formal/Specie/DefBridgeResidual.txt"],
     ["Machines/AuthorizationModP.lean", "Machines/ColBuilder.lean"]),
]

failed = []
for gen, targets, inputs in GENS:
    genp = os.path.join(ROOT, gen)
    if not os.path.exists(genp):
        print("FAIL: generator %s is missing" % gen); failed += targets; continue
    missing = [t for t in targets if not os.path.exists(os.path.join(ROOT, t))]
    if missing:
        for t in missing:
            print("FAIL: %s is missing" % t)
        failed += missing; continue
    with tempfile.TemporaryDirectory() as td:
        shadow = os.path.join(td, "formal", "Specie")
        os.makedirs(shadow)
        # Mirror formal/Specie with its subfolders (Machines/, Gen/, Block/, ...). Never symlink a
        # generator's own targets: it would write through the link into the real tree and compare the
        # file with itself, so any change would pass.
        src_root = os.path.join(ROOT, "formal", "Specie")
        target_rel = set(os.path.relpath(os.path.join(ROOT, t), src_root) for t in targets)
        for dirpath, _, files in os.walk(src_root):
            rel_dir = os.path.relpath(dirpath, src_root)
            os.makedirs(os.path.join(shadow, rel_dir), exist_ok=True)
            for f in files:
                rel = os.path.normpath(os.path.join(rel_dir, f))
                if rel in target_rel:
                    continue
                os.symlink(os.path.join(dirpath, f), os.path.join(shadow, rel))
        for sub in ("ci", "conformance", "formal/extracted", "prover/validity/src"):
            real = os.path.join(ROOT, sub)
            if os.path.exists(real):
                link = os.path.join(td, sub)
                os.makedirs(os.path.dirname(link), exist_ok=True)
                if not os.path.exists(link):
                    os.symlink(real, link)
        missing_in = [n for n in inputs
                      if not os.path.exists(os.path.join(ROOT, "formal/Specie", n))]
        if missing_in:
            print("FAIL: %s names inputs that do not exist: %s" % (gen, missing_in))
            failed += targets
            continue
        r = subprocess.run([sys.executable, "-I", genp],
                           env=dict(os.environ, SPECIE_ROOT=td),
                           capture_output=True, text=True)
        if r.returncode != 0:
            print("FAIL: %s refused to run against the current sources" % gen)
            print((r.stdout + r.stderr)[-2000:])
            failed += targets; continue
        for tgt in targets:
            committed = open(os.path.join(ROOT, tgt)).read()
            fp = os.path.join(shadow, os.path.relpath(os.path.join(ROOT, tgt), src_root))
            if not os.path.exists(fp):
                print("FAIL: %s did not emit %s" % (gen, tgt)); failed.append(tgt); continue
            fresh = open(fp).read()
            if fresh == committed:
                print("OK: %s matches %s (%d lines)" % (tgt, gen, committed.count("\n")))
                continue
            print("FAIL: %s is STALE -- regenerate with %s" % (tgt, gen))
            cl, fl = committed.splitlines(), fresh.splitlines()
            print("  committed %d lines, fresh %d lines" % (len(cl), len(fl)))
            shown = 0
            for i in range(max(len(cl), len(fl))):
                a = cl[i] if i < len(cl) else "<missing>"
                b = fl[i] if i < len(fl) else "<missing>"
                if a != b:
                    print("  line %d:\n    committed: %s\n    fresh    : %s"
                          % (i + 1, a[:150], b[:150]))
                    shown += 1
                    if shown >= 4:
                        print("  ... (further differences suppressed)")
                        break
            failed.append(tgt)

if failed:
    print("\n%d generated module(s) stale: %s" % (len(failed), ", ".join(failed)))
    sys.exit(1)
print("\nall generated perm-completeness modules are fresh")
sys.exit(0)
