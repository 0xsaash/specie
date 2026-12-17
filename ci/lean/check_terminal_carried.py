#!/usr/bin/env python3
"""Pin the conditions the terminal completeness theorem still carries as hypotheses.

The terminal statement is `Specie.Block.ClassComplete.modPremises_of_valid`: for a valid block there
is a class C such that, given `ClassCarried C ...`, the trace at C's shape satisfies `ModPremises`.
What the statement still assumes is exactly the fields of `structure ClassCarried`. This check pins
that list: a new field must be declared with a category, a removed field must be recorded as
derived, and the terminal theorem's `ValidBlock` hypothesis count is pinned at 1.
Fold-side totality (any verifying block proof aggregates) is a separate layer and not covered.
"""
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
SRC = os.path.join(ROOT, "formal/Specie/Block/ClassComplete.lean")
STRUCT = "ClassCarried"
THEOREM = "modPremises_of_valid"

CARRIED = {
        "public inputs":     [],
    "gate bundles":      [],
    "perm / lane":       [],
    "ring history":      [],
}
PIN_TOTAL = 0

KNOWN_VACUOUS = (
    "NO KNOWN VACUITY SOURCE LEFT in the carried list: the batch welds (`BatchMsg` 12 + `Sig` 12) are DERIVED, `Specie.Machines.LayoutJoint.ppAll` carries the batch schedule, and the batch builder defects are fixed. "
    "Satisfiability of the whole hypothesis set (V, the pins, `canon_main` together) is NOT proved; `canon_failing` alone is satisfiable at the zero witness (`RangeWitness`), the combination with real blocks is exercised only by the fixtures."
)
PIN_VALIDBLOCK = 1

DERIVED = {
    "canon_failing": "DERIVED: the last residue of `canon_main`. Every built column is bounded by a generated lemma (`CanonRange`), the segment / limb / batch-weight accumulators by counting arguments (`CanonEnv.hq`, `hq1`, `lim`, `geo`, `hw`), and `c5025` "
                     "(the running vsize total) at the block level (`Specie.Block.PayloadAll.c5025_range`). `ClassCarried` has no fields.",
    "canon_main": "DERIVED except for the residue `canon_failing`: `Specie.Block.CanonMainOf.canon_main_at`. Every unbuilt column is the free cell (`Specie.Block.ColUnbuilt.col_unbuilt_all`, at any index), a field element by `CanonEnv.fval` "
                  "(`Specie.Block.CanonEnvOf.canonEnv_of` from `SelCanon` of the block's record, `selCanon_of_layers`); every built column `canon_certify.py` certifies (1356 of 1438) has a generated range / bit lemma "
                  "(`Specie.Machines.CanonRange.canon_cN`, assembled by `Specie.Block.CanonMain.canon_col`). The base-fee family needed no model change and no `baseFee < p` premise: the exact-integer model equals the prover's cell "
                  "(`builder_basefee_check.sh`, parent base fee 3e9 > p). The amount / segment accumulators (`c527..532`, `c538..541`, `c4826..4828`, `c4373`, `c5024..5027`, `c5388`) are bounded by counting segments (`CanonEnv.hq`, `hq1`) and by the u32 amount limbs of a segment start (`SelCanonG.ino01_lt`). `c5025` (the running vsize total) is proved at the block level, `Specie.Block.PayloadAll.c5025_range`: it is monotone and its final value is `Σ vsize <= 7300 * 2 * segs` (`Specie.Block.PayloadRows.vsacc_total`, `Specie.Block.PubCanonAll.count_bound`). What remains, carried as `canon_failing` (every `failCols` column except `c5025`), is the fee-product and batch-schedule residue.",
    "sig_welds": "DERIVED (`Specie.Block.BatchSigOf.sig_stmt_of_block`): the 12 `Sig` welds. `BatchSigA..E`: the three chain perms and `E = chainFrom` (`E_eq`), the ends fold `LEFT` and the pk leaf (`left_fold`, `cpk_out`), the 16 XMSS levels on the auth rows (`xmss_levels`), the group's root is the signature's XMSS root = the coin's owner by `hsw` (`group_root`), "
                 "`RSDL` is the real-group-gated fold of the roots (`BatchSigC.rsd_weld`) and the block's owner digest is the fold of `deleteOwners` (`sig_weld`). Needs the eight batch perms honestly wired and the record's XMSS lanes (= `withSig`). "
                 "Found on the way: `XM_IPERM` (7911) was not in the perm carrier, so its output cells were 0 in the construction (`gen_witness_perm.py` `ALSO_CARRIED`).",
    "batch_welds": "SPLIT: the 12 `BatchMsg` welds are DERIVED (`Specie.Block.BatchMsgOf.msg_stmt_of_block`, from `BatchMsgA..E`: the sponge / packed-word registers are the base-4 words and their `P`-fold, `MSDL` is the `IS_REAL`-gated fold, a real group's message is what its signature verifies, the block's message leaves are one `Protocol.message` per input); "
                  "the 12 `Sig` welds remain as `sig_welds`. The batch preprocessed schedule (cols 43..52) was added to `ppAll`, and four batch-builder defects were fixed first (`LEFT` advance, `WACC` / `TACC` / `MACC` resets).",
    "matured_known": "MOVED FROM A BODY CONDITION TO A RING STATEMENT (a STRENGTHENING of content, recorded as such): `Specie.Machines.MaturedKnown.RingKnown` -- every commitment `ringPop ctx.ring ht` can pop, at EVERY height, is some coin's commitment -- "
                     "is the bare hypothesis `hring_known`; the body's own `matured_known` follows from it and `Specie.Protocol.ValidBlock.matured_from_ring` (`Specie.Machines.MaturedKnown.matured_known_of_ring`). Coverage of the endpoint chain: `ring_known_of_inv` -- the ring model "
                     "(`RingModel.ringPopM`) of any `RingInv` ring satisfies it, `ringInv_genesis` / `ringInv_next` carry `RingInv` along the chain (`ring_known_genesis`, `ring_known_next`); the abstract-context reading (any `Ring`, any `ringPop`) is the hypothesis itself, not dropped. "
                     "The ASSUMPTIONS entry `hring_known` is the relocated assumption: it is NOT a carried field any more, but it is still an assumption of the terminal theorem.",
    "lane_msg": "`Specie.Block.LaneMsgOf.lane_msg_of_block`: DERIVED. `DIGACC` along a transaction's block is the `PZ` fold of `signedWords` from `Specie.Protocol.ValidBlock.seed` (`DigWordsA..L`: reset only on the first "
                "delete, the row-1 event on every input / output position with the commit leaf or the change word, the lock tail's mint / chain id / amount word on the last output's host rows 2 / 3 / 4, "
                "the register's chain id on row 2, no host event on a spend), hence `dig_spend` / `dig_lock` / `dig_reg`; `TXMSG` on row `s + 18` is the first delete's `MSG` load held through the block "
                "(`LaneMsgA`), and the lane segments are exactly the last outputs of spends and the tails of locks / registers (`LaneMsgB`). Needs the perm blocks (`hperm`, with `canon_main`) and the "
                "four instantiation pins `hdom` / `hfork` / `hlot` / `same_txMessage` (see ASSUMPTIONS). No ValidBlock field.",
    "lane_open": "RESHAPED into `lane_msg` (the digest-fidelity statement `TXMSG(s+18) = tx_message(DIGACC(s+2))` at every lane segment): the 12 open `pp35` load gates follow from it plus gates the "
                 "construction already proves (`Specie.Block.LaneOpenOf.laneOpen_construct`: `LaneModNO` -> `Specie.Machines.MsgLaneLift.lane_liftNO` -> the fold-step lemmas of `MsgLaneNO`, which never use the open gates). "
                 "`lane_msg` is NOT circular with the lane gates; its discharge is the digest-fidelity block (`DIGACC = dig tx`) plus `same_txMessage`.",
    "pcanon": "`Specie.Block.PubCanonProof.pubCanon_of`: header roots through `htree` (`cw_merkle`: a depth-30 root is a `PZ` output), emission through `emission_def` (`Specie.Block.PubCanonAll.emission_range`), the amount-limb sums through the segment "
              "count (`count_bound`, `sum_map_le`), the payload through `hpay` (`payload_range`), the digests as `PZ` folds, the maturation words through `matured_known`. The residue is the bare premise `hpr` (`PubRangePremises`).",
    "welds": "SPLIT: 28 of the 52 public-input welds are proved (`TxSumsWeld` 4, `StateWeld` 24); the remaining 24 (`Sig`, `BatchMsg`) are carried as `batch_welds`, the named batch-side interface obligation (see KNOWN_VACUOUS).",
    "accRest": "`Specie.Block.PayloadAll.accRest_B`: the payload-length weld on the construction. `c5025` accumulates each transaction's vsize at its end window "
               "(`window_sum` over the windows, `Specie.Block.AcbRows1.acc_last`, constant over the padding), `c5388` counts the releases (`release_total`), and past "
               "the segments no window or release is open. Needs the bare premise `hpay` (the declared payload length is the structural length formula).",
    "matRest": "`Specie.Block.MatRestAll.matRest_B`: the six maturation gates on the construction. The op-2 segments are exactly `cb .. cb+m-1` (`MatRestC`), so "
               "`PREVMAT` / `MAT2ACC` have closed forms by induction (`MatRestB`), the rail leaf on a matured commit row is the popped commitment "
               "(`MatRestD`, from the consumed `matured_known` lanes), and the welds read off `pubValsOf`'s `mcb0` / `mcb1` / `has2mat`. "
               "Needs the bare premise `hmat2` (at most two matured commitments).",
    "derivRest": "`Specie.Block.DerivRestAll.derivRest_B`: all 24 `DerivGatesRest` gates (bit/excl/cb/scb2/rel insert flags, STXE set/off/last, the ten 16-bit "
                 "reconstructions, nin0, base-fee lo/hi, slktx_next, fdlo, txend weld) proved on the construction from the record facts. The base-fee "
                 "pair reads `Specie.Protocol.ValidBlock.base_fee` through `ProtocolFormulas.baseFeeNext_def` and `Specie.Block.BaseFeeRows.native_eq`; the parent's occupancy "
                 "pair is now `auxOf`'s (`H.payloadLen` / `H.blockLoad` of `ctx.parentBody`). Needs the bare premise `hpbf`.",
    "R": "`Specie.Block.ClassComplete.resC_trivial`: every list in `ResidualsC` is empty (each field's gates were discharged one by one), so the bundle holds of any trace.",
    "lane_mod": "REPLACED by the narrower `lane_open` (`Specie.Block.LaneAssemble.LaneOpen`): `laneMod_of` proves 115 of the 139 distinct lane gates "
                "(shifts, pp33 loads, TXMSG loads / holds / run relations, bit booleans, recon, pin, inverse, MWZ boolean) from `LaneSat` / `LaneRange` / `LaneInv`; 24 remain "
                "(12 prodDiff: the pp35 loads; 12 resets).",
    "auth_path_idx": "`Specie.Block.AuthPathIdx.authpath_ogc1`: GIDX, PIDX and BIT are one leaf index read at one level (`SigLanes`), and "
                     "Euclidean halving splits it into half and parity. The signature lanes come from the block's own "
                     "inputs (scheme-specific instantiation `sw`). No ValidBlock field.",
    "hb": "`Specie.Machines.HbAtBlock.hb_rec` at the block (`Specie.Machines.CompletenessAtBlock.hb_B`): 3 boolean columns are built (`c4377`, `c4379`, "
          "`c5384`), the record supplies the `Bits` ones, and `frOf`'s two chains miss the rest (0). No ValidBlock field.",
    "hm3443": "`Specie.Machines.Hm3443.sdigfold_01` at the block (`Specie.Machines.CompletenessAtBlock.hm3443_B`): the op flags are one-hot "
              "(`opPreds_at_block`), segments 0 / 1 are coinbases (`placeRec_at_block`), and the layout keeps pp1 and "
              "pp40-42 on different residues. No ValidBlock field.",
    "expand_perm_block": "`Specie.Gen.PermWindowsOf.perm_premises`: the four perm-block families hold of the trace built over the "
                         "HONEST wiring (`Specie.Gen.WiredInst.honest_wired`, a fixed point), so the terminal statement now "
                         "chooses `wired` instead of quantifying over it. No ValidBlock field.",
    "rail_perm_blocks": "`Specie.Gen.PermWindowsOf.perm_premises` (same instance as `expand_perm_block`).",
    "block_perm_blocks": "`Specie.Gen.PermWindowsOf.perm_premises` (same instance as `expand_perm_block`).",
    "block_perm_blocks2": "`Specie.Gen.PermWindowsOf.perm_premises` (same instance as `expand_perm_block`).",
    "hgd1": "computation on the block's record: `Specie.Machines.CompletenessAtBlock.hgd1_B` from `opPreds_at_block` "
            "(op predicates ARE the row's op type, so the selector sum is one-hot). No ValidBlock field.",
    "hgd2": "computation on the block's record: `hgd2_B` from `scb2_row1_B` (SCB2 is off at row 1 once "
            "2 <= h). No ValidBlock field.",
    "hT": "`Specie.Machines.WrapOf.linkClear_of_group_height`: every class has T = 256C, so row T-1 is a group end. "
          "(A strict `n*256 <= T-1` would be false for every production block, n = C.) No ValidBlock field.",
    "hpos": "`Specie.Block.ClassShape.shape_of_class`: (8C-1)*32 > 0. The class comes from `Specie.Protocol.ValidBlock.capacity`.",
    "hpad": "`Specie.Block.ClassShape.shape_of_class`: (8C-1)*32 < 256C, the 32-row padding tail.",
    "h19": "`Specie.Block.ClassShape.shape_of_class`: h = 32.",
    "h32": "`Specie.Block.ClassShape.shape_of_class`: h = 32.",
    "hT18": "`Specie.Block.ClassShape.shape_of_class`: 256C <= 262144 for C <= 1024.",
    "hscb": "`Env.mixDisj` (pp 6 * SCB2 = 0): `Specie.Machines.PlaceSat.hscb_of` from `PlaceRec.scb2` -- SCB2 fires only on the second "
            "coinbase segment. A condition on the chosen assignment, satisfied by the record, never carried.",
}


ASSUMPTIONS = {
    "BC": "`SelCanonA.BodyCanon H body`: the decoder fact that the body's words and amounts are field elements (coins, matured commitments, releases), a decoder fact of the same kind as `hB`.",
    "TC": "`SelCanonD.TxCn body`: every transaction's input / output counts are at most 32 and its `feeMax` / `expiry` are `u32` (the wire fields' ranges; the counts are also `hmaxio`).",
    "hSig": "`SelCanonE.SigCn (sigsOf sw body)`: every scheme witness is `WellFormed` (its words are field elements) with a 16-bit leaf index -- a fact about the signature decoder, the companion of `hsw`.",
    "hst": "`SelCanonC.SCan st`: every word of the parent state is a field element. A chain-history fact of the same kind as `hpbf` (the state is a Merkle-tree image of canonical leaves); discharge = induction over the chained blocks.",
    "R0": "`SelCanonD.RestCn rest0`: the caller's base record has canonical lanes (it is the caller's own witness input, chosen from the decoded body).",
    "hsw": "`hsw : SigVerify owner m sig -> VerifyReconstructed PZ owner m (sw sig)`: the scheme witness `sw` of a verifying signature reconstructs to the verified message. With `sw = id` at the DecodeIntegration instantiation this is `id` (the signature IS the witness). With `sw != id` it is a REAL obligation on the scheme witness map.",
    "hring_known": "`Specie.Machines.MaturedKnown.RingKnown H ringPop ctx.ring`: every commitment the context's ring can pop (at any height) is the commitment of some coin -- the ring-history fact `matured_known` was a condition on the body; it is stated here at the ring (quantified over every height: a strengthening) "
                   "and the body's version is derived with `Specie.Protocol.ValidBlock.matured_from_ring`. Discharge at the chain: `Specie.Machines.MaturedKnown.ring_known_of_inv` from the chained invariant `RingInv` (`ringInv_genesis`, `ringInv_next`).",
    "hdom": "`Q.DOM_DIGEST = 1397773400` (`0x53505458`, ASCII \"SPTX\"): the digest domain tag the AIR's seed carries as limb 0 (a constant pin; compare `check_lean_consts`).",
    "hfork": "`Q.forkIdAt hdr.height = 0`: the AIR HARDCODES the digest seed's fork cells to zero (`c5488 = c5489 = 0`), while the model's seed reads `Q.forkIdAt height`. This pin declares the coupling: the instantiation's fork schedule must yield zero at the block's height for the AIR's `DIGACC` to equal the protocol's `dig`. A real obligation on the instantiation, not a tautology.",
    "hlot": "`lastOutTag Q = Specie.Machines.LockAuth.lastOutW`: the protocol's change-word tag (`Q.DOM_LAST_OUTPUT` in limb 0) is the constant word the AIR's change-word perm block takes (a constant pin).",
    "same_txMessage": "`H.txMessage = Specie.Machines.MsgLane.txMessage E P` with `E = Specie.Machines.ExpandLiftRaw.EZ`, `P = PZ` (`Specie.Block.BlockComposition.lean:333`, `same_txMessage`): the protocol's message expansion IS the trace's lane model (`digest_w24::expand_seed_to_message`). Instantiation pin; at the corpus' `H` it is the conformance fact the KATs check.",
    "F": "`CapacityFormula H`: the capacity-load formula the class is read from (a protocol-constant pin).",
    "hmax": "`Q.MAX_BLOCK_LOAD = 512`: a constant pin (check_lean_consts).",
    "hmaxcb": "`Q.MAXCB <= 2`: a constant pin.",
    "V": "THE `ValidBlock` hypothesis (counted by PIN_VALIDBLOCK).",
    "hHP": "`H.P` IS the Poseidon2 compression `PZ`: the instantiation pin (the corpus' `same_hash`).",
    "hB": "`Specie.Machines.DecodeRefinement.BodyRanges body`: the decoder's slot ranges (CAPACITY = 2^30), a decoder fact.",
    "hCS": "`H.coinbaseSalt height k = PZ [height] [k]`: the coinbase salt formula (the salt perms' inputs); a formula identity "
           "of the instantiation, checkable against the salt KATs.",
    "hmat0": "the matured preimage lanes of `rest0` -- the carried `matured_known`, consumed (the terminal chooses `rest0` from "
             "the ring history's coins).",
    "hfree": "THE FREE-SLOT PREMISE: every live state map during the block (`Specie.Machines.WitnessFold.liveBefore`, for every position) has an empty "
             "slot below 2^30. The witness path of every segment that is not a state op (coinbase, lock, register, padding) runs "
             "through such a slot. It is NOT `Specie.Protocol.ValidBlock.inserts_empty` (which asserts emptiness at the SPECIFIC matured / released "
             "slots the block writes); this asserts only that SOME empty slot exists. A capacity fact, not a construction condition. "
             "DISCHARGE ROUTE (planned): derivable from the supply / slot bound -- the number of live coins is bounded by the total "
             "supply over the minimum coin, far below 2^30 -- once that bound is written; until then it is a premise.",
    "htree": "`H.treeRoot s = Specie.Machines.Merkle.merkle PZ 30 s` for every state: the instantiation's tree commitment IS the depth-30 Poseidon2 "
             "Merkle root (the endpoints' `tree_is_merkle`).",
    "hcap": "`Q.CAPACITY <= 2^30`: every recorded slot is inside the depth-30 tree (a constant pin, with the decoder's `hB`).",
    "hamax": "`Q.A_MAX = 4294967295`: the largest amount is the 32-bit maximum (a constant pin, checked by `check_lean_consts`; the endpoints' `hamax`).",
    "hmaxio": "`Q.MAX_INPUTS = 32 and Q.MAX_OUTPUTS = 32`: the per-transaction input / output caps (constant pins, `check_lean_consts`; the endpoints' `hmaxio`). They bound the counters the `Cap` bit decomposition covers.",
    "hu32": "every transaction's `expiry` is a `u32` (`<= 4294967295`): the wire field's range, the same kind of decoder fact as `hB` (the AIR's 16-bit limb comparison needs it).",
    "hhpos": "the block height is non-negative (`0 <= hdr.height`): a `u64` on the wire; the AIR splits it into 16-bit limbs.",
    "hpbf": "the PARENT's base fee is at least `F_FEE = 2` (`2 <= ctx.parent.baseFee`): the base-fee gates divide by and clamp from it, and `base_fee_next` only "
            "keeps a chain at or above the floor from a parent that is already there. A chain-history fact about the parent header, of the same kind as "
            "`matured_known`; discharge = induction over the chained headers (genesis base fee is the floor, `base_fee_next` clamps to `[2, 2^32-1]`).",
    "hmat2": "the block has at most two matured commitments (`body.matured.length <= 2`): the proof's `has2_mat` / `mcb1` public inputs record only the first two. "
             "A ring fact (a block pops the parent's coinbase outputs at one slot, and `MAXCB = 2`); discharge = `matured_from_ring` plus the ring's per-slot bound.",
    "hpay": "the declared payload length equals the structural formula the circuit accumulates: `payloadLen body.words = 13 + (1 + has2) * 56 + sum of per-tx vsize "
            "+ 152 * releases` (the wire-length model). It cannot be a `ProtocolFormulas` field because it relates `words` to the decoded body, i.e. mentions the decoder. "
            "Discharge = the body grammar's byte count (`decode` round trip) for a valid block.",
    "hpr": "`PubRangePremises`: the parent header's base fee is a `u32`; the parent body's payload length and block load are below p; the block's own `block_load` is below p "
           "(derivable from `block_load = max(total_inputs, ceil(segs/8))` once that is a `ProtocolFormulas` field); the caller's aux fee digest is canonical (the network limbs are now `Q.netId`'s, set by `auxOf`: `aux_net` was REMOVED from `hpr`, replaced by the constant pin `hnetid`). "
           "Chain-history / caller facts of the same kind as `hpbf`; discharge = induction over the chained headers plus the aux builder.",
    "hnetid": "`0 <= Q.netId <= 4294967295`: the network id is a `u32` (a constant pin; with it `auxOf` supplies the network limbs and `aux_net` is no longer an input).",
    "hbf0": "the header base fee is non-negative (`0 <= hdr.baseFee`): the AIR carries it as two 16-bit limbs. Planned discharge: the header's `baseFee` field range (`base_fee_next` clamps to `[F_FEE, BASE_FEE_MAX]`, `BaseFeeNextRelation`).",
    "hbf1": "the header base fee is a `u32` (`hdr.baseFee <= 4294967295`, `BASE_FEE_MAX`): the high limb stays below 2^16. Planned discharge: as `hbf0`.",
    "hform": "`ProtocolFormulas H`: the instantiation's `Prim` formulas (`realizedFee = b * v / 7527`, `vsize` v1/v2/v3, `emission`, `secFee`, `coinbaseSalt`). Planned discharge: unfolding when `H` is instantiated; today `H` is abstract so the AIR's fee derivation cannot be tied to the model's fee without it.",
    "hleaf": "every signature witness's leaf index is below 2^16 (`0 <= leafIndex < 2^16`, the XMSS tree has height 16): `VerifyReconstructed` asserts it of a verifying witness. Planned discharge: from `VerifyReconstructed` once the supplied `sw` is tied to the block's verifying signatures.",
    "hregfee": "`Q.REGISTRATION_FEE = 210000`: the registration fee (a constant pin; it is the `3 * 65536 + 13392` the conservation gates read as the v3 tail).",
    "hhmax": "the block height fits 32 bits (`hdr.height <= 4294967295`): the AIR splits it into two 16-bit limbs, and the emission borrow comparison reconstructs the high limb only below 2^16. Planned discharge: a `u32` height field on the header (the node's `Header.height`); today the model's height is an unbounded `Int`.",
    "hfloor": "`Q.FLOOR = 21000`: the output floor (a constant pin, `check_lean_consts`). Used only to turn `FLOOR <= amount` into `0 <= amount`.",
    "hffee": "`Q.F_FEE = 2`: the fixed release fee (a constant pin, `check_lean_consts`). Used only to bound a release's net amount.",
    "hmatR0": "the matured preimage's hi amount limb is a 16-bit number (`rest0.dINO (j*h) 1 < 2^16` at a matured segment): the preimage the terminal chooses "
              "is a valid coin, so its amount is below 2^32. A ring-history fact, the same kind as `hmat0` (the lo limb is `amount % 2^16`, in range by itself).",
    "hnz": "`no_zero_commit`: no spent coin's commitment is the empty sentinel `ZERO` (a Poseidon2 preimage of the zero word -- a "
           "cryptographic event on a named word of the block, the endpoints' `no_zero_commit`). It is what makes the consumed and "
           "written slots disjoint (`Specie.Block.RailPremises.rail_slot_premises`); `inserts_empty` does NOT cover tx outputs and cannot stand "
           "in for it.",
}
DATA = ["A0", "pl", "ld", "sel", "rest0", "sw"]
PIN_BARE = len(ASSUMPTIONS)


CHAIN_SRC = os.path.join(ROOT, "formal/Specie/Block/ChainComplete.lean")
CHAIN_THEOREM = "modPremises_of_chain"

CHAIN_HISTORY = {
    "V": "THE `ValidBlock` hypothesis (counted by PIN_VALIDBLOCK).",
    "ch": "THE HISTORY: a `Chained` run (every block valid, linked, with its work evidence) ending at the block's entering state.",
    "I0": "`Specie.Machines.ChainInv.HistInv H st0 ring0 coins0` at the history's START: the empty state, ring and coins at genesis (`Specie.Machines.ChainInv.histInv_genesis`).",
    "hpar": "the block's parent IS the history's last header (the block extends the chain).",
    "hring": "the block's ring context IS the history's ring (the block extends the chain).",
    "hbr": "the block's bridge context IS the history's bridge state (the block extends the chain).",
    "hinz": "no spent commitment of THIS block is the empty sentinel: a field of the block's own `Chained.step`, passed through.",
}
CHAIN_NEW = {
    "hdecode": "the model's `decode` IS the checked production decoder `Specie.Block.DecodeGate.decodeCheckedWire` for some structural parse `base`. "
               "ROUTE: `prover/validity/tests/decoder_gate_parity.rs` (production rejects every non-canonical limb of every gated field, "
               "with a mutation control) and the C++ parser's per-field `IsCanonicalWord` (`node/src/tx/transaction.cpp`); the model gate lists "
               "exactly those fields. The `tx_count < p - 1` conjunct inside `BodyGate` is the labelled assumption its docstring records.",
    "hRSc": "the release salt is a CANONICAL word: `forall nf, WCanon (H.releaseSalt nf)`. Only canonicity is used (the release gate of `BodyCanon`). ROUTE: production's salt is a compression output (`h2(nf, [DOM_BRIDGE_SALT, 0^11])`), canonical by `wcanon_PZ`; `RefChainPrim.H` carries a PLACEHOLDER `releaseSalt := ZERO` (no release is emitted on that chain), canonical as well. The pin was first stated as `exists a c, ... = PZ a c`, which that placeholder cannot meet; the weaker form loses nothing the proofs read.",
    "hgen": "`Specie.Block.HeaderRanges.BFOk h0`: the history's FIRST header has a base fee in `[F_FEE, BASE_FEE_MAX]`. ROUTE: the genesis header; the instance pins it (`RefChainPrim` genesis), and `Specie.Block.HeaderRanges.bfOk_of_chained` carries it along the history.",
    "hP3": "`Specie.Block.PayloadOcc.PayloadRootBinds H decode`: for two word lists that DECODE, equal `payloadRoot` gives equal coinbase, transactions and releases. SCOPE, exactly: production's root is the RFC-6962 Merkle hash over the coinbase leaf (`n_out || amount || owner`), the tx wire bytes, and one release leaf per release (statement incl. its slot, then `sha256(witness)`) (`tx_wire.rs` `coinbase_leaf`, `release_leaf`). The MATURED-SLOT section is in no leaf, so injectivity on whole word lists would be FALSE of production, and this pin does not claim it. ROUTE: collision resistance of the root hash plus the injectivity of the strict canonical wire encodings of those items (`decoder_gate_parity.rs`, the round-trip KATs). REDUCTION (HP3 shrink): CONSUMED -- the tip instance (`chain_complete_130`, `genesis_parentOcc`) takes `(hcr : Sha256CR)` and DERIVES `hP3` by `hP3_of_cr hcr`; the generic chain theorem keeps `hP3` as its parameter. The proof is in `formal/instances/RefChainPayloadBinds.lean` (`hP3_of_cr`: `PayloadRootBinds (Htx Qprod) decG` from `Sha256CR`; `hP3_reduction`: `not hP3 -> a SHA-256 collision`, no hypothesis) over `formal/Specie/Block/Sha256CR.lean` (the RFC-6962 forking lemma), `Specie.Block.PayloadLeafInj.lean` (per-kind leaf injectivity, length-class segmentation) and `Specie.Block.PayloadRootBindsOfCR.lean` (`embW` injectivity on 32-byte arrays); the transaction leaf is injective on decoded transactions (`tx_leaf_inj`). Scope unchanged: the matured slots stay in no leaf. The one remaining premise is `Sha256CR` (see CRYPTO_PREMISES).",
    "hP1": "`Specie.Block.PayloadOcc.PayloadLenFormula H decode`: the declared payload length is `payload_vbytes` of the decoded body (`13 + 56 n_cb + sum vsize + 152 n_release`). ROUTE: `state_machine.rs` `payload_vbytes` and the node's `RequiredBaseFee`, pinned by the base-fee KATs; the tip's `htx_payloadLen` is the instance template.",
    "hP2": "`Specie.Block.PayloadOcc.LoadFormula H`: the fee load is `block_load = max(total_inputs, ceil((n_cb + n_in + n_out + n_v2 + n_v3 + n_releases) / 8))`. ROUTE: `state_machine.rs` `block_load`, pinned by the capacity-class and base-fee KATs.",
    "hgenOcc": "`Specie.Block.PayloadOcc.ParentOcc H decode h0`: the history's first header commits only bodies with payload length and load below `p`. ROUTE: the genesis body (empty); an instance proves it, and `parentOcc_of_chained` carries it along the history.",
    "hroom": "`Specie.Block.FreeSlot.Room st` is an input for histories starting at an arbitrary checkpoint. From empty genesis through parent height 16777214, `Specie.Block.ChainComplete.modPremises_from_genesis` derives it from the proved occupancy bound and supplies the free slots.",
    "hA0": "`Specie.Block.PubCanonProof.CW A0.feeDigest`: the caller's auxiliary fee digest is a canonical word. A requirement on the caller's own data `A0` (the network limbs `auxOf` supplies and the aux builder), not on the chain.",
    "hsw": "`Specie.Block.SelCanonOfValid.SigSound SigVerify sw`: verification implies the reconstructed predicate AND well-formedness of the witness. "
           "ROUTE: `Specie.Block.SelCanonOfValid.sigSound_native` for the native verifier (`NativeVerifyAtMsg`).",
}
CHAIN_RESIDUAL = {
    "hhmax": "`hdr.height <= 2^32 - 1`: a TIME-HORIZON pin (2^32 blocks); not derivable from validity, stays a labelled pin.",
}
CHAIN_PINS = ["F", "hmax", "hmaxcb", "hHP", "hCS", "htree", "hcap", "hamax", "hfloor", "hffee", "hmaxio", "hnetid", "hform",
              "hregfee", "hdom", "hfork", "hlot", "same_txMessage"]
CHAIN_DATA = ["A0", "pl", "ld", "sel", "sw"]

CHAIN_DISCHARGED = {
    "BC": "`Specie.Block.DecodeGate.bodyCanon_of_wire`: the decoder gate (`hdecode`) for the wire words; `ValidTx.lock_chain` / `register_chain`, `Specie.Protocol.ValidBlock.cb_salt` / `cb_amounts` and the pins for the derived fields; `ChainInv` for the matured words.",
    "TC": "`Specie.Block.SelCanonOfValid.txCn_of_valid`: a projection of `ValidTx` (counts, fee ceiling, expiry) with the pins `hmaxio` and `hamax`.",
    "hu32": "`Specie.Block.SelCanonOfValid.hu32_of_valid`: `ValidTx.amounts` and `hamax`.",
    "hSig": "`Specie.Block.SelCanonOfValid.sigCn_of_valid`: every listed signature is one `ValidTx.authorized` verifies, so `SigSound` gives it.",
    "hleaf": "`Specie.Block.SelCanonOfValid.hleaf_of_sigCn`: `sigAt` is a listed signature or the class-padding dummy.",
    "hst": "`Specie.Machines.ChainInv.histInv_of_chained`: the state is canonical at every state of a valid history.",
    "hring_known": "`Specie.Machines.ChainInv.hring_known_of_histInv` (`Specie.Machines.MaturedKnown.ring_known_of_inv` from `RingInv`).",
    "hmat0": "`Specie.Machines.MaturedRest.matRest_hmat0`, with `rest0 := Specie.Machines.MaturedRest.matRest H body` and the canonical matured preimages from `Specie.Machines.ChainInv.matured_canon_of_histInv`.",
    "hmatR0": "`Specie.Machines.MaturedRest.matRest_hmatR0` (same instance).",
    "R0": "`Specie.Machines.MaturedRest.matRest_cn` (same instance).",
    "hhpos": "`Specie.Block.HeaderRanges.height_nonneg_of_valid`: `Specie.Protocol.ValidBlock.chain` + `covered` (a linked chain ending at height 0).",
    "hbf0": "`Specie.Block.HeaderRanges.bfOk_step` (the base-fee update is a clamp to `[F_FEE, BASE_FEE_MAX]`).",
    "hbf1": "`Specie.Block.HeaderRanges.bfOk_step`.",
    "hpbf": "`Specie.Block.HeaderRanges.bfOk_of_chained`: induction along the history from the genesis pin `hgen`.",
    "hpr": "narrowed to `hprR`: its `parent_bf` field is `Specie.Block.HeaderRanges.bfOk_of_chained`; the rest is the residual `hprR`.",
    "hpay": "`Specie.Block.PayloadOcc.hpay_of_valid`: `hP1` and `Specie.Protocol.ValidBlock.parses`, with `1 <= n_cb <= MAXCB <= 2`.",
    "hfree": "`Specie.Block.FreeSlot.hfree_of_room`: `hroom` and `Specie.Protocol.ValidBlock.capacity` (at most 4095 state ops, one slot changed per op).",
    "hprR": "`Specie.Block.PayloadOcc.pubRangeRest_of_occ`: the block's own occupancy from `Specie.Protocol.ValidBlock.capacity` and `CapacityFormula` (`occ_of_valid`), the parent's from `parentOcc_of_chained` (`hP3` identifies the parent body with the history's last body), plus `hA0`.",
    "rest0": "chosen: `Specie.Machines.MaturedRest.matRest H body`.",
    "hB": "the decoder gate: `BodyGate` is `BodyRanges`.",
    "hmat2": "the ring's per-slot bound (`RingInv.len`) and `Specie.Protocol.ValidBlock.matured_from_ring`.",
    "hnz": "the block's own `Chained.step` field (`hinz`).",
}
PIN_CHAIN_BARE = len(CHAIN_HISTORY) - 1 + len(CHAIN_NEW) + len(CHAIN_RESIDUAL) + len(CHAIN_PINS)


def chain_binders(text):
    i = text.index("theorem %s" % CHAIN_THEOREM)
    j = text.index(":=", i)
    sig = text[i:j]
    out, depth, k = [], 0, 0
    while k < len(sig):
        ch = sig[k]
        if ch in "([{":
            if depth == 0 and ch == "(":
                m = re.match(r"\(([A-Za-z_][A-Za-z_0-9' ]*?) :", sig[k:])
                if m:
                    out += m.group(1).split()
            depth += 1
        elif ch in ")]}":
            depth -= 1
        k += 1
    return out


def judge_chain(text):
    bad = []
    binders = chain_binders(text)
    known = set(CHAIN_HISTORY) | set(CHAIN_NEW) | set(CHAIN_RESIDUAL) | set(CHAIN_PINS) | set(CHAIN_DATA)
    for n in binders:
        if n in CHAIN_DISCHARGED:
            bad.append("`%s` is recorded as DISCHARGED by the chain theorem but is a binder of it again" % n)
        elif n not in known:
            bad.append("NEW bare argument `%s` of `%s`: declare it in CHAIN_HISTORY / CHAIN_NEW / CHAIN_RESIDUAL / CHAIN_PINS / "
                       "CHAIN_DATA with its route -- an assumption moved into an argument is still an assumption" % (n, CHAIN_THEOREM))
    for n in sorted(known - set(binders)):
        bad.append("`%s` is no longer an argument of `%s`: remove it from its table" % (n, CHAIN_THEOREM))
    bare = [n for n in binders if n in (set(CHAIN_NEW) | set(CHAIN_RESIDUAL) | set(CHAIN_PINS) | (set(CHAIN_HISTORY) - {"V"}))]
    if len(bare) != PIN_CHAIN_BARE:
        bad.append("chain bare hypotheses %d, pinned %d" % (len(bare), PIN_CHAIN_BARE))
    i = text.index("theorem %s" % CHAIN_THEOREM)
    j = text.index(":=", i)
    if len(re.findall(r"\bValidBlock\b", text[i:j])) != 1:
        bad.append("the chain theorem must carry exactly one `ValidBlock` hypothesis")
    if "Chained" not in text[i:j]:
        bad.append("the chain theorem no longer takes a `Chained` history: it is not about histories")
    return bad


def chain_selftest():
    text = open(CHAIN_SRC, encoding="utf-8").read()
    assert not judge_chain(text), "chain baseline must be clean: %s" % judge_chain(text)
    i = text.index("theorem %s" % CHAIN_THEOREM)
    k = text.index("(F : CapacityFormula H)", i)
    assert any("NEW bare argument" in m for m in judge_chain(text[:k] + "(hnew : True) " + text[k:])), "an ADDED chain argument was not caught"
    assert any("DISCHARGED" in m for m in judge_chain(text[:k] + "(hst : True) " + text[k:])), "a discharged premise returning was not caught"
    j = text.index(":=", i)
    nochain = text[:i] + text[i:j].replace("Chained", "Unchained") + text[j:]
    assert judge_chain(nochain), "losing the Chained history was not caught"
    print("selftest (chain): added argument / reintroduced premise / lost history all fire")


def struct_fields(text):
    m = re.search(r"^structure %s\b[^\n]*:= *Prop where\n|^structure %s\b.*?: Prop where\n" % (STRUCT, STRUCT),
                  text, re.M | re.S)
    assert m, "structure %s not found" % STRUCT
    body = text[m.end():]
    end = re.search(r"^\S", body, re.M)
    body = body[:end.start()] if end else body
    return re.findall(r"^  ([A-Za-z_][A-Za-z_0-9']*) :", body, re.M)


def theorem_binders(text):
    """Return the explicit (parenthesised) binder names of the terminal theorem's signature, in order."""
    i = text.index("theorem %s" % THEOREM)
    j = text.index(":=", i)
    sig = text[i:j]
    out, depth, k = [], 0, 0
    while k < len(sig):
        ch = sig[k]
        if ch in "([{":
            if depth == 0 and ch == "(":
                m = re.match(r"\(([A-Za-z_][A-Za-z_0-9' ]*?) :", sig[k:])
                if m:
                    out += m.group(1).split()
            depth += 1
        elif ch in ")]}":
            depth -= 1
        k += 1
    return out


def validblock_count(text):
    i = text.index("theorem %s" % THEOREM)
    j = text.index(":=", i)
    return len(re.findall(r"\bValidBlock\b", text[i:j]))


def measure(text):
    return struct_fields(text), validblock_count(text), theorem_binders(text)


def judge(carried, vb, binders=None):
    want = [n for v in CARRIED.values() for n in v]
    bad = []
    for n in sorted(set(carried) - set(want)):
        bad.append("NEW carried condition `%s`: declare it in CARRIED with a category (or derive it)" % n)
    for n in sorted(set(want) - set(carried)):
        if n not in DERIVED:
            bad.append("`%s` is no longer carried: remove it from CARRIED and record how it is derived "
                       "in DERIVED" % n)
        else:
            bad.append("`%s` is in both CARRIED and DERIVED" % n)
    for n in sorted(set(DERIVED) & set(carried)):
        bad.append("`%s` is recorded as DERIVED but is carried again" % n)
    if len(carried) != len(set(carried)):
        bad.append("a carried field is declared twice")
    if len(carried) != PIN_TOTAL:
        bad.append("carried total %d, pinned %d" % (len(carried), PIN_TOTAL))
    if vb != PIN_VALIDBLOCK:
        bad.append("ValidBlock hypotheses %d, pinned %d: the terminal statement is not form B"
                   % (vb, PIN_VALIDBLOCK))
    if binders is not None:
        known = set(ASSUMPTIONS) | set(DATA)
        for n in binders:
            if n not in known:
                bad.append("NEW bare argument `%s` of the terminal theorem: declare it in ASSUMPTIONS (a hypothesis) or DATA "
                           "(an input) -- an assumption moved out of `%s` into an argument is still an assumption" % (n, STRUCT))
        for n in sorted(set(ASSUMPTIONS) - set(binders)):
            bad.append("`%s` is no longer an argument of the terminal theorem: remove it from ASSUMPTIONS" % n)
        if len([n for n in binders if n in ASSUMPTIONS]) != PIN_BARE:
            bad.append("bare hypotheses %d, pinned %d" % (len([n for n in binders if n in ASSUMPTIONS]), PIN_BARE))
    return bad


def selftest():
    text = open(SRC, encoding="utf-8").read()
    carried, vb, bn = measure(text)
    assert not judge(carried, vb, bn), "baseline must be clean: %s" % judge(carried, vb, bn)
    added = re.sub(r"(^structure %s\b.*?: Prop where\n)" % STRUCT, r"\1  hnew : True\n", text, count=1,
                   flags=re.M | re.S)
    assert added != text and judge(*measure(added)), "an ADDED condition was not caught"
    if carried:
        fld = carried[0]
        removed = re.sub(r"^  %s :.*?(?=^  [A-Za-z_]|^\S)" % re.escape(fld), "", text, count=1, flags=re.M | re.S)
        assert removed != text and any("no longer carried" in m for m in judge(*measure(removed))), \
            "an unrecorded removal was not flagged"
    i = text.index("theorem %s" % THEOREM)
    j = text.index(":=", i)
    nov = text[:i] + text[i:j].replace("ValidBlock", "NotAValidBlock") + text[j:]
    assert judge(*measure(nov)), "losing the ValidBlock hypothesis was not caught"
    i = text.index("theorem %s" % THEOREM)
    k = text.index("(F : CapacityFormula H)", i)
    barearg = text[:k] + "(hnew : True) " + text[k:]
    assert any("NEW bare argument" in m for m in judge(*measure(barearg))), "an ADDED bare argument was not caught"
    print("selftest: added field%s / lost ValidBlock / added bare argument all fire" % (" / unrecorded removal" if carried else " (nothing carried to remove)"))
    chain_selftest()
    hp3_selftest()

CRYPTO_PREMISES = {
    "Sha256CR": "SHA-256 collision resistance: no two distinct byte strings have the same digest "
                "(`Sha256CR := not (exists a b, a != b and sha256 a = sha256 b)`, `formal/Specie/Block/Sha256CR.lean`). The endpoint cryptographic premise, "
                "externally reviewed; NOT provable in Lean and, read as a closed statement, false by pigeonhole -- so what the corpus relies on is the REDUCTION "
                "form (`hP3_reduction`: a failure to bind EXHIBITS a collision), which is proved without it. ROUTE: SHA-256 (FIPS 180-4) standing as a "
                "collision-resistant hash; `Specie.Block.CV2Sha256.sha256` is validated against the FIPS vectors and production KATs (`formal/kat/run_payload.sh`), "
                "not proved equal to the FIPS specification.",
}
HP3_REDUCTION = {
    "formal/Specie/Block/Sha256CR.lean": ["Sha256CR", "Sha256Collision", "mth_inj_or_coll", "mth_inj_of_cr"],
    "formal/Specie/Block/PayloadLeafInj.lean": ["coinbaseLeafC_inj", "batchReleaseLeafC_record_inj", "payloadLeaves_inj",
                                          "segmentation_needs_discriminator", "pairing_needed"],
    "formal/Specie/Block/PayloadRootBindsOfCR.lean": ["digestWord_array_inj", "payloadRoot_binds_or_coll", "payloadRoot_binds_of_cr"],
    "formal/instances/RefChainPayloadBinds.lean": ["tx_leaf_inj", "decoded_binds_or_coll", "payloadRootBinds_of_cr",
                                              "payloadRootBinds_reduction", "hP3_of_cr", "hP3_reduction", "decGinst",
                                              "embW_not_injective", "txOf_version_normalised"],
}
HP3_DECG_FILE = "formal/instances/RefChainUniform.lean"


def _decg_rhs(text, name):
    """Return the whitespace-normalised right-hand side of `abbrev <name> ... :=`, or None."""
    m = re.search(r"abbrev\s+%s\b.*?:=\s*(.*?)(?:\n\s*\n|\n/--|\n/-!|\n#|\ntheorem|\ndef|\nnoncomputable)" % re.escape(name), text, re.S)
    return re.sub(r"\s+", " ", m.group(1)).strip() if m else None


def judge_hp3_reduction(read=None):
    """Check the reduction's pieces exist, carry no sorry or axiom, and use `RefChainUniform.decG`."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from strip_comments_scan import strip
    read = read or (lambda rel: open(os.path.join(ROOT, rel), encoding="utf-8").read())
    bad = []
    for rel, names in HP3_REDUCTION.items():
        try:
            text = read(rel)
        except OSError:
            bad.append("HP3 reduction: `%s` is missing" % rel)
            continue
        code = strip(text)
        for n in names:
            if not re.search(r"\b(?:theorem|def|abbrev|lemma)\s+%s\b" % re.escape(n), code):
                bad.append("HP3 reduction: `%s` no longer declares `%s`" % (rel, n))
        for tok in ("sorry", "admit", "native_decide"):
            if re.search(r"\b%s\b" % tok, code):
                bad.append("HP3 reduction: `%s` contains `%s`" % (rel, tok))
        if re.search(r"^\s*(?:private\s+)?axiom\b", code, re.M):
            bad.append("HP3 reduction: `%s` declares an axiom" % rel)
    try:
        mine = _decg_rhs(strip(read("formal/instances/RefChainPayloadBinds.lean")), "decGinst")
        theirs = _decg_rhs(strip(read(HP3_DECG_FILE)), "decG")
        if not mine or mine != theirs:
            bad.append("HP3 reduction: `decGinst` is not spelled as `RefChainUniform.decG` (%r vs %r)" % (mine, theirs))
    except OSError:
        bad.append("HP3 reduction: cannot read the decoder spellings")
    try:
        ct = re.sub(r"\s+", " ", strip(read("formal/instances/RefChainCompleteTip.lean")))
        mine = re.sub(r"\s+", " ", strip(read("formal/instances/RefChainPayloadBinds.lean")))
        want = "Specie.Block.PayloadOcc.PayloadRootBinds (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) Specie.RefChainUniform.decG"
        b = re.search(r"theorem hP3_of_cr \(hcr : Sha256CR\) : (.*?) :=", mine)
        if re.search(r"\(hP3 :(?!=)", ct):
            bad.append("HP3 reduction: the chain instance takes a bare `hP3` binder again -- it must take `hcr : Sha256CR` and derive hP3")
        if len(re.findall(r"\(hcr : Specie\.HP3\.Sha256CR\)", ct)) != 2:
            bad.append("HP3 reduction: `genesis_parentOcc` and `chain_complete_130` must each take `(hcr : Specie.HP3.Sha256CR)`")
        if "Specie.RefChainPayloadBinds.hP3_of_cr hcr" not in ct:
            bad.append("HP3 reduction: the chain instance no longer derives `hP3` from `Specie.RefChainPayloadBinds.hP3_of_cr hcr`")
        if not b or b.group(1).replace("decGinst", "Specie.RefChainUniform.decG") != want:
            bad.append("HP3 reduction: `hP3_of_cr` no longer proves `PayloadRootBinds (Htx Qprod) decG`, the type of the chain theorem's `hP3` parameter")
    except OSError:
        bad.append("HP3 reduction: cannot read the chain instance")
    return bad


def hp3_selftest():
    base = {rel: open(os.path.join(ROOT, rel), encoding="utf-8").read()
            for rel in list(HP3_REDUCTION) + [HP3_DECG_FILE, "formal/instances/RefChainCompleteTip.lean"]}
    rd = lambda tbl: (lambda rel: tbl[rel])
    assert not judge_hp3_reduction(rd(base)), "HP3 baseline must be clean: %s" % judge_hp3_reduction(rd(base))
    f = "formal/instances/RefChainPayloadBinds.lean"
    m = dict(base); m[f] = base[f].replace("theorem hP3_of_cr", "theorem hP3_of_cr_renamed")
    assert any("no longer declares" in b for b in judge_hp3_reduction(rd(m))), "a renamed reduction theorem was not caught"
    m = dict(base); m[f] = base[f] + "\ntheorem bogus : True := by sorry\n"
    assert any("sorry" in b for b in judge_hp3_reduction(rd(m))), "a sorry in the reduction was not caught"
    u = base[HP3_DECG_FILE]
    k = u.index("abbrev decG")
    m = dict(base); m[HP3_DECG_FILE] = u[:k] + u[k:].replace("decodeCTx Specie.RefChainPrim.Qprod", "decodeCTx Specie.RefChainPrim.Qother", 1)
    assert any("decGinst" in b for b in judge_hp3_reduction(rd(m))), "a decoder spelling drift was not caught"
    m = dict(base); m[f] = base[f].replace("Htx Specie.RefChainPrim.Qprod) decGinst :=", "Htx Specie.RefChainPrim.Qwrong) decGinst :=", 1)
    assert any("no longer proves" in b for b in judge_hp3_reduction(rd(m))), "a changed hP3_of_cr statement was not caught"
    c = "formal/instances/RefChainCompleteTip.lean"
    k = base[c].index("(hcr : Specie.HP3.Sha256CR) :=")
    m = dict(base); m[c] = base[c][:k] + "(hP3 : Specie.Block.PayloadOcc.PayloadRootBinds (Specie.RefChainTxParse.Htx Specie.RefChainPrim.Qprod) Specie.RefChainUniform.decG) :=" + base[c][k + len("(hcr : Specie.HP3.Sha256CR) :="):]
    assert any("bare `hP3` binder" in b for b in judge_hp3_reduction(rd(m))), "a reintroduced bare hP3 binder was not caught"
    m = dict(base); m[c] = base[c].replace("(hcr : Specie.HP3.Sha256CR)", "(hcr2 : Specie.HP3.Sha256CR)")
    assert any("must each take" in b for b in judge_hp3_reduction(rd(m))), "a lost hcr binder was not caught"
    m = dict(base); m[c] = base[c].replace("Specie.RefChainPayloadBinds.hP3_of_cr hcr", "(sorry : True)")
    assert any("no longer derives" in b for b in judge_hp3_reduction(rd(m))), "a lost derivation was not caught"
    print("selftest (hp3 reduction): renamed theorem / sorry / decoder spelling drift / changed statement / bare binder back / lost hcr / lost derivation all fire")



def main():
    if "--selftest" in sys.argv:
        selftest()
        return 0
    carried, vb, bn = measure(open(SRC, encoding="utf-8").read())
    print("terminal theorem `%s`: ValidBlock hypotheses %d; `%s` carries %d condition(s)"
          % (THEOREM, vb, STRUCT, len(carried)))
    for cat, names in CARRIED.items():
        print("  %-18s %2d  %s" % (cat, len(names), ", ".join(names)))
    bad = judge(carried, vb, bn)
    if bad:
        print()
        for b in bad:
            print("  CARRIED  %s" % b)
        return 1
    print("  bare hypotheses of the theorem (%d): %s" % (PIN_BARE, ", ".join(ASSUMPTIONS)))
    print("\n  derived so far (%d): %s" % (len(DERIVED), ", ".join(DERIVED)))
    print("\nKNOWN VACUOUS: " + KNOWN_VACUOUS)
    chain_text = open(CHAIN_SRC, encoding="utf-8").read()
    cbad = judge_chain(chain_text)
    print("\nchain theorem `%s`: %d bare hypotheses pinned (new %d, residual %d, instantiation pins %d); %d premises of `%s` DISCHARGED"
          % (CHAIN_THEOREM, PIN_CHAIN_BARE, len(CHAIN_NEW), len(CHAIN_RESIDUAL), len(CHAIN_PINS), len(CHAIN_DISCHARGED), THEOREM))
    print("  residual: " + ", ".join(CHAIN_RESIDUAL))
    if cbad:
        print()
        for b in cbad:
            print("  CHAIN    %s" % b)
        return 1
    hbad = judge_hp3_reduction()
    print("\nhP3 reduction: the tip instance CONSUMES it: it takes the bare premise %s and derives `PayloadRootBinds (Htx Qprod) decG` (`hP3_of_cr`); `not hP3 -> SHA-256 collision` "
          "(`hP3_reduction`) needs no hypothesis; %d declarations pinned in %d files" % (", ".join(CRYPTO_PREMISES),
          sum(len(v) for v in HP3_REDUCTION.values()), len(HP3_REDUCTION)))
    if hbad:
        print()
        for b in hbad:
            print("  HP3      %s" % b)
        return 1
    print("\nOK: the carried list matches its pin (form B reached; %d conditions remain)" % len(carried))
    return 0


if __name__ == "__main__":
    sys.exit(main())
