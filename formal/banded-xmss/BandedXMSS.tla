---- MODULE BandedXMSS ----
\* Finite TLA+ model of Banded XMSS (docs/papers/specie-banded-xmss.tex, §§2–5).
\* Exhaustively checked by TLC.
\*
\* Finite instance: 6 leaves, 3 installations, 2 digests.
\*   B_norm = {0,1}, B_eol = {2}, B_rec = {3,4,5}
\* emitted records (leaf, digest) pairs (NoLeafReuse is then non-vacuous).
\* VIEW SafetyView drops witness flags. Passive backup is a single snapshot.
\* StateConstraint (intact cfg only) caps in-flight transfers and signatures so
\* TLC can finish; unconstrained search passed 40M distinct states at depth 17.

EXTENDS Integers, FiniteSets, Sequences, TLC

CONSTANTS A, B, C, d1, d2, MUTANT
Inst    == {A, B, C}
Digests == {d1, d2}

None    == "nil"
NoPend  == -1
Leaves  == 0..5
Bnorm   == {0, 1}
Beol    == {2}
Brec    == {3, 4, 5}
Bmono   == Bnorm \cup Beol
Beta2   == 3
Modes   == {"inactive", "active", "retired", "rec_only"}
Roles   == {"active", "rec_only"}

ASSUME MUTANT \in {"none", "emit-before-retire", "passive-promotes",
                   "no-first-loss-guard", "store-rollback"}

VARIABLES
  mode, epoch, c, U, M, dst,
  pendingLeaf, pendingD,
  emitted,
  channel, lastT,
  backup,
  alive, prepared,
  \* monotonic witness flags (reachability, not safety)
  wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec

vars == <<mode, epoch, c, U, M, dst, pendingLeaf, pendingD, emitted,
          channel, lastT, backup, alive, prepared,
          wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

\* Fingerprint durable protocol state only. Witness flags are for reachability
\* configs; collapsing them keeps the exhaustive safety run tractable.
SafetyView == <<mode, epoch, c, U, M, dst, pendingLeaf, pendingD, emitted,
                channel, lastT, backup, alive, prepared>>

NilBackup == [has |-> FALSE, U |-> {}, M |-> [ell \in Leaves |-> None]]
NilT      == [has |-> FALSE, from |-> A, to |-> A, e |-> 0, role |-> "active",
              c |-> 0, U |-> {}, M |-> [ell \in Leaves |-> None], dst |-> FALSE]

EmptyM == [ell \in Leaves |-> None]

TypeOK ==
  /\ mode \in [Inst -> Modes]
  /\ epoch \in [Inst -> 0..4]
  /\ c \in [Inst -> 0..Beta2]
  /\ U \in [Inst -> SUBSET Brec]
  /\ M \in [Inst -> [Leaves -> Digests \cup {None}]]
  /\ dst \in [Inst -> BOOLEAN]
  /\ pendingLeaf \in [Inst -> Leaves \cup {NoPend}]
  /\ pendingD \in [Inst -> Digests \cup {None}]
  /\ emitted \subseteq (Leaves \X Digests)
  /\ alive \in [Inst -> BOOLEAN]
  /\ prepared \in [Inst -> BOOLEAN]

Init ==
  /\ mode     = [i \in Inst |-> IF i = A THEN "active" ELSE "inactive"]
  /\ epoch    = [i \in Inst |-> IF i = A THEN 1 ELSE 0]
  /\ c        = [i \in Inst |-> 0]
  /\ U        = [i \in Inst |-> {}]
  /\ M        = [i \in Inst |-> EmptyM]
  /\ dst      = [i \in Inst |-> FALSE]
  /\ pendingLeaf = [i \in Inst |-> NoPend]
  /\ pendingD    = [i \in Inst |-> None]
  /\ emitted  = {}
  /\ channel  = {}
  /\ lastT    = [i \in Inst |-> NilT]
  /\ backup   = NilBackup
  /\ alive    = [i \in Inst |-> TRUE]
  /\ prepared = [i \in Inst |-> i = A]
  /\ wAB = FALSE /\ wBC = FALSE
  /\ wEvac5 = FALSE /\ wRestart = FALSE /\ wEvac3 = FALSE
  /\ wCommit = FALSE /\ wCrash = FALSE /\ wReplay = FALSE
  /\ wRec = FALSE /\ wAAfterRec = FALSE

\* ----- SignMonotonic: durable Commit then EmitSig -----

SignMonotonicCommit(i, ell, d) ==
  /\ alive[i] /\ mode[i] = "active"
  /\ pendingLeaf[i] = NoPend
  /\ ell \in Bmono /\ ell >= c[i] /\ M[i][ell] = None
  /\ c' = [c EXCEPT ![i] = ell + 1]
  /\ M' = [M EXCEPT ![i] = [@ EXCEPT ![ell] = d]]
  /\ pendingLeaf' = [pendingLeaf EXCEPT ![i] = ell]
  /\ pendingD'    = [pendingD EXCEPT ![i] = d]
  /\ wCommit' = TRUE
  /\ wAAfterRec' = (wAAfterRec \/ (i = A /\ wRec))
  /\ UNCHANGED <<mode, epoch, U, dst, emitted, channel, lastT, backup, alive, prepared,
                 wAB, wBC, wEvac5, wRestart, wEvac3, wCrash, wReplay, wRec>>

EmitSig(i) ==
  /\ pendingLeaf[i] # NoPend
  /\ emitted' = emitted \cup {<<pendingLeaf[i], pendingD[i]>>}
  /\ pendingLeaf' = [pendingLeaf EXCEPT ![i] = NoPend]
  /\ pendingD'    = [pendingD EXCEPT ![i] = None]
  /\ UNCHANGED <<mode, epoch, c, U, M, dst, channel, lastT, backup, alive, prepared,
                 wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

\* ----- SignEvac: unordered Band-3 draw, atomic commit+emit -----

SignEvac(i, ell, d) ==
  /\ alive[i] /\ mode[i] = "rec_only" /\ dst[i]
  /\ pendingLeaf[i] = NoPend
  /\ ell \in Brec /\ ell \notin U[i] /\ M[i][ell] = None
  /\ U' = [U EXCEPT ![i] = @ \cup {ell}]
  /\ M' = [M EXCEPT ![i] = [@ EXCEPT ![ell] = d]]
  /\ emitted' = emitted \cup {<<ell, d>>}
  /\ wEvac5' = (wEvac5 \/ (ell = 5))
  /\ wEvac3' = (wEvac3 \/ (ell = 3 /\ wEvac5 /\ wRestart))
  /\ UNCHANGED <<mode, epoch, c, dst, pendingLeaf, pendingD, channel, lastT, backup,
                 alive, prepared, wAB, wBC, wRestart, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

\* ----- Replay of an already-bound (leaf, digest) -----

Replay(i, ell) ==
  /\ alive[i] /\ mode[i] # "retired"
  /\ M[i][ell] \in Digests
  /\ emitted' = emitted \cup {<<ell, M[i][ell]>>}
  /\ wReplay' = (wReplay \/ wCrash)
  /\ UNCHANGED <<mode, epoch, c, U, M, dst, pendingLeaf, pendingD, channel, lastT,
                 backup, alive, prepared, wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wRec, wAAfterRec>>

\* ----- Crash / Restart: wipe volatile, keep durable D -----

Crash(i) ==
  /\ pendingLeaf[i] # NoPend
  /\ pendingLeaf' = [pendingLeaf EXCEPT ![i] = NoPend]
  /\ pendingD'    = [pendingD EXCEPT ![i] = None]
  /\ wCrash' = TRUE
  /\ wRestart' = (wRestart \/ (wEvac5 /\ mode[i] = "rec_only"))
  /\ UNCHANGED <<mode, epoch, c, U, M, dst, emitted, channel, lastT, backup, alive, prepared,
                 wAB, wBC, wEvac5, wEvac3, wCommit, wReplay, wRec, wAAfterRec>>

RestartIdle(i) ==
  /\ pendingLeaf[i] = NoPend
  /\ wRestart' = (wRestart \/ (wEvac5 /\ mode[i] = "rec_only"))
  /\ UNCHANGED <<mode, epoch, c, U, M, dst, pendingLeaf, pendingD, emitted, channel, lastT,
                 backup, alive, prepared, wAB, wBC, wEvac5, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

\* ----- Passive backup: union into U and M; never promotes -----

ExportPassiveBackup(i) ==
  /\ alive[i] /\ mode[i] # "inactive" /\ ~backup.has
  /\ backup' = [has |-> TRUE, U |-> U[i], M |-> M[i]]
  /\ UNCHANGED <<mode, epoch, c, U, M, dst, pendingLeaf, pendingD, emitted, channel, lastT,
                 alive, prepared, wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

MergeM(dstM, srcM) ==
  [ell \in Leaves |-> IF dstM[ell] # None THEN dstM[ell] ELSE srcM[ell]]

ImportPassiveBackup(i) ==
  /\ alive[i] /\ backup.has /\ mode[i] = "inactive"
  /\ U' = [U EXCEPT ![i] = @ \cup backup.U]
  /\ M' = [M EXCEPT ![i] = MergeM(@, backup.M)]
  /\ mode' = IF MUTANT = "passive-promotes"
             THEN [mode EXCEPT ![i] = "active"]
             ELSE mode
  /\ UNCHANGED dst
  /\ UNCHANGED <<epoch, c, pendingLeaf, pendingD, emitted, channel, lastT, backup,
                 alive, prepared, wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

\* ----- Planned handoff -----

MkT(from, to) ==
  [has  |-> TRUE,
   from |-> from,
   to   |-> to,
   e    |-> epoch[from] + 1,
   role |-> IF mode[from] = "rec_only" THEN "rec_only" ELSE "active",
   c    |-> c[from],
   U    |-> U[from],
   M    |-> M[from],
   dst  |-> dst[from]]

HandoffPrepare(i) ==
  /\ alive[i] /\ mode[i] = "inactive" /\ ~prepared[i]
  /\ prepared' = [prepared EXCEPT ![i] = TRUE]
  /\ UNCHANGED <<mode, epoch, c, U, M, dst, pendingLeaf, pendingD, emitted, channel, lastT,
                 backup, alive, wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

HandoffQuiesceRetire(from, to) ==
  /\ alive[from] /\ from # to /\ prepared[to]
  /\ mode[from] \in {"active", "rec_only"}
  /\ pendingLeaf[from] = NoPend
  /\ LET t == MkT(from, to) IN
     /\ lastT' = [lastT EXCEPT ![from] = t]
     /\ IF MUTANT = "emit-before-retire"
        THEN /\ channel' = channel \cup {t}
             /\ UNCHANGED mode
        ELSE /\ mode' = [mode EXCEPT ![from] = "retired"]
             /\ channel' = channel \cup {t}
  /\ UNCHANGED <<epoch, c, U, M, dst, pendingLeaf, pendingD, emitted, backup, alive, prepared,
                 wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

HandoffActivate(i, t) ==
  /\ t \in channel /\ t.has /\ t.to = i /\ alive[i] /\ prepared[i]
  /\ t.e > epoch[i]
  /\ mode[i] = "inactive"
  /\ mode'  = [mode EXCEPT ![i] = t.role]
  /\ epoch' = [epoch EXCEPT ![i] = t.e]
  /\ c'     = [c EXCEPT ![i] = IF t.c > @ THEN t.c ELSE @]
  /\ U'     = [U EXCEPT ![i] = @ \cup t.U]
  /\ M'     = [M EXCEPT ![i] = MergeM(@, t.M)]
  /\ dst'   = [dst EXCEPT ![i] = @ \/ t.dst]
  /\ wAB' = (wAB \/ (t.from = A /\ i = B /\ t.role = "active"))
  /\ wBC' = (wBC \/ (t.from = B /\ i = C))
  /\ wRec' = (wRec \/ (t.role = "rec_only"))
  /\ UNCHANGED <<pendingLeaf, pendingD, emitted, channel, lastT, backup, alive, prepared,
                 wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wAAfterRec>>

Redeliver(from) ==
  /\ lastT[from].has
  /\ channel' = channel \cup {lastT[from]}
  /\ UNCHANGED <<mode, epoch, c, U, M, dst, pendingLeaf, pendingD, emitted, lastT, backup,
                 alive, prepared, wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

DropTransfer(t) ==
  /\ t \in channel
  /\ channel' = channel \ {t}
  /\ UNCHANGED <<mode, epoch, c, U, M, dst, pendingLeaf, pendingD, emitted, lastT, backup,
                 alive, prepared, wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

\* Destination loss mid-handoff: inactive prepared dest never activates.
DestroyDest(i) ==
  /\ mode[i] = "inactive" /\ prepared[i] /\ alive[i]
  /\ alive' = [alive EXCEPT ![i] = FALSE]
  /\ UNCHANGED <<mode, epoch, c, U, M, dst, pendingLeaf, pendingD, emitted, channel, lastT,
                 backup, prepared, wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

\* Assumption (A4) mutation: active installation rolls back local durable store.
RollbackStore(i) ==
  /\ MUTANT = "store-rollback"
  /\ alive[i] /\ mode[i] = "active"
  /\ pendingLeaf[i] = NoPend
  /\ c[i] > 0
  /\ c' = [c EXCEPT ![i] = 0]
  /\ M' = [M EXCEPT ![i] = EmptyM]
  /\ UNCHANGED <<mode, epoch, U, dst, pendingLeaf, pendingD, emitted, channel, lastT,
                 backup, alive, prepared,
                 wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wRec, wAAfterRec>>

\* First recovery after loss of A. A may still be active (offline resurrection).
\* NoPriorRec encodes the human attestation that no unobserved prior recovery occurred.
NoPriorRec ==
  /\ \A i \in Inst: mode[i] # "rec_only"
  /\ \A i \in Inst: U[i] = {}
  /\ \A i \in Inst: \A ell \in Brec: M[i][ell] = None

EnterFirstRecovery(i) ==
  /\ alive[i] /\ mode[i] = "inactive"
  /\ (MUTANT = "no-first-loss-guard" \/ NoPriorRec)
  /\ mode' = [mode EXCEPT ![i] = "rec_only"]
  /\ dst'  = [dst EXCEPT ![i] = TRUE]
  /\ prepared' = [prepared EXCEPT ![i] = TRUE]
  /\ wRec' = TRUE
  /\ UNCHANGED <<epoch, c, U, M, pendingLeaf, pendingD, emitted, channel, lastT, backup,
                 alive, wAB, wBC, wEvac5, wRestart, wEvac3, wCommit, wCrash, wReplay, wAAfterRec>>

\* ----- Next -----

Next ==
  \/ \E i \in Inst, ell \in Bmono, d \in Digests: SignMonotonicCommit(i, ell, d)
  \/ \E i \in Inst: EmitSig(i)
  \/ \E i \in Inst, ell \in Brec, d \in Digests: SignEvac(i, ell, d)
  \/ \E i \in Inst, ell \in Leaves: Replay(i, ell)
  \/ \E i \in Inst: Crash(i)
  \/ \E i \in Inst: RestartIdle(i)
  \/ \E i \in Inst: ExportPassiveBackup(i)
  \/ \E i \in Inst: ImportPassiveBackup(i)
  \/ \E i \in Inst: HandoffPrepare(i)
  \/ \E from, to \in Inst: HandoffQuiesceRetire(from, to)
  \/ \E i \in Inst, t \in channel: HandoffActivate(i, t)
  \/ \E from \in Inst: Redeliver(from)
  \/ \E t \in channel: DropTransfer(t)
  \/ \E i \in Inst: DestroyDest(i)
  \/ \E i \in Inst: EnterFirstRecovery(i)
  \/ \E i \in Inst: RollbackStore(i)

Spec == Init /\ [][Next]_vars

\* ----- Safety invariants -----

NoLeafReuse ==
  \A e1, e2 \in emitted:
    (e1[1] = e2[1]) => (e1[2] = e2[2])

SingleActiveNormalWriter ==
  Cardinality({i \in Inst : mode[i] = "active"}) <= 1

BandDisjointness ==
  /\ \A i \in Inst: c[i] <= Beta2
  /\ \A i \in Inst: \A ell \in Brec: M[i][ell] \in Digests => ell \in U[i]
  /\ \A e \in emitted: e[1] \in Bmono \/ e[1] \in Brec
  /\ \A e \in emitted: e[1] \in Brec => \E i \in Inst: M[i][e[1]] = e[2]
  /\ \A i \in Inst: mode[i] = "active" => \A ell \in Brec: pendingLeaf[i] # ell

WriteAheadBarrier ==
  \A e \in emitted: \E i \in Inst: M[i][e[1]] = e[2]

\* Durable M is write-once: Activate/import may merge, never drop or overwrite.
BindingPersistent ==
  [][\A i \in Inst, ell \in Leaves:
       M[i][ell] \in Digests => M'[i][ell] = M[i][ell]]_vars

MonotoneEpochNoRollback ==
  /\ \A i \in Inst: c[i] \in 0..Beta2
  /\ \A i \in Inst: epoch[i] \in 0..4
  /\ \A i \in Inst: mode[i] = "inactive" => c[i] = 0
  /\ \A i \in Inst: mode[i] = "active" => epoch[i] >= 1

\* Passive import never grants active (epoch stays 0). Activate and Init set epoch >= 1.
PassiveBackupNeverPromotes ==
  \A i \in Inst: mode[i] = "active" => epoch[i] >= 1

\* Reachability witnesses (used as negated invariants in separate TLC runs)
WitnessHandoffABC == wAB /\ wBC /\ mode[C] = "active"
WitnessDescBand3  == wEvac5 /\ wRestart /\ wEvac3 /\ (\E i \in Inst: c[i] = 0 /\ 5 \in U[i] /\ 3 \in U[i])
WitnessCrashReplay == wCommit /\ wCrash /\ wReplay
WitnessResurface   == wRec /\ wAAfterRec

NotHandoffABC  == ~WitnessHandoffABC
NotDescBand3   == ~WitnessDescBand3
NotCrashReplay == ~WitnessCrashReplay
NotResurface   == ~WitnessResurface

\* Intact exhaustive bound: two in-flight handoff messages (A→B→C) and four
\* signatures. Mutant/witness configs omit this constraint.
StateConstraint ==
  /\ Cardinality(emitted) <= 4
  /\ Cardinality(channel) <= 2
====
