# Aggregate Proof Handling — Specification

Scope: how Rule-aggproof aggregates move between nodes and gate block connection. The proof system
itself — fold circuit, capacity classes, VK pinning — is out of scope. Proof handling stays at the policy
layer rather than being consensus-committed (see §D6).

Part I is normative and is the whole protocol. Part II gives rationale, design decisions and reference
figures; it does not change behaviour.

---
---

# PART I — NORMATIVE

## 1. Model

The fold is IVC: `agg(k)` attests the genesis-anchored chain `0..k`, so a newer aggregate on a branch
subsumes every older one on it.

> A node retains exactly one aggregate: `agg_active`, the newest verified aggregate on its active chain.
> `cursor` is its height, or `none` if none is held. `none` compares below any height.

Reorg coverage is transient, not retained state:

> `ACQUIRING(target, agg?)` — at most one at a time. Holds an aggregate for a branch fork choice is
> currently targeting. On switch it becomes `agg_active`; on abandonment it is dropped. It is never a second
> long-lived slot.

| term | meaning |
|---|---|
| `agg_active` | the single retained aggregate: `(height, ancestor_hash, bytes)` |
| `cursor` | shorthand for `coverage(active chain)` = `height(agg_active)`, or `none` |
| `ACQUIRING(t, agg?)` | transient reorg-acquisition state; at most one |
| `coverage(X)` | derived: the maximum height among held aggregates — `agg_active` and any `ACQUIRING` object — that lie on branch X; `none` if neither does. At most two objects are ever consulted. Not stored state |
| `AGG_LAG` | = 6 |
| producer | runs `-prove`; folds and originates aggregates |
| verifier | verifies and adopts; produces none |
| non-participating | no verifier — MUST NOT request, serve or relay |

**Gate.** A block `B` at height `N` on branch `X` connects iff `coverage(X) ≥ N − AGG_LAG`. (Floor rule; §D1.)

> Base case (genesis ramp). The gate passes unconditionally when `N ≤ AGG_LAG`: the required height is
> clamped at `0`, and genesis needs no proof because it is the anchor every aggregate binds to. Without this
> clause no block could connect before the first aggregate exists, and no aggregate can be folded without
> connected blocks. D2's IBD exemption does not cover this case. Implementations MUST short-circuit before
> computing the floor, so the floor is `≥ 1` wherever the coverage comparison runs and `none` never satisfies
> the gate against a non-positive bound.

> The gate is stated via `coverage(X)` because an `agg_active` at or below the fork point is on the shared
> prefix and therefore on the target branch too, so it can cover target blocks with no `ACQUIRING` object at
> all. See §7.

**Fork choice.** A branch `X` is an activation candidate only if its connectable prefix outworks the active
tip. The connectable prefix is the blocks whose bodies are present and which the gate would pass:

```
connectable_prefix(X) = min( highest CONTIGUOUS body height on X , coverage(X) + AGG_LAG )
```

> The body term is contiguous: a branch with blocks 1-10 and 12-20 has a connectable prefix of 10 regardless
> of its coverage. §4.4's body-arrival trigger depends on this.

> The gate and this formula MUST read the same `coverage(X)`. Consulting only the `ACQUIRING` object here
> yields an empty prefix whenever `ACQUIRING` is unset.

> The gate is a second availability predicate alongside body-availability, evaluated fresh every pass.

**Persistence.** `agg_active` MUST survive a restart — both the bytes and the cursor that names them. It is
one ~447 KB file.

> Without persistence, a correlated restart while producers are down can lose the network's only copies of
> the newest aggregate. A node that persists the bytes but not the cursor cannot report coverage from an
> aggregate above the queried block, and so cannot adopt a branch it did not fold itself.
>
> A cursor restored from disk MUST be verified before it is trusted, because the gate consults the cursor
> without re-checking. Restart is a re-adoption: one verify of the newest aggregate on the active chain, or,
> if the newest files are corrupt, failed verifies up to the startup walk bound.

**Cursor monotonicity.** `agg_active` is replaced only by a verified aggregate of strictly greater height on
the active chain, or by a successful `ACQUIRING` aggregate at a switch. It never regresses otherwise.

**Branch-currency.** Any read of coverage — for the gate, for serving, or for the pull trigger — MUST
reflect the current active chain. A reorg can move `agg_active`'s block off the active chain without any
adoption event. A stale read serves an aggregate for an abandoned branch (violating R2) and reports coverage
that suppresses the pull the node needs on the new branch, which wedges the node until restart. Derive these
by walking the active chain from the tip (an aggregate below the tip is reachable, an abandoned one is not),
so branch-correctness holds by construction. The cursor is a valid fast
path only where it is separately branch-checked, as in the gate's `coverage(X)`.

---

## 2. Requirements

| # | Requirement | Mechanism |
|---|---|---|
| **R1** | A node lacking coverage it needs MUST be able to ask any peer, unprompted by any announcement. | §4.3 |
| **R2** | A node MUST answer `GETAGGTIP` with an aggregate or `NOTFOUND`; silence is not permitted. `NOTFOUND` means *"I retain nothing"* and nothing weaker. | §4.3 |
| **R3** | A node SHOULD announce `agg_active` when it advances. Correctness MUST NOT depend on any announcement arriving, being ordered, or being timely. | §4.2, §3 |
| **R4** | A node MUST verify against its own view of the header tree before adopting or re-announcing. Bad proof for a block we hold (`rc > 0`) → penalise. Ancestor unknown, nothing checkable (`rc < 0`), or not on the active chain / current acquisition target → discard silently, no penalty. | §4.1 |
| **R5** | A fully-synced non-producing node MUST be able to mine competitively. | §4.2 + §4.3 |
| **R7a** | With no producer, no aggregate advances and no node passes `cursor + AGG_LAG`. This is a designed global halt (k-deferred) that resolves when a producer appears. | property |
| **R7b** | A node that cannot obtain coverage MUST stall legibly and self-healingly: request indefinitely; warn once after `kStallReportAfter` of continuous gate-blocking; expose an RPC field; clear automatically when the blocking cursor advances. | §4.5 |
| **R8** | Block announcement MUST NOT depend on proof production or availability. Every proof a block requires MUST already exist when that block is found. | AGG_LAG (§7 — a lower bound on the lag) |
| **R9** | A block that cannot connect for want of coverage MUST be retained, not invalidated — never marked invalid, never marking descendants invalid, never penalising the sender. Gate outcomes MUST NOT be memoized per block. | §4.4 |
| **R10** | Serving MUST be rate-limited: a request is ~37 B, a proof ~447 KB (~12,000×). | §5 |
| **R11** | A miner MUST check `cursor ≥ (tip + 1) − AGG_LAG` before building a template — a comparison, not a fetch. Failure MUST be legible and MUST trigger a pull. | §4.3 |

---

## 3. Wire

| message | role |
|---|---|
| `INV(MSG_AGGPROOF, A)` | announce `agg_active` |
| `AGGPROOF(A, bytes)` | response carrying an aggregate |
| `NOTFOUND` | *"I retain nothing"* |
| `GETAGGTIP(hint)` | "your best aggregate on this branch"; the only request form issued |
| `GETDATA(MSG_AGGPROOF, A)` | deprecated; never issued. A `GETDATA` for `MSG_AGGPROOF` is answered with `NOTFOUND` |

`GETAGGTIP`'s hint is a hint, not a resolution requirement: a peer that does not recognise it MUST still
reply with what it retains, and may answer `NOTFOUND` only while retaining nothing.

Announcements carry no height and need none — the hash is a block hash, so the receiver resolves the height
locally:

```
on INV(MSG_AGGPROOF, A):
    idx = LookupBlockIndex(A)
    if !idx                                 -> skip   # no block A: nothing to verify against
    if idx->nHeight <= coverage(branch(A))  -> skip   # not newer ON ITS OWN BRANCH
    else                                    -> GETAGGTIP
```

> The comparison is `coverage(branch(A))`, not the bare `cursor`. During `ACQUIRING(T)`, a target-branch
> block at height `≤ cursor` but above `coverage(T)` is what the node needs, and `tip_target < cursor` is
> legitimate for a heavier-but-shorter branch after a difficulty step.
>
> General rule: anywhere a height is compared to "what we already have", the right-hand side MUST be
> `coverage(X)` for the branch in question — `cursor` only when the branch is the active chain.

---

## 4. Protocol

### 4.1 Adopt

On `AGGPROOF(A, bytes)`, in this order (each check runs before the more expensive work that follows it; a
verify is ~7 ms of CPU, §11):

1. **Solicitation check.** Accept only from the peer holding the current outstanding request (§4.3).
   Otherwise discard without verifying. A lone unsolicited aggregate is an ordinary race (an answer that
   arrived just after its pull timed out), so only repeated unsolicited pushes, counted within a window (not
   over the life of the connection), are eligible for `Misbehaving`, and a solicited reply clears the count.
2. **Size ceiling.** Discard, without verifying, anything larger than the cap (§5). Do not penalise (see
   below).
3. **Verify** against our own view of the header tree (R4).

| condition | action |
|---|---|
| verifies; on the active chain; `height(A) > cursor` | adopt: replace `agg_active`, re-announce, trigger §4.4's activation re-run |
| verifies; on the current acquisition target (§4.6); newer than that target's held aggregate | store into `ACQUIRING`; trigger §4.4's activation re-run |
| verifies; on neither, or not newer | discard |
| bytes are bad — the verifier rejected a proof for a block we hold and can check | penalise |
| we could not judge — ancestor unknown, or no VK pinned for this ruleset, or oversize | discard, no penalty |

The penalise decision is not a sign test on the return code. The verifier's "no VK pinned for this
(ruleset, ring_depth)" shares the positive range with its genuine reject codes, so `rc > 0 ⇒ penalise` would
ban honest, upgraded peers at a rules activation. Every input we cannot evaluate (an unknown ancestor, a
missing VK, an oversize proof) is logged for the operator and never treated as peer misbehaviour.

There is no proof store and no orphan-proof cache. Anything not adopted is dropped.

### 4.2 Fetch policy: eager

Request whenever an announcement resolves above `cursor`. Steady state: every verifier fetches every new
aggregate, ~447 KB/block (≈3.7 kB/s at 2-minute blocks). Lazy fetch breaks R5 — see §7.

### 4.3 Pull

One outstanding request. No per-object table, no exclusion set: the wanted object is always "newest
available", so re-asking a peer becomes productive as its own cursor advances.

**Trigger.** Fire `GETAGGTIP`, with no request outstanding and backoff elapsed, when the node cannot extend the
best-known chain:

- `coverage(best_known_header) + AGG_LAG <= height(best_known_header)`: coverage of the best-known
  header's own branch, not of the active chain. With `coverage(active)`, a heavier competing branch that
  ends near the active coverage height but holds no aggregate would never trigger a pull, and the node
  would stay on its shorter chain: unsolicited proofs are discarded, and an announcement on that branch
  resets the backoff without bypassing the trigger. The trigger follows §1's rule that the gate, fork
  choice and the announcement filter read `coverage(X)` for the same X.

There is no separate condition during an acquisition. The acquiring slot is a second coverage slot, not
a stored target, and the branch an acquisition is for is never a fork-choice candidate, because the
coverage gate does not admit its blocks. The best-known header is therefore the branch the node needs
coverage for.

> The condition compares coverage and height of the same branch. Comparing one branch's coverage against
> another branch's height stays true after the first branch is covered, so every pull returns not-newer,
> each counts as a failed round (§4.5), and the node raises a false stall warning.

**Timeout (mandatory).** Abandon after `kPullTimeout` with neither `AGGPROOF` nor `NOTFOUND`: free the slot,
count a failed round (§4.5), advance the rotation. No penalty — silence may be a slow link.

**Re-trigger** on: new peer connection (clears backoff); an announcement passing §3's filter; and a periodic
sweep while the trigger holds. The sweep depends on no external event and is what guarantees liveness.

**Backoff** 15 s doubling to a 5 min cap, reset by a new peer or by an announcement passing §3's filter.
Backoff bounds how often we ask, never whether we ask again.

**Peer selection.** No peer advertises a cursor. Selection is round-robin, and a node SHOULD prefer peers
whose recent `INV`/`AGGPROOF` resolved onto the branch it is currently trying to cover.

> During a deep reorg most peers are still on the old chain, and plain round-robin can take O(peers) rounds,
> each up to `kPullTimeout`. The preference mechanism is the backoff reset on a qualifying announcement (§3):
> that peer becomes eligible immediately while the others wait out their backoff. Preference never becomes
> exclusion: a node with no such evidence still pulls round-robin.

**Serving (R2).** Serve `agg_active` if we retain one; else `NOTFOUND`. A node holding only an `ACQUIRING`
aggregate therefore answers `NOTFOUND`, which is consistent with R2: by §1 an `ACQUIRING` object is not
retained. The `ACQUIRING` aggregate is never served, even to a request hinting at that branch; it exists for
our own switch decision. Once a switch completes it becomes `agg_active` and is served normally. Every
response carrying an aggregate counts against §5's serve rate, whatever form requested it.

**Serve-rate check.** The check runs before the work, not just before the reply. Answering "your best"
requires an active-chain lookup under the validation lock; serving a by-hash request reads ~447 KB from disk. A limit
applied only to the reply leaves that work exposed to a stream of tiny requests, so an over-budget request is
dropped unserviced, before the lookup or the read. Budget is spent only on a response that carries an
aggregate: a `NOTFOUND` is free, or a peer we retain nothing for could be used to exhaust an honest peer's
allowance. Any other transport that serves the same object (e.g. an HTTP/REST light-client surface) must carry
the same per-identity limit.

### 4.4 Miss handling: retain, do not invalidate

A block failing the gate is retained and left unconnected:

1. MUST NOT mark the block or its descendants invalid.
2. MUST NOT loop within an activation pass: abort cleanly, retry when a cursor advances, on any new best
   header, or on any block-body arrival.

   > Body arrival is a trigger because the connectable prefix (§1) is bounded by body presence: filling a
   > gap can change what fork choice can reach with no cursor or best header change.
3. Any adoption raising a cursor (§4.1) MUST trigger one activation re-run. That is the entire
   reconsideration mechanism — fork choice recomputes what is connectable.
4. Gate outcomes MUST NOT be memoized: they are recomputed every pass, never stored per block.

### 4.5 Stall reporting (R7b)

The trigger is duration: warn once when blocked continuously for `kStallReportAfter`. Blocked covers both
cases — unable to extend the active chain, and unable to complete an acquisition.

A round is one `GETAGGTIP` and its outcome. It fails if it ends without raising coverage on the branch the
pull was for: the branch recorded when the request was issued (`NOTFOUND`, timeout, or an aggregate that
arrives and is not adopted). Rounds are counted per request, not per episode: a reply for an abandoned target
is a success for its own request and still clears nothing (see the retarget consequences below).

> The test is coverage on the pull's branch, not `cursor`: a successful acquisition pull raises
> `coverage(target)` and leaves `cursor` unchanged.

The RPC field carries elapsed time and consecutive failed rounds. Both clear when the blocking branch's
coverage advances — not on unrelated progress. The blocking branch is the best-known header's branch, the
same branch the §4.3 trigger reads, and both derive it from one function.

**Across a retarget (§4.6)** the blocking branch changes:

1. The blocked timer survives a `T1 → T2` retarget; it is not restarted. Otherwise a node that retargets more
   often than `kStallReportAfter` would never report a stall.
2. `T1`'s coverage advancing after the retarget clears nothing. Clearing is defined against the currently
   blocking branch, so a late `AGGPROOF` for an abandoned target does not clear a warning about `T2`. The
   failed-round counter also carries across: rounds are counted per outage, not per target.

### 4.6 Reorg

Fork choice (§1) already forbids activating a branch whose connectable prefix does not outwork the active
tip, so no disconnect-ordering rule is needed: a branch we cannot connect is not a candidate.

When fork choice identifies a branch that outworks the active tip on full work but not on connectable work,
the node sets `ACQUIRING(target)` and pulls with the target's tip as hint (§4.3). One target at a time. On a
successful switch the acquired aggregate becomes `agg_active`.

The target is the full-work leader, never the connectable-work leader. A target's connectable prefix is
short because we lack coverage for it, so on connectable work the active chain leads until the instant
acquisition succeeds; choosing by connectable work would drop `ACQUIRING` exactly when it is working.

The target is sticky. Retarget only on (a) a successful switch, or (b) a sweep-boundary (15 s)
re-evaluation showing a different full-work leader (which also covers a target that has become invalid — it
stops being the leader). Never per announcement, never per new header.

> Without stickiness, a competing fork that briefly outranks the target restarts acquisition each time the
> lead changes, and if this happens faster than pull rounds complete, no acquisition finishes.

---

## 5. Bounds

| bound | value | note |
|---|---|---|
| retained aggregates | 1 (+1 transient during acquisition) | ~447 KB; not a store |
| outstanding pull requests | 1 | only one object is ever wanted |
| pull request timeout | 60 s | mandatory; without it a silent peer holds the only slot |
| pull sweep | 15 s | while the trigger holds |
| backoff | 15 s → 5 min | reset on new peer / qualifying announcement |
| aggregate size | ≤ 512 KiB (`MAX_AGG_SIZE` = 524,288 B) accepted for verify | the aggregate is ~447 KB (§11); matches consensus `MAX_AGG_SIZE` while keeping a peer from forcing a verify of the 32 MiB transport maximum. Bounds verify work, not allocation (the transport caps that). Oversize is discarded, never penalised |
| unsolicited-push window | 10 min | strikes are counted per window and cleared by a solicited reply, so a slow peer losing the timeout race cannot accumulate a ban |
| serve rate | 8 proofs / min / peer | ~3.6 MB/min/peer against ~12,000× amplification. Counts every response carrying an aggregate. Enforced per node identity (in practice per IP), not per connection, so a second connection does not double the budget |
| acquisition retarget | sweep boundaries only (15 s) | §4.6 stickiness; never per announcement or header |
| stall report | 10 min gate-blocked | duration, not round count |

These are protocol bounds: values peers observe or must agree on. A node also caps its own local work (e.g.
the depth to which serving and the startup seed walk the active chain looking for an aggregate) to keep a
local operation from becoming O(chain). Those caps are implementation details, not protocol constants, and
nodes with different caps interoperate. Only their existence is normative: a serve or coverage read MUST NOT
be unbounded, or a peer retaining nothing turns each request into an O(chain) loop (§4.3).

---

## 6. Invariants

Each MUST have an automated test.

| # | Invariant | Test |
|---|---|---|
| I1 | Bounded acquisition | drop all announcements; the cursor must still advance via the sweep |
| I2 | A synced non-producing node can mine | run with `-prove` off; it must win blocks |
| I3 | Production uncorrelated with proof origin | N equal producers, ≥200 blocks, χ² vs uniform < 9.21 (α=0.01, N=3) |
| I4 | Correctness independent of announcements | drop 100% of INVs; the chain still advances |
| I5 | A late proof does not invalidate a block | gate-fail a block, supply a newer aggregate — it MUST connect, MUST NOT have been marked invalid. Test MUST assert the body is still held, and MUST drive a second activation pass |
| I6 | Cursor monotonicity | feed older/equal aggregates; `cursor` MUST NOT regress |
| I7 | Stall is legible and self-heals | nothing newer available: tip stops, one warning, RPC field set, nothing invalidated, no peer penalised; then supply one — recovers without restart |
| I8 | Forged and unsolicited both rejected | (a) garbage in response to a request → reject + `Misbehaving`. (b) valid but unsolicited → discarded without verification, repeat offenders eligible for `Misbehaving` |
| I18 | Unavailable ≠ invalid, for every input | a proof we cannot judge — unknown ancestor, no VK for its ruleset, oversize — is discarded with no penalty; only a proof the verifier rejects is `Misbehaving` |
| I19 | Strikes decay | N unsolicited pushes spread across more than a window, never more than the threshold within one, MUST NOT ban; a solicited reply clears the count |
| I20 | Coverage/serving is branch-current | after a reorg deeper than the cursor's lag, serving MUST NOT offer the abandoned branch's aggregate and coverage MUST NOT report its height |
| I9 | Miner never grinds a block it cannot connect | withhold cursor advance; `getblocktemplate` MUST fail legibly, not return a template |
| I10 | Pull survives exhaustion and silence | (a) all peers `NOTFOUND`, then one advances → still acquires. (b) a peer accepts and answers nothing → abandoned within `kPullTimeout`, rotation advances, acquisition still succeeds |
| I11 | Deep reorg followable end to end | fork a more-work branch below the cursor, offer its aggregate: node MUST acquire transiently, switch, and end holding exactly one aggregate |
| I12 | Reorg never strands, never loses work | (a) no aggregate obtainable → MUST NOT disconnect. (b) obtainable but covering only a lower-work prefix → MUST NOT switch |
| I17 | Stall reporting survives a retarget | block the node, let it retarget `T1 → T2` at a sweep boundary while still blocked: the elapsed timer and failed-round count MUST carry across, and a late aggregate for the abandoned `T1` MUST NOT clear the warning |
| I16 | Coverage survives a restart | adopt an aggregate, restart the node, then ask for coverage of a block below it on the same branch: MUST be unchanged |
| I15 | Announcements are filtered per branch, not per cursor | mid-`ACQUIRING(T)` with `tip_T < cursor` (a heavier, shorter branch), announce a target-branch block above `coverage(T)`: it MUST qualify: pull issued, backoff reset |
| I14 | A network bootstraps from genesis | start a chain from genesis with a producer and the gate enforced: it MUST cross the ramp and reach `AGG_LAG + 1` (§1 base case). `feature_aggproof_mock.py` (single node, enforced, genesis → `AGG_LAG + 5`); `feature_producer_convergence.py` (two producers, both from genesis) |
| I13 | Acquisition survives a flapping fork | mid-`ACQUIRING(T1)`, let `T2` briefly outrank `T1` on full work, then let `T1` regain it. The target MUST NOT change: retargeting happens only at sweep boundaries. A durably-better `T2` at a sweep boundary MUST retarget |

---
---

# PART II — RATIONALE

## 7. Why these rules exist

Each entry names the failure the rule prevents.

**Retain, don't invalidate (R9/§4.4).** A `ConnectStatus` of only `{CONNECTED, INVALID, FATAL}` has no "cannot
yet" outcome, so a gate miss would run through `InvalidBlockFound` and mark the block `BLOCK_FAILED_VALID`
permanently, as for a bad stateRoot; a transient proof gap would fork the node off the network. Retain rather
than drop because the body is written and stamped `BLOCK_HAVE_DATA` at receipt
(`coin_state_commit_sink_graft.cpp`), and the download path skips anything carrying that flag
(`FindNextBlocksToDownload` in `net_processing.cpp`). Dropping would require clearing the flag, deleting the
body and clearing in-flight markers, and any omission leaves the node believing it holds data it discarded.
Retaining costs nothing: 386 B against the 447 KB proof.

**No memoization (§4.4.4).** A cached gate failure outlives its cause, so the block stays unconnectable after
coverage arrives (I5). The check is one comparison, so caching saves nothing.

**Pull with a timeout (R1/§4.3).** With push-only distribution a node that knows it needs a proof cannot ask,
and one missed announcement is unrecoverable. Without the timeout, a peer that accepts a request and answers
nothing holds the single outstanding slot forever, and the sweep, announcements and backoff are all gated on
"no request outstanding".

**Solicitation check (§4.1.1).** This is the only bound on inbound proofs: the one-request rule governs what
we send and the serve rate what we serve. Replayed valid, old aggregates verify, so R4 never penalises them,
and each costs ~447 KB plus a verification; they are therefore discarded before verification. The predicate
is "a request is outstanding to this peer", not "it matches what we asked", because a peer may legitimately
answer from a different branch than the hint.

**`rc > 0` vs `rc < 0` (R4).** Verification MUST distinguish *wrong* from *cannot tell*. Collapsing them bans
honest peers during sync — a node still fetching blocks legitimately receives proofs for ancestors it does not
have.

**Eager fetch (§4.2).** Lazy fetch makes the cursor ride at exactly `tip − AGG_LAG` — the
follow-but-cannot-extend state — so R11's pre-flight fails on almost every block and the node mines only when
a pull happens to land first. Single retention saves state, not traffic: the same ~447 KB/block crosses the
wire either way.

**Trigger is "cannot extend", not "cannot follow" (§4.3).** At `cursor = tip − AGG_LAG` a node can connect the
tip but not mine on it (R11 needs one higher). A "more than AGG_LAG behind" test is false there, so the node
would sit unable to extend and never ask. Follow-but-cannot-extend is normal and transient, not a fault.

**Fork choice as availability (§1, §4.6).** With the gate as an availability predicate alongside body
availability, stranding and work loss are excluded without an ordering rule. A branch whose connectable
prefix does not outwork the active tip is not a candidate, so the node never disconnects toward it.

**Single retained aggregate (§1).** A more-work branch forking below the cursor can be neither activated (gate
fails) nor have its aggregate adopted (not on the active chain). The fetch into `ACQUIRING` breaks that
livelock; a second retained slot is not needed. Competitor coverage is only needed to evaluate the switch and
to reconnect old blocks during it, both reorg-scope. A new block above a fork is on exactly one side, so only
its own branch's coverage applies. Keeping this state transient removes retention, eviction, derived-vs-stored
cursors, pinning, candidate-set definitions and a second set of serving rules.

> No rule is needed for which of two held aggregates covers a block on the shared prefix: a reorg disconnects
> only above the fork point, so shared-prefix blocks are never re-gated.
>
> It is not true, however, that `ACQUIRING` is the only thing consulted for target-branch blocks: an
> `agg_active` at or below the fork point is on the shared prefix, hence on the target branch, and can cover
> target blocks by itself: with `ACQUIRING` unset, `cursor ≤ fork height`, `tip_target ≤ cursor + AGG_LAG`
> and the target heavier, the target is fully connectable from coverage already held. This is why §1 defines
> the gate via `coverage(X)`.

**AGG_LAG bounds propagation latency (R8).** R8 holds because the gate references `agg(N − AGG_LAG)` rather
than `agg(N)`: the miner already holds the aggregate it needed to mine, so it can broadcast immediately.
AGG_LAG therefore keeps proof production off the block-propagation path as well as providing prover
headroom. Shortening the lag, or making the gate reference a fresher ancestor, would make miners wait on the
prover before announcing.

**Coverage-dependent fork choice (property, not a rule).** A node's tip is a function of the block tree and its
own coverage, so two honest nodes with identical trees can sit on different tips while one's supply lags.
Proof availability is therefore consensus-relevant. Divergence is transient and rests on I1: adoption implies
re-announcement, so an aggregate propagates like a block, and once any reachable honest peer holds it the
lagging node acquires it. A node fails to converge only under network-level eclipse. The pull timeout keeps
divergence from becoming permanent.

---

## 8. Pressure tests

**Distribution.** All announcements dropped (I4) · announcement before its block · peer announces then
refuses to serve · garbage or wrong-branch proof (I8a) · peer answers nothing → timeout and rotate (I10b) ·
all peers `NOTFOUND` then one advances (I10a) · unsolicited flood / replay of valid old aggregates →
discarded before verification (I8b).

**Topology and churn.** Non-producing node must mine (I2) · restart mid-request (request state is in-memory
and re-derived) · partition heals.

**Reorg.** Fork below the cursor, aggregate offered → acquire transiently, switch, end holding one (I11) ·
none obtainable → do not disconnect (I12a) · covers only a lower-work prefix → do not switch (I12b) ·
a briefly-outranking third branch MUST NOT abandon the target mid-acquisition — retargeting happens only at
sweep boundaries (I13) · a durably better branch at a sweep boundary MUST retarget cleanly.

**Consensus.** Producer dies → clean global halt (R7a) · sustained no-newer-proof → legible stall (I7) ·
proof-withholding on a heavier branch: publish blocks, withhold the aggregate — nobody switches, the network
continues on what it can justify · selective serving: give the aggregate to some peers only → split into
switchers and non-switchers; non-switchers safe but stuck (I12a); switchers re-announce, so the split heals
within propagation time.

**Resource.** Request flooding against §5 · requests when we retain nothing → `NOTFOUND`, cheap.

**Serve rate.** §5's 8 proofs/min/peer assumes D2 (tip-following, roughly one proof per block). Under a
per-block audit mode a node syncing 100 000 blocks at 8/min would need ~8.7 days per serving peer, so a change
to D2 requires revisiting this number.

---

## 9. Decisions

**D1 — gate rule: floor.** A block at `N` connects on any aggregate at height `≥ N − AGG_LAG` on its branch.

**D2 — IBD scope: tip-only.** A syncing node needs exactly one proof, the newest.

> Switch criterion: the gate is enforced once out of initial sync (`IsInitialBlockDownload`), and always for
> any block at a height above the best-known header, regardless of that signal. D2 does not replace §1's base
> case: on a fresh chain every block is above the best-known header, so this exemption does not apply during
> bootstrap.
>
> An inexact criterion is safe because the fold is IVC: a node that re-executed history ungated still cannot
> extend without coverage, and the first aggregate it adopts attests `0..k`, covering everything it validated
> without a proof (comparable to `assumevalid`, with a proof as the anchor).

**D3 — backfill: none.** No ordinary node retains historical aggregates `agg(H)`, and re-folding is O(chain):
a node can audit itself but cannot attest a past height to a third party. Point-in-time attestation, if
needed, is an optional archival or retention service, not a consensus matter.

**D4 — proof provision: no protocol incentive.** Proof production is done by operators running provers. The
proof is a gossiped side-artifact and the connect gate is source-agnostic: nothing in the block or header
depends on who produced it. A chain with no producer halts per R7a; this is surfaced by `getaggproofinfo`'s
`blocked_seconds` (`AggproofBlockedSeconds`: how long coverage on the §4.5 blocking branch has been frozen,
which is not necessarily the active chain `coverage_height` reports) and the per-peer failed-round count.
Retention beyond `agg_active` is policy, not consensus; pruning older aggregates is consensus-safe by IVC
subsumption.

**D5 — fetch policy: none needed.** With one aggregate there is nothing to be selective about.

**D6 — embed the proof in the block: not adopted.** The gossip model is used and nothing in the header
depends on it. Embedding, if adopted, would be a `rulesVersion` flag-day adding a `payloadRoot`-committed body
element, not a header or format fork, so nothing needs to be reserved at genesis.

Under embedding, every block `N` would carry, in a separable proof body committed from the header, an
aggregate at height `≥ N − AGG_LAG` on its own chain, and the gate would become a self-contained per-block
check. Because block `T` embeds `agg(T − 6)`, which attests `0..T−6`, verifying the topmost block's proof
satisfies every block beneath it; the acquisition state machine (§4.6) would no longer be needed. A by-hash
proof-body fetch would still be needed for IBD tip catch-up and deep reorgs after pruning, with the same pull
timeout, solicitation check and R10 rate limit.

Costs: blocks grow from ~386 B to ~447 KB; the proof body, its commitment and verification determinism (same
bytes, same verdict on every implementation) become consensus-critical; block size couples to proof size; and
unpruned storage is ~40 GB/yr at 2-minute blocks.

Preconditions for activating embedding:
- (a) verify p50/p99 at production parameters within a per-block budget (§11);
- (b) acceptable propagation latency for ~447 KB blocks;
- (c) a verdict-determinism differential corpus across implementations;
- (d) a versioned commitment scheme and the VK-upgrade story;
- (e) a pruning horizon matched to the promised reorg depth.

---

## 11. Reference figures

Timings are one thread on an AMD EPYC 9575F, built in the reference environment (`ci/Dockerfile`)
for generic x86-64; builds for the local CPU are faster.

| quantity | value | source |
|---|---|---|
| aggregate size | 446,615 B | `conformance/mainnet/aggregate_kats/aggregate.bin` |
| block size (1 tx) | 386 B | `getblock` |
| proof : block ratio | ~1,160× | §7 (retaining a gate-blocked block) |
| request size | ~37 B | `CInv` = type + hash |
| amplification | ~12,000× | R10 |
| PoW attempt | ~14.6 µs (~68k/s/thread), 97% Poseidon2 | `node/test/bench/pow_bench.cpp` |
| verify time | 26.5 ms p50 / 27.6 ms p99 (production FRI 108q/pow16, the 446,615 B aggregate above, n=200) | `node/test/bench/verify_bench.cpp` |
