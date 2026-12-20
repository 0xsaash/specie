# Spec Statements

## Consensus spec (docs/spec/specie-data-structures-spec.tex) — Preliminaries and notation

- [ ] #prelim-two-enforcement-paths {Abstract: consensus predicates enforced natively and in zero knowledge, spec abstract}

  > "Consensus predicates are enforced two ways: natively by a full node and, in zero knowledge, by a STARK proving the same value-relevant predicates."

- [ ] #prelim-must-reproduce-encodings {Normative rule, Ch. Preliminaries opening paragraph}

  > "The key words MUST, MUST NOT, SHOULD, MAY and SHALL have the meanings in RFC~2119. Implementations MUST reproduce the specified results and byte encodings. Invalid inputs MUST be rejected; diagnostic codes are described in \S\ref{sec:reasons}. The Lean formalization and general reference implementation are informative. Proof verification uses the network-designated verifier profile in \S\ref{sec:verifierprofile}, which fixes normative acceptance behavior."

- [ ] #notation-little-endian {Notation rule, §Notation and basic types}

  > "Array indices are zero-based. The interval $[a,b)$ contains indices $a,\ldots,b-1$; the slice $x[a:b]$ contains those entries of $x$. $\Vert$ denotes concatenation. Integers on the wire are little-endian unless specified otherwise."

- [ ] #def-field {Definition of the field, Def. def:field}

  > "$\F = \mathrm{GF}(p)$, where $p = 2^{31}-2^{24}+1 = \texttt{0x7F000001}$ (KoalaBear). Poseidon2 and field-valued tree arithmetic use $\F$."

- [ ] #def-word-canonical {Definition of Word and canonical-residue parsing rule, Def. def:word}

  > "A Word is an ordered vector of $12$ elements of $\F$. Serialize each element as a four-byte unsigned little-endian integer, in index order, producing $48$ bytes. $\EMPTY=[0]^{12}$.
  >
  > Every serialized field element MUST be a canonical residue $<p$; otherwise parsing MUST reject it. This rule applies to Word limbs and standalone field elements, including signature fields.
  >
  > Commitments, state and ring roots, owners, salts and transaction digests are Words. A \emph{digest} is a Word produced by a hash or fold. A \emph{byte-digest} is a separate type: an opaque $32$-byte SHA-256 or BLAKE3 output. The header's \texttt{hashPrevBlock} and \texttt{payloadRoot} are byte-digests; its state, ring, execution and bridge roots are Words."

- [ ] #def-hash-poseidon2 {Definition of the consensus hash, Def. def:hash}

  > "The consensus permutation $\Hsh:\F^{24}\to\F^{24}$ is the KoalaBear width-$24$ Poseidon2 instance fixed by the normative artifact \path{docs/spec/poseidon2-w24-profile.json}. [...] an implementation's internal representation is not part of the protocol.
  >
  > For $12$-limb Words $x,y$ (Def.~\ref{def:word}), $\htwo(x,y):=\Hsh(x\Vert y)[0:12]$, with no feed-forward. Each use site specifies its exact preimage.
  >
  > The proof system uses a separate Poseidon2 instance at width $16$ for STARK commitments, FRI, and Fiat--Shamir. SHA-256 computes the payload commitment (Def.~\ref{def:payload}). BLAKE3 is the proof-of-work hash and block identifier (Def.~\ref{def:powdigest}, Def.~\ref{def:pow})."

- [ ] #def-wordfold {Definition of Word fold, Def. def:wordfold}

  > "For an initial Word $a_0$ and ordered Words $w_0,\ldots,w_{m-1}$, define $a_{i+1}=\htwo(a_i,w_i)$ for $i\in[0,m)$ and $\mathrm{fold}(a_0;w_0,\ldots,w_{m-1})=a_m$. An empty sequence returns $a_0$. Each use site specifies its initial Word, item encoding and order."

- [ ] #def-amounts {Definition of amounts and amount_word range rule, Def. def:amounts}

  > "Amounts are integers $0\le a\le A_{\max}=2^{32}-1$. Define $\mathrm{lo}=a\bmod 2^{16},\ \mathrm{hi}=\lfloor a/2^{16}\rfloor,\ \mathrm{amount\_word}(a)=[\mathrm{lo},\mathrm{hi},0^{10}]$. Both limbs MUST lie in $[0,2^{16})$. Every amount encoding MUST reject out-of-range values rather than truncate them to two limbs. Conservation and emission are specified in Rules~\ref{rule:validtx} and~\ref{rule:coinbase}."

## Consensus spec — Domain separation (§sec:domainsep)

- [ ] #domainsep-tags-preimage {Normative rule, §Domain separation intro}

  > "Domain tags are $32$-bit values placed in the preimages specified at each use site. The registry gives each value, its big-endian ASCII mnemonic and its active use or retired status. Use sites name the tag; values are not restated."

- [ ] #domainsep-registry-table {Normative domain-tag registry (table), §Domain separation}

  > "DOM_DIGEST 0x53505458 SPTX transaction-digest fold seed; DOM_LAST_OUTPUT 0x4C415354 LAST floating-output digest word; DOM_POW \valPOWDOM PoW-digest fold seed limb; DOM_POW_OUTER 0x5350504F SPPO outer BLAKE3 preimage tag of hashPow; DOM_EXEC 0x45584543 EXEC retired; no active use; DOM_BRIDGE_ROOT 0x42524F54 BROT header bridgeRoot outer fold; DOM_HIST_LEAF 0x484C4546 HLEF history-accumulator leaf over the id groups; DOM_HIST_NODE 0x484E4F44 HNOD history-accumulator node, outer permutation; DOM_HIST_BAG 0x48424147 HBAG history-accumulator bagging step and seed; DOM_NULLIFIER 0x4E554C4C NULL release nullifier-set key; DOM_CHAIN_ID 0x43484944 CHID chain_id params fold; DOM_REGISTRY 0x52454749 REGI registry-leaf mutable-state commitment; DOM_BRIDGE_MINT 0x424D4E54 BMNT mint-commitment token_word; DOM_BRIDGE_SALT 0x42534C54 BSLT released-coin derived salt; DOM_BURN_BATCH 0x42424154 BBAT batch release-proof statement fold; DOM_RELEASE_VK / DOM_ANCHOR_VK retired; DOM_VK_COMMIT 0x564B434D VKCM release-VK commitment fold; DOM_CHAIN 0x574F4348 WOCH WOTS+ chain-step tweak; DOM_PK 0x574F504B WOPK WOTS+ leaf public-key compression; DOM_TREE 0x584D5353 XMSS key-tree internal-node tweak."
  >
  > "The payload tree uses the RFC~6962 $\mathtt{0x00}$/$\mathtt{0x01}$ leaf/node tags (Def.~\ref{def:payload})."

## Consensus spec — Coins and commitments

- [ ] #def-coin {Definition of coin, Ch. Coins and commitments}

  > "A coin is $(a,\mathit{owner},s)$, where $a$ is an amount (Def.~\ref{def:amounts}), $\mathit{owner}$ is an XMSS root (Def.~\ref{def:wots}), and $s$ is a Word salt. Output-floor requirements and exemptions are in Rule~\ref{rule:validtx}."

- [ ] #def-commitment {Definition of coin commitment, Def. def:commit}

  > "$C(a,\mathit{owner},s)=\htwo\bigl(\htwo(\mathrm{amount\_word}(a),\mathit{owner}),s\bigr)$. Every live coin uses this commitment. A released coin uses the derived salt of Def.~\ref{def:release}. Transaction-created coins publish their openings $(a,\mathit{owner},s)$ in the wire encoding (\S\ref{sec:txwire})."

- [ ] #def-wots-digits-checksum {Definition: WOTS+ digits and checksum, Def. def:wots}

  > "An owner is the Word root of a height-$h_{\rm XMSS}=\valXMSSHEIGHT$ binary key tree with $\valXMSSCAPACITY$ WOTS+ leaves. The algorithms below define this variant; RFC~8391 is not its wire or hash specification. [...] \textbf{Digits.} This signature scheme fixes $w=\valWOTSW$ (base $4$); $w$ is not a configurable parameter. Each chain has $w-1=\valWOTSCHAINLEN$ steps. Def.~\ref{def:digest} supplies message digits $\beta_0,\ldots,\beta_{127}$. Append five base-$4$ checksum digits, least-significant first: $\mathrm{cs}=\sum_{i=0}^{127}(w-1-\beta_i),\ \beta_{128+k}=\lfloor\mathrm{cs}/w^k\rfloor\bmod w\ (k\in[0,5))$. There are $\valWOTSCHAINS$ digits in total, each in $[0,w)$."

- [ ] #def-wots-chain-step {Definition: WOTS+ chain step, Def. def:wots}

  > "\textbf{Chain step.} For a Word $x$, chain index $i\in[0,\valWOTSCHAINS)$, absolute step index $j\in[0,w-1)$ and public randomizer $\mathit{kp\_seed}\in\F^{\valKPSEEDELEMS}$: $T=[\mathrm{DOM\_CHAIN},i,j,\mathit{kp\_seed},0^{12-3-\valKPSEEDELEMS}]$, $\mathrm{step}(x;i,j)=\Hsh([x\Vert T])[0:12]$. Thus $c_i^0$ is the secret Word, $c_i^{j+1}=\mathrm{step}(c_i^j;i,j)$, and $e_i=c_i^{w-1}$ is the chain end."

- [ ] #def-wots-leaf-node {Definition: WOTS+ leaf compression and XMSS tree node, Def. def:wots}

  > "\textbf{Leaf.} $\mathit{leaf}=\htwo\bigl(\mathrm{fold}(e_0;e_1,\ldots,e_{\valWOTSCHAINS-1}),[\mathrm{DOM\_PK},\mathit{kp\_seed},0^{12-1-\valKPSEEDELEMS}]\bigr)$.
  >
  > \textbf{Tree node.} For child Words $l,r$ and address randomizer $\mathit{kp\_tree}\in\F^{\valKPTREEELEMS}$: $\mathrm{node}(l,r;k,m)=\htwo\bigl(\htwo(l,r),[\mathrm{DOM\_TREE},k,m,\mathit{kp\_tree},0^{12-3-\valKPTREEELEMS}]\bigr)$. Here $k\in[0,h_{\rm XMSS})$ is the children's level ($0$ for leaves), and $m$ is the parent's index in level $k+1$. The root is the sole node at level $h_{\rm XMSS}$."

- [ ] #def-wots-verification {Normative verification algorithm, Def. def:wots}

  > "\textbf{Verification.} Parse and range-check the signature under Def.~\ref{def:sig}. The verifier MUST use the transmitted $\mathit{kp\_seed}$ for the chain and leaf computations and MUST NOT re-derive it from $\mathit{kp\_tree}$.
  > 1. For every chain $i$, start at $\sigma_i$ and apply $\mathrm{step}$ for $j=\beta_i,\ldots,w-2$ to recover $e_i$; an empty step range leaves $\sigma_i$ unchanged.
  > 2. Compute the leaf above; set $x$ to that leaf and $q=\ell$.
  > 3. For $k=0,\ldots,h_{\rm XMSS}-1$, set $m=\lfloor q/2\rfloor$. If $q$ is even, replace $x$ by $\mathrm{node}(x,\mathit{auth}[k];k,m)$; otherwise replace it by $\mathrm{node}(\mathit{auth}[k],x;k,m)$. Set $q=m$.
  > 4. Accept iff $x=\mathit{owner}$.
  >
  > The wire signature for a fixed key, leaf and digest is deterministic."

## Consensus spec — The state tree: definitions, leaves and root

- [ ] #def-state-tree {Definition of the state tree, Ch. The state tree}

  > "$S$ is a fixed-depth binary sparse Merkle tree keyed by slot index. Each occupied slot holds one coin commitment; an empty slot holds $\EMPTY$. Equal commitments at different slots represent distinct coins. Spending clears the recorded slot."

- [ ] #def-depth-path {Definition: index keying, depth and authentication path, Def. def:depth}

  > "The depth is $d_{\rm state}=\valTREEDEPTH$ and $\mathrm{CAPACITY}=2^{d_{\rm state}}=\valCAPACITY$. An authentication path has $d_{\rm state}$ sibling Words, leaf-side first. Starting with the leaf value, combine with sibling $k$ using $\htwo$: the current node is the left child if bit $k$ of the slot index is zero, and the right child otherwise, for $k=0,\ldots,d_{\rm state}-1$. The index is a $d_{\rm state}$-bit path, not a field element. Registry and nullifier trees use this depth and node hash under Def.~\ref{def:bridgeimt}, with leaf formats and keying in Defs.~\ref{def:registry} and~\ref{def:nullifierset}."

- [ ] #leaf-nonempty-commitment {Definition: leaf encoding and nonempty-commitment rule}

  > "A live leaf is its commitment $C$, without additional hashing. An empty leaf is $\EMPTY$ (Def.~\ref{def:word}). A new commitment MUST satisfy $C\ne\EMPTY$ (\texttt{CommitmentIsEmpty})."

- [ ] #def-ops-mem-nonmem {Definition of tree operations and parent-root checks, Def. def:ops}

  > "$\Mem(C,i,R)\Leftrightarrow$ slot $i$ under root $R$ holds $C$; $\NonMem(i,R)\Leftrightarrow$ slot $i$ under root $R$ holds $\EMPTY$; $S.\ins(C)$ at $i$: $\EMPTY\to C$; $S.\del(C)$ at $i$: $C\to\EMPTY$. Spends MUST prove $\Mem(C,i,R_{\mathrm{prev}})$; inserts MUST prove $\NonMem(i,R_{\mathrm{prev}})$ (Rule~\ref{rule:indep}). These are parent-root checks; the running state and its root advance by authenticated leaf updates in P5 order, subject to P2/P3. Registry and nullifier inserts instead use the two-leaf splices of Def.~\ref{def:bridgeimt}."

- [ ] #def-stateroot-empty {Definition of state root and empty-tree root, Def. def:stateroot}

  > "$R=\mathrm{root}(S)$, computed by Def.~\ref{def:depth}. The empty-tree root is $z_{d_{\rm state}}$, where $z_0=\EMPTY$ and $z_{k+1}=\htwo(z_k,z_k)$. Header and proof bindings are specified in Def.~\ref{def:header} and \S\ref{sec:proofs}."

## Consensus spec — The state tree: explicit placement rules P1–P9 (Def. def:placement)

- [ ] #placement-intro {Definition preamble: explicit placement, Def. def:placement}

  > "The body records a slot for every transaction input and output, matured coinbase insert and release (Def.~\ref{def:bodygrammar}). Explicit placement applies only to $S$. Let $S_{\mathrm{prev}}$ be the parent state with root $R_{\mathrm{prev}}$, and $S_{\mathrm{run}}$ that state after the preceding operations in P5 order. Every placement MUST satisfy:"

- [ ] #placement-p1-range {Normative rule P1, Def. def:placement}

  > "P1 (range). $0\le i<\mathrm{CAPACITY}$ (\texttt{IndexOutOfRange})."

- [ ] #placement-p2-input {Normative rule P2, Def. def:placement}

  > "P2 (input). $S_{\mathrm{prev}}[i]=C_{\mathrm{in}}$ (\texttt{InputSlotMismatch}) and $i$ has not already been consumed in this block (\texttt{InputSlotConsumed}). Duplicate-input checks identify slots, not commitment values. Distinct slots with equal commitments MAY both be consumed."

- [ ] #placement-p3-insert {Normative rule P3, Def. def:placement}

  > "P3 (insert). $S_{\mathrm{prev}}[i]=\EMPTY$ and $S_{\mathrm{run}}[i]=\EMPTY$ (\texttt{OutputSlotOccupied}). An insertion with no eligible slot is invalid."

- [ ] #placement-p4-selection {Normative rule P4, Def. def:placement}

  > "P4 (selection). The producer MAY choose any slot satisfying P1--P3; no allocator policy is required by consensus."

- [ ] #placement-p5-order {Normative rule P5: operation order, Def. def:placement}

  > "P5 (order). Apply operations and compute \texttt{executionRoot} (Def.~\ref{def:execroot}) in this order: (1) matured coinbase inserts in ring-pop order, with $\mathit{tx\_index}=0$; (2) transactions $k=1,\ldots,n_{\mathrm{tx}}$ in body order, each with input deletions, output insertions, then its version-$2$ lock or version-$3$ registration operation; (3) all releases in release-section order (Def.~\ref{def:relayedextra}, Rule~\ref{rule:bridgeposition}), each with $\mathit{tx\_index}=n_{\mathrm{tx}}$. The block's own coinbase enters the ring, not $S$. Commuting writes MAY be reordered only if P2/P3 are evaluated as if applied in this order."

- [ ] #placement-p6-identity {Normative rule P6: placement excluded from digest, Def. def:placement}

  > "P6 (identity). Placement is block data and is excluded from $\dig(\mathit{tx})$ and $\mathit{txid}$ (Def.~\ref{def:digest}); changing only placement does not change either. An input signature authorizes $C_{\mathrm{in}}$, not its slot. If several live slots hold the same $C_{\mathrm{in}}$, the same unexpired signed transaction may consume any one of them, including in separate inclusions; it never authorizes different outputs."

- [ ] #placement-p7-binding {Normative rule P7: execution root binds slots, Def. def:placement}

  > "P7 (binding). The \texttt{executionRoot} computation MUST include the recorded slots (\texttt{ExecRootMismatch}). Proof-path binding is specified in Def.~\ref{def:blockproof}."

- [ ] #placement-p9-size {Normative rule P9, Def. def:placement}

  > "P9 (size). Placement bytes count toward the serialized body size (Rule~\ref{rule:bodysize}); fee accounting follows Rules~\ref{rule:validtx}(4) and~\ref{rule:basefee}."

## Consensus spec — Transactions

- [ ] #def-transaction-shapes {Definition of transaction and per-version output counts, Def. def:transaction}

  > "A transaction contains a version, input and output lists, fee ceiling, expiry height, version-specific fields and one signature per input. All versions require $1\le n_{\mathrm{in}}\le\MAXIN$; output counts are: txVersion 1 ordinary spend $1,\ldots,\MAXOUT$; 2 bridge lock $1$; 3 bridge registration $1$. Here $\MAXIN=\valMAXINPUTS$ and $\MAXOUT=\valMAXOUTPUTS$. Coinbase and releases are separate body items, not transactions."

- [ ] #def-txexpiry {Normative rule: transaction expiry, Def. def:txexpiry}

  > "A transaction MUST have $1\le\mathit{expiry\_height}\le A_{\max}$. Inclusion at height $h>\mathit{expiry\_height}$ is invalid (\texttt{ExpiredTx}). Expiry is signed by Def.~\ref{def:digest}."

- [ ] #def-digest-initial-word {Definition: canonical digest initial Word and signing-domain pair, Def. def:digest}

  > "$\mathit{txid}=\dig(\mathit{tx})$ is a Word. Let $v=\texttt{txVersion}$, $(f_0,f_1)$ be the low/high $16$-bit limbs of $\mathit{fee\_max}$, and $(e_0,e_1)$ those of $\mathit{expiry\_height}$ (Def.~\ref{def:amounts}). Let $(N_0,N_1)$ and $(D_0,D_1)$ be the low/high $16$-bit limbs of \texttt{network\_id} and \texttt{fork\_id}. The signer uses the pair expected at inclusion; validation uses the pair prescribed at the actual inclusion height (Transaction signing domain). The initial Word is $W_0=[\mathrm{DOM\_DIGEST},v,n_{\mathrm{in}},n_{\mathrm{out}},f_0,f_1,e_0,e_1,N_0,N_1,D_0,D_1]$."

- [ ] #def-digest-appended-words {Definition: canonical digest body Words and version suffix, Def. def:digest}

  > "Append the following Words, in order: 1. Each input's full commitment, in input order (Def.~\ref{def:commit}). 2. Each output's full commitment, in output order, except the last output contributes $\htwo(\htwo([\mathrm{DOM\_LAST\_OUTPUT},0^{11}],\mathit{owner}_{\mathrm{last}}),s_{\mathrm{last}})$ instead. 3. The version-specific suffix: Version 1 none; 2 $\mathit{mint\_commitment}$, $\mathit{chain\_id}$, $\mathrm{amount\_word}(a_{\mathrm{lock}})$; 3 $\mathit{chain\_id}$. [...] For the resulting list $W_0,\ldots,W_{N-1}$, set $\dig(\mathit{tx})=\mathrm{fold}(W_0;W_1,\ldots,W_{N-1})$. There is no padding or length suffix. $N=1+n_{\mathrm{in}}+n_{\mathrm{out}}$ plus $0$, $3$, or $1$ for versions~1, 2, or~3 respectively. The digest signs the fee ceiling, not the realized fee, and omits the last output's amount and all placement slots."

- [ ] #def-digest-message-expansion {Definition: WOTS+ message expansion, Def. def:digest}

  > "\textbf{WOTS+ message expansion.} Let $M_i=\Hsh([\dig(\mathit{tx})\Vert\mathrm{DOM\_DIGEST},0^{11}])[i]\bmod 2^{16}\ (i\in[0,16))$. Read each permutation output as its canonical field representative. The $128$ message digits are lane-major, least-significant base-$4$ digit first within each lane: $\beta_j=\bigl\lfloor M_{\lfloor j/8\rfloor}/4^{j\bmod8}\bigr\rfloor\bmod4\ (j\in[0,128))$. Append the five checksum digits of Def.~\ref{def:wots}."

- [ ] #def-sig-encoding {Definition: signature encoding and parse rejects, Def. def:sig}

  > "Every real input carries one XMSS signature over the shared $\dig(\mathit{tx})$, verified against that input's owner by Def.~\ref{def:wots}. Serialize each signature in this order: Chain values $\sigma_0,\ldots,\sigma_{\valWOTSCHAINS-1}$ ($\valWOTSCHAINS$ Words); $\mathit{kp\_seed}$ ($\valKPSEEDELEMS$ field elements, each u32); $\mathit{auth}$ ($\valAUTHNODES$ Words, leaf-side first); $\ell$ (u32, $\ell<\valXMSSCAPACITY$); $\mathit{kp\_tree}$ ($\valKPTREEELEMS$ field elements, each u32). The total is $\valSIGBYTES$ bytes. A parser MUST reject a different length, an out-of-range leaf index or any non-canonical field element (Def.~\ref{def:word}). The signature carries no separate public-key field; verification reconstructs the owner root."

## Consensus spec — Canonical wire encoding (§sec:txwire)

- [ ] #txwire-field-layout {Normative wire layout table, §Canonical wire encoding}

  > "The included transaction serialization is its payload-tree leaf (Def.~\ref{def:payload}). Fields appear in the order below; all integers are unsigned little-endian. txVersion 1 byte u8, 1, 2, or 3; n_in, n_out 1 each u8; counts as defined above; fee_max 8 u64, $\le A_{\max}$; signed fee ceiling; expiry_height 8 u64; Def.~\ref{def:txexpiry}; Version-specific fields variable v1: absent; v2: \S\ref{sec:bridgewire}; v3: \S\ref{sec:bridgeregisterwire}; Per input: amount 8 u64, $\le A_{\max}$; owner, salt 48 each Words; idx 4 u32, $<\mathrm{CAPACITY}$; consumed slot (P2); sig_len, sig $4+\valSIGBYTES$ u32 length equal to $\valSIGBYTES$, then the signature bytes of Def.~\ref{def:sig}; Per output: amount 8 u64, $\le A_{\max}$; owner, salt 48 each Words; idx 4 u32, $<\mathrm{CAPACITY}$; inserted slot (P3)."

- [ ] #txwire-deser-rejects {Normative rule: deserialization rejects, §Canonical wire encoding}

  > "Input and output records follow their list order. Deserialization MUST reject an unsupported version, an invalid count, an out-of-range amount, fee ceiling, expiry or slot, a malformed signature, a non-canonical field element, a short buffer or trailing bytes. Version-specific parse requirements also apply. The producer assigns placement slots at inclusion under Def.~\ref{def:placement}~P6--P9."

- [ ] #txwire-unplaced-relay {Normative paragraph: unplaced relay form, §Canonical wire encoding}

  > "Standalone relay and mempool transactions use the same wire layout above; no fields are omitted. Wallets emit each input and output \texttt{idx} as four zero bytes. These are placeholders, not requests to consume or insert at slot zero. Other in-range values can parse, but confer no placement authority; the producer selects and validates all slots against the inclusion parent under Def.~\ref{def:placement}. The last output amount is provisional; inclusion follows the floating-output rule below. Relay admission is local node policy."

- [ ] #txwire-floating-output {Normative rule: floating output, §Canonical wire encoding}

  > "The producer MUST preserve all signed fields and set only the last output's amount to the residual satisfying Rule~\ref{rule:validtx}'s conservation equation at inclusion. The resulting transaction MUST satisfy that rule's amount, output-floor and fee-ceiling requirements."

## Consensus spec — Bridge: Trees

- [ ] #bridgeimt-structure {Definition: bridge IMT structure and key order, Def. def:bridgeimt}

  > "The registry and nullifier trees use the depth, capacity and node hash of Def.~\ref{def:depth}. Each occupied leaf stores a Word key and a successor $(\mathit{next\_index},\mathit{next\_value})$. Keys are ordered lexicographically by unsigned limbs, limb~$11$ first; successor value zero denotes $+\infty$. Zero is reserved for the sentinel and MUST NOT be inserted as a real key. The key is not a slot index."

- [ ] #bridgeimt-genesis-capacity {Definition: IMT genesis sentinel and capacity, Def. def:bridgeimt}

  > "At genesis, slot~$0$ holds the tree-specific hashed sentinel with key zero and successor $(0,0)$; all other slots are $\EMPTY$. The next index $i_{\rm next}$ is initially $1$. Each tree admits at most $\mathrm{CAPACITY}-1$ real entries."

- [ ] #bridgeimt-insertion {Normative rule: IMT insertion, Def. def:bridgeimt}

  > "Insertion of key $v$ requires a predecessor with key $u<v$ and either successor value $v_{\rm next}=0$ or $v<v_{\rm next}$. An insertion is invalid if its key already exists or $i_{\rm next}\ge\mathrm{CAPACITY}$. The new leaf occupies $i_{\rm next}$ and inherits the predecessor's former successor; the predecessor is repointed to $(i_{\rm next},v)$, and $i_{\rm next}$ increments. Both leaf changes determine the new root. Allocation and insertion proofs follow Def.~\ref{def:bridgeallocation}."

- [ ] #bridgeimt-no-delete {Normative rule: IMT entries never deleted; disconnect, Def. def:bridgeimt}

  > "Entries are never deleted on the canonical chain. Disconnect removes the block's appends, restores predecessor pointers and rewinds $i_{\rm next}$ (Rule~\ref{rule:reorg}). Leaf encodings and permitted in-place updates are defined separately for each tree."

- [ ] #def-nullifier-key-leaf {Definition: chain-separated nullifier key and leaf, Def. def:nullifierset}

  > "The nullifier set follows Def.~\ref{def:bridgeimt}, with root $\mathit{nullifierRoot}$. For a release from $\mathit{chain\_id}$ with nullifier $\mathit{nf}$, its stored key is $v=\htwo(\mathit{chain\_id},\htwo(\mathit{nf},[\mathrm{DOM\_NULLIFIER},0^{11}]))$. A leaf and its sorted-successor pointer hash as $\mathrm{leaf}=\htwo(v,\htwo(\mathit{next\_value},[\mathit{next\_index},0^{11}]))$. The sentinel uses this leaf formula with $(v,\mathit{next\_value},\mathit{next\_index})=(0,0,0)$. Only insertion and predecessor-pointer updates are permitted. Implementations MUST reproduce \path{conformance/nullifier_kats.json}, including the genesis root."

## Consensus spec — Bridge: Registry

- [ ] #registry-chain-id {Definition: registry identity chain_id, Def. def:registry}

  > "The registry follows Def.~\ref{def:bridgeimt}, with root $\mathit{registryRoot}$ and one leaf per registered $\mathit{chain\_id}$. \paragraph{Identity.} For the five Words $(P_0,\ldots,P_4)=\mathrm{enc}(\mathit{params})$ of Def.~\ref{def:register}, the identity is $\mathit{chain\_id}=\mathrm{fold}([\mathrm{DOM\_CHAIN\_ID},0^{11}];P_0,\ldots,P_4)$. The parameters are immutable for the lifetime of this identity."

- [ ] #registry-leaf-encoding {Definition: registry leaf encoding (aux, mutable, leaf), Def. def:registry}

  > "A registered leaf for key $\mathit{chain\_id}$ with successor $(\mathit{next\_index},\mathit{next\_value})$ commits $\mathit{anchor\_state}$, a reserved monotonicity counter (two $16$-bit limbs [...]), $64$-bit $\mathit{balance}$ (four $16$-bit limbs $\mathit{bal}_0,\ldots,\mathit{bal}_3$), and reserved $\mathit{last\_advance\_height}$ (two $16$-bit limbs). [...] $\mathit{aux} := [\mathrm{DOM\_REGISTRY},\mathit{mono}_{\mathrm{lo}},\mathit{mono}_{\mathrm{hi}},\mathit{bal}_0,\mathit{bal}_1,\mathit{bal}_2,\mathit{bal}_3,\mathit{lah}_{\mathrm{lo}},\mathit{lah}_{\mathrm{hi}},0^3]$, $\mathit{mutable} := \htwo(\mathit{anchor\_state},\mathit{aux})$, $\mathrm{leaf} := \htwo(\htwo(\mathit{chain\_id},\mathit{mutable}),\htwo(\mathit{next\_value},[\mathit{next\_index},0^{11}]))$ where [...] $\mathit{balance}=\mathit{bal}_0+2^{16}\mathit{bal}_1+2^{32}\mathit{bal}_2+2^{48}\mathit{bal}_3$ [...] (each limb MUST lie in $[0,2^{16})$; the $16$-bit limb convention of Def.~\ref{def:amounts}). $\mathit{next\_index}$ occupies limb~$0$ of its Word; $\mathit{next\_value}$ is the successor key."

- [ ] #registry-reserve-updates {Normative rule: reserve balance updates and lock overflow bound, Def. def:registry}

  > "\paragraph{Reserve updates.} Locks credit and releases debit the $64$-bit balance in place, preserving the leaf's key, successor and static-anchor fields (Rule~\ref{rule:staticanchor}). A lock credit is valid only if $\mathit{balance}+a_{\mathrm{lock}}<2^{64}$, using exact integer arithmetic. Release eligibility and debit follow Rule~\ref{rule:bridgein}(0), (4)."

- [ ] #registry-genesis {Definition: registry genesis sentinel, Def. def:registry}

  > "\paragraph{Genesis.} The sentinel's $\mathit{anchor\_state}$, counter, balance and last-advance height are zero. It uses the leaf hash above. The resulting genesis root is pinned in \S\ref{app:kat}."

- [ ] #rule-staticanchor {Consensus Rule: Static anchor, rule:staticanchor, with reserved-fields preamble}

  > "The encoded fields $\mathit{mono}$, $\mathit{last\_advance\_height}$, $\mathit{recovery\_rule}$ and $\mathit{staleness\_window}$ are reserved. Their encodings are fixed by Defs.~\ref{def:registry} and~\ref{def:register}; this rules version defines no anchor-update or recovery operation. [Rule] Every permitted operation, including balance updates and registry splices, MUST preserve $\mathit{anchor\_state}$, the monotonicity counter and $\mathit{last\_advance\_height}$ on every existing registered leaf."

## Consensus spec — Bridge: Registration (§sec:bridgeregister)

- [ ] #def-register-params {Definition: registration record and enc(params), Def. def:register}

  > "A version-$3$ transaction has the funding inputs and single floating output of Chapter~\ref{sec:tx}, plus the parameter fields below. It burns \texttt{REGISTRATION\_FEE} and inserts one registry entry under Rule~\ref{rule:bridgeregister}. The canonical hash encoding $\mathrm{enc}(\mathit{params})$ is five Words in Word-index order: burn_contract Word 0; anchor_genesis Word 1; recovery_rule Word 2 (Reserved; $\EMPTY$ denotes NONE); release_vk_commit Word 3; envelope_version Word 4, limb 0; staleness_window Word 4, limb 1 (Reserved). Word~4 is $[\mathit{envelope\_version},\mathit{staleness\_window},0^{10}]$. All five Words are canonical; $\mathit{envelope\_version}$ and $\mathit{staleness\_window}$ are serialized as \texttt{u32}."

- [ ] #def-register-vk-commit {Definition: release_vk_commit computation, Def. def:register}

  > "Compute $\mathit{release\_vk\_commit}$ from the parsed verifier-only data: concatenate all constants/sigmas cap hashes in cap-index order (eight field elements each), then the eight-element circuit digest. Let $m$ be the cap-hash count and start with $A_0=[\mathrm{DOM\_VK\_COMMIT},m,0^{10}]$. Split the concatenation into consecutive $12$-element chunks $W_0,\ldots,W_{r-1}$, crossing hash boundaries; zero-pad only the final chunk. The commitment is $\mathrm{fold}(A_0;W_0,\ldots,W_{r-1})$."

- [ ] #def-envelope-profile {Definition: canonical proof envelope and verifier profile selection, Def. def:envelope}

  > "Each supported $\mathit{envelope\_version}$ selects one exact release verifier profile (\S\ref{sec:verifierprofile}): batch release-proof and VK encodings, common circuit data, transcript, FRI parameters and the batch release public-input (PI) layout (Def.~\ref{def:release}). At launch, $\mathit{envelope\_version}$ MUST equal $\valEnvelopeVersion$. Supplied proof or VK bytes MUST NOT replace the profile's common data or verifier parameters. VK bytes contain only the verifier-only data committed by $\mathit{release\_vk\_commit}$ (Def.~\ref{def:register})."

- [ ] #def-envelope-canonical-bytes {Normative rule: canonical proof/VK encoding, Def. def:envelope}

  > "Proof and VK bytes MUST be in canonical encoding: decoding them and re-encoding the result MUST reproduce the input exactly. Bytes with trailing data, or with a field element or hash limb outside its canonical range, are invalid even where a permissive decoder would accept them."

- [ ] #def-envelope-d-release {Definition: dummy preprocessed table commitment D_release, Def. def:envelope}

  > "Launch release verifier profiles use only an all-zero column of the inner trace's height (the dummy preprocessed table), retaining the proof format for AIRs without preprocessed data. The eight-element commitment $D_{\rm release}\in\F^8$ for envelope version $\valEnvelopeVersion$ is $D_{\rm release}=(\valDReleaseFirst,\ \valDReleaseLast)$. These are canonical field elements in public-input order, computed from the dummy table under the production profile and exported in \path{node/test/fixtures/release_accept.json}. Release verification MUST pin the suffix to this value under Def.~\ref{def:release}."

- [ ] #register-wire-format {Normative rule: registration wire format, §sec:bridgeregisterwire}

  > "After the common prefix through $\mathit{expiry\_height}$ (\S\ref{sec:txwire}), encode the $200$-byte parameter blob: Words~0--3 of Def.~\ref{def:register}, then $\mathit{envelope\_version}$ and $\mathit{staleness\_window}$ as two \texttt{u32} values. Follow it with the common input and output records. The two integers MUST be canonical field values because they occupy Word~4 in the hash encoding. Registration parsing requires version~3, exactly one output, canonical fields and no truncation or trailing bytes. The identity $\mathit{chain\_id}$ is derived by Def.~\ref{def:registry} and is not transmitted separately. The transaction digest appends it under Def.~\ref{def:digest}."

- [ ] #register-exec-leaf {Definition: registration execution leaf, §sec:bridgeregisterexec}

  > "This transaction's contribution to \texttt{executionRoot} (Def.~\ref{def:execroot}) is $\mathrm{leaf}_i = \htwo([5,\mathit{tx\_index},0^{10}],\ \htwo(\mathit{chain\_id},\mathit{chain\_id}))$. $\mathit{tx\_index}$ is the transaction's $1$-based block-order index (Def.~\ref{def:placement}~P5); the ten trailing zeros include the two zero slot limbs. The operation inserts no coin into $S$. Its registry insertion follows Rule~\ref{rule:bridgeregister}, transforming $\mathit{registryRoot}_{\mathrm{prev}}$ into $\mathit{registryRoot}_{\mathrm{next}}$."

- [ ] #rule-bridgeregister-conditions {Consensus Rule: Registration (1)-(4), rule:bridgeregister}

  > "A \texttt{BRIDGE\_REGISTER} transaction (Def.~\ref{def:register}) is valid only if all hold: (1) Well-formed parameters. The parameter blob deserializes exactly (\S\ref{sec:bridgeregisterwire}); a malformed or non-canonical blob is invalid (\texttt{BridgeRegisterMalformed}). (2) Envelope conformance. $\mathit{envelope\_version}$ identifies a supported profile under Def.~\ref{def:envelope}; an unsupported version is invalid (\texttt{BridgeRegisterEnvelopeViolation}). (3) Uniqueness. $\mathit{chain\_id}$ is absent from the carried $\mathit{registryRoot}$ (Def.~\ref{def:registry}); a $\mathit{chain\_id}$ already registered is invalid (\texttt{BridgeRegisterDuplicate}). (4) Fee. The transaction satisfies Rule~\ref{rule:validtx}'s conservation equation with $f_{\mathrm{reg}}=\texttt{REGISTRATION\_FEE}$, burned in addition to the ordinary realized fee. Its security fee uses the gross input sum under Rule~\ref{rule:secfee}, without deducting the registration fee. Its output amount is the residual defined in \S\ref{sec:txwire}."

- [ ] #rule-bridgeregister-effect {Consensus Rule: Registration effect and application order, rule:bridgeregister}

  > "Successful registration inserts the leaf of Def.~\ref{def:registry} with $\mathit{balance}=0$, $\mathit{anchor\_state}=\mathit{anchor\_genesis}$, monotonicity counter zero and $\mathit{last\_advance\_height}=0$. The registration is applied against the carried $\mathit{registryRoot}$ only after envelope~(2), duplicate~(3) and fee~(4) checks succeed."

## Consensus spec — Bridge: Lock (§sec:bridge)

- [ ] #def-bridgelock-shape {Definition: bridge-lock transaction shape, Def. def:bridgelock}

  > "A version-$2$ transaction moves $a_{\mathrm{lock}}$ into a registered spend layer's reserve. It has at least one input and exactly one ordinary floating output (Chapter~\ref{sec:tx}); the lock itself creates no coin in $S$. Minting on the destination spend layer is outside Specie consensus. Validation MUST enforce:"

- [ ] #bridgelock-i-registered {Normative rule (i): lock chain registered and reserve credit, Def. def:bridgelock}

  > "(i) $\mathit{chain\_id}$ is registered (\texttt{BridgeLockUnregisteredChain}). Its reserve increases by exactly $a_{\mathrm{lock}}$, subject to Def.~\ref{def:registry}; all other entries and its non-balance fields are unchanged."

- [ ] #bridgelock-ii-min-lock {Normative rule (ii): MIN_LOCK_AMOUNT, Def. def:bridgelock}

  > "(ii) $\texttt{MIN\_LOCK\_AMOUNT}\le a_{\mathrm{lock}}\le A_{\max}$, where $\texttt{MIN\_LOCK\_AMOUNT}=\valMINLOCKAMOUNT$ units (the smallest gross amount satisfying $a-\lfloor 40a/10^4\rfloor\ge\FLOOR$) ensures every minimum-sized lock remains releasable above $\FLOOR$ under Rule~\ref{rule:secfee}'s terminal release-fee rate."

- [ ] #bridgelock-iii-v-floor-conservation {Normative rules (iii)-(v): floor, mint commitment, conservation, Def. def:bridgelock}

  > "(iii) Its single floating output satisfies $\mathit{amount}\ge\FLOOR$ (\texttt{BelowFloor}; Rule~\ref{rule:validtx}(3)). (iv) $\mathit{mint\_commitment}$ equals the derivation in Def.~\ref{def:mintcommit} from the carried opening and the credited $\mathit{chain\_id}$. (v) Rule~\ref{rule:validtx}'s conservation equation holds at the including block's base fee, with the signed $a_{\mathrm{lock}}$ and $f_{\mathrm{reg}}=0$. The locked amount is reserve value, not a fee."

- [ ] #def-mintcommit {Definition: mint commitment, Def. def:mintcommit}

  > "For Word values $\mathit{chain\_id}$, $\mathit{dest}$ and $\mathit{nonce}$, and a canonical field value $\mathit{mint\_selector}<p$, the mint commitment is $\mathit{token\_struct}=[\mathrm{DOM\_BRIDGE\_MINT},\mathit{mint\_selector},0^{10}]$, $\mathit{token\_word}=\htwo(\mathit{token\_struct},\mathit{chain\_id})$, $\mathit{mint\_commitment}=\htwo(\htwo(\mathit{token\_word},\mathit{dest}),\mathit{nonce})$. Consensus does not require nonce uniqueness; [...] Specie keys reserves only by $\mathit{chain\_id}$."

- [ ] #bridgelock-digest-suffix {Definition: v2 digest suffix Words, §sec:bridgedigest}

  > "The version-$2$ encoding is defined in Def.~\ref{def:digest}. For the bindings in \S\ref{sec:bridgebind}, its suffix Words are $W_{\mathrm{mint}}=\mathit{mint\_commitment}$, $W_{\mathrm{chain}}=\mathit{chain\_id}$ and $W_{\mathrm{lock}}=\mathit{lock\_word}=\mathrm{amount\_word}(a_{\mathrm{lock}})$."

- [ ] #bridgelock-wire {Normative rule: v2 wire format, §sec:bridgewire}

  > "After the common prefix through $\mathit{expiry\_height}$ (\S\ref{sec:txwire}), encode: chain_id 48 Word; $a_{\mathrm{lock}}$ 8 u64, $\le A_{\max}$; mint_selector 4 u32, $<p$; dest 48 Word; nonce 48 Word. Then encode the common input and output records. Require version~2 and $n_{\mathrm{out}}=1$. Reject missing opening fields, out-of-range integers, non-canonical Words, a short buffer or trailing bytes, in addition to the common parse checks. The mint commitment is derived, not transmitted."

- [ ] #bridgelock-exec-leaf {Definition: lock execution leaf, §sec:bridgeexec}

  > "The lock's execution leaf is $\mathrm{leaf}_i=\htwo([3,\mathit{tx\_index},0^{10}],\htwo(\mathit{lock\_word},\mathit{mint\_commitment}))$. Here $\mathit{tx\_index}$ is the transaction's one-based body index (P5), and $\mathit{lock\_word}$ is defined in \S\ref{sec:bridgedigest}. The tag is $3$ and the slot limbs are zero (Def.~\ref{def:execroot}). The registry credit is Def.~\ref{def:bridgelock}. Block-proof bindings are specified in \S\ref{sec:bridgebind}."

## Consensus spec — Bridge: Release definitions, wire and execution leaf (§sec:bridgein)

- [ ] #release-intro-sequential {Normative intro: release is a block effect applied sequentially, §sec:bridgein}

  > "A \texttt{BRIDGE\_RELEASE} is a proof-driven block effect, not a transaction. One or more releases for the same registered spend layer are authorized together by a position-independent batch release proof ($\Pi_{\mathrm{meta}}$). The node verifies each batch release proof and applies Rule~\ref{rule:bridgein} sequentially across all releases in block order."

- [ ] #def-release-fee {Definition and normative bounds: release fee, net, floor and max amount, Def. def:release}

  > "At inclusion height $h$ with era $k=\lfloor h/\texttt{HALVING\_INTERVAL}\rfloor$, a release of gross amount $a$ pays a protocol release fee $\mathit{release\_fee}(a,h)=\max(\FFEE,\lfloor 2\,r_{\mathrm{bps}}[k]\,a / 10^4\rfloor)$, $\mathit{net}=a-\mathit{release\_fee}(a,h)$, where $r_{\mathrm{bps}}[k]$ is the security-fee schedule of Rule~\ref{rule:secfee}. The release fee is paid to the coinbase (Rule~\ref{rule:coinbase}); no dynamic base-fee burn applies to releases. The gross and net amounts MUST satisfy $\mathit{net}\ge\FLOOR$ (\texttt{BridgeReleaseBelowFee}) and $a\le\texttt{MAX\_RELEASE\_AMOUNT}$ (\texttt{BridgeReleaseAmountLimitExceeded}; Table~\ref{tab:consts}). Native validation and the composed block proof MUST enforce both bounds."

- [ ] #def-release-batch-domain {Definition: batch release authorization and named signing domain, Def. def:release}

  > "A batch release proof ($\Pi_{\mathrm{meta}}$) authorizes an ordered sequence of $1\le b_{\mathrm{cnt}}\le\texttt{MAX\_BRIDGE\_PROOFS}$ releases $(a_j,\mathit{dest\_owner}_j,\mathit{nf}_j)$ for $j\in[0,b_{\mathrm{cnt}})$ on one registered spend layer without binding Specie roots, transaction indices or state-tree slots. Each burn names the signing-domain pair it targets (the \texttt{network\_id} and \texttt{fork\_id} of \S\ref{sec:signingdomain}); a release is valid only on the side whose active pair equals the named domain, so a batch names one domain for all its burns. A burn valid before a replay-isolating fork is claimable only on the side that keeps the old pair [...], and a token that has been burned cannot be burned again."

- [ ] #def-release-batch-digest {Definition: batch_digest fold, Def. def:release}

  > "$\mathit{batch\_digest}=\mathrm{fold}([\mathrm{DOM\_BURN\_BATCH},b_{\mathrm{cnt}},n_0,n_1,d_0,d_1,0^{6}];\ \mathrm{amount\_word}(a_0),\mathit{dest\_owner}_0,\mathit{nf}_0,\ldots,\mathrm{amount\_word}(a_{b_{\mathrm{cnt}}-1}),\mathit{dest\_owner}_{b_{\mathrm{cnt}}-1},\mathit{nf}_{b_{\mathrm{cnt}}-1})$, where $(n_0,n_1,d_0,d_1)$ are the four 16-bit limbs of the named pair $(\texttt{network\_id},\texttt{fork\_id})$, packed low limb first as transaction structure Words pack that pair (limbs 8--11). The seed is one Word of twelve field elements; the pair is not a single limb. The batch proof generator constrains every burn event's recorded domain to equal the batch domain; folding a supplied domain without the per-burn equality is not sufficient."

- [ ] #def-release-pi-layout {Definition: batch release public inputs (49 + 8 = 57), Def. def:release}

  > "A batch release proof exposes $49$ statement field elements (four Words and one scalar) in this order: $\mathrm{PI}=(\mathit{chain\_id},\mathit{anchored\_head},\mathit{burn\_contract},\mathit{batch\_digest},b_{\mathrm{cnt}})$. [...] Flatten each Word in limb order $0,\ldots,11$ in the four-Word order above, followed by the canonical scalar $b_{\mathrm{cnt}}$. Under the release-wrapper interface (\S\ref{sec:verifierprofile}), the serialized proof body is followed by an eight-byte little-endian public-input count, then that many field elements, each encoded as four little-endian bytes. The batch release wrapper has $49$ statement elements followed by $8$ preprocessed-commitment elements. Verification MUST reject a count other than $57$; the PI data occupies $228$ bytes."

- [ ] #def-release-pi-d-release-pin {Normative rule: PI[49:57] = D_release on both sides, Def. def:release}

  > "The proof authenticates all $57$ elements. Native release verification and the chain aggregate MUST also require $\mathrm{PI}[49{:}57]=D_{\rm release}$ for the registered envelope version (Def.~\ref{def:envelope}). A verified proof failing this equality is invalid (\texttt{BridgeReleaseUnboundPI})."

- [ ] #def-release-proof-statement {Definition: what the batch release proof establishes, Def. def:release}

  > "Here $\mathit{chain\_id}$, $\mathit{anchored\_head}$ and $\mathit{burn\_contract}$ bind the registered spend layer, anchor and contract. For each $j\in[0,b_{\mathrm{cnt}})$, the batch release proof MUST establish that a valid remote burn of gross amount $a_j$ for recipient $\mathit{dest\_owner}_j$ occurred on that spend layer and contract under $\mathit{anchored\_head}$ with some remote identifier $\mathit{burn\_id}_j$ satisfying $\mathit{nf}_j=\htwo(\mathit{chain\_id},\mathit{burn\_id}_j)$, and that $\mathit{batch\_digest}$ equals the Word fold above over all $b_{\mathrm{cnt}}$ tuples."

- [ ] #def-release-coin {Definition: released coin and derived salt, Def. def:release}

  > "Each release materializes one ordinary coin: $s=\htwo(\mathit{nf},[\mathrm{DOM\_BRIDGE\_SALT},0^{11}])$, $C_{\mathrm{rel}}=C(\mathit{net},\mathit{dest\_owner},s)$. Word and field-element encodings MUST be canonical (Def.~\ref{def:word}). The inserted coin MUST have commitment $C_{\mathrm{rel}}$, including the derived salt. An ordinary output MAY use the same salt. Validity is Rule~\ref{rule:bridgein}; the insertion slot and execution leaf are specified in \S\ref{sec:bridgeinexec}. The verifier profile fixes the proof-body boundary and parser behavior."

- [ ] #release-batch-atomicity {Normative rule: batch atomicity within a block, §sec:bridgeinwire}

  > "A block's releases are partitioned in order across $0\le m\le\texttt{MAX\_RELEASE\_BATCHES}$ batch release proofs, each exposing the $57$ public inputs of Def.~\ref{def:release}. Each batch proof $\Pi_{\mathrm{meta}}$ is \emph{atomic within a single block}: all $b_{\mathrm{cnt}}$ burns committed in $\mathit{batch\_digest}$ MUST appear together, contiguously and in their committed order in that block's release section. Partial consumption of a batch, dropping or reordering items, or splitting one batch across multiple blocks is invalid because it violates the $b_{\mathrm{cnt}}$ and $\mathit{batch\_digest}$ bindings of Rule~\ref{rule:bridgein}(1). Consequently, if any single release in a batch is ineligible at a given tip [...], the entire batch is ineligible and MUST be excluded or re-proved without the conflicting item. [...] One set of release effects can have different valid batch partitions, proof witnesses and payload roots."

- [ ] #release-unplaced-relay-recheck {Normative paragraph: unplaced release relay form and re-check at inclusion, §sec:unplacedrelease}

  > "Because $\Pi_{\mathrm{meta}}$ binds no Specie roots, transaction indices or state-tree slots, the proof itself remains cryptographically valid across competing blocks and reorganizations; however, inclusion eligibility MUST be re-checked against the new parent state because a reorganization can remove the spend layer's registration, undo locks that funded its reserve or spend one of its nullifiers."

- [ ] #release-producer-obligations {Normative rule: producer obligations at release inclusion, §sec:unplacedrelease}

  > "At inclusion in a block at height $h$, the block producer MUST verify the batch witness natively under Rule~\ref{rule:bridgein}, preserve the wire gross amounts $a_j$, all other proof-bound fields and the batch's internal release order, derive each release's $\mathit{release\_fee}(a_j,h)$ and $\mathit{net}_j=a_j-\mathit{release\_fee}(a_j,h)$ (Def.~\ref{def:release}), assign each destination slot $\mathit{idx}_j$ under Def.~\ref{def:placement} and enforce the block limits of Rule~\ref{rule:bridgeposition}. Block production performs no zero-knowledge proving to include a batch release proof; the chain aggregate verifies up to $\texttt{MAX\_RELEASE\_BATCHES}$ included batch proofs in-circuit (Def.~\ref{def:chainagg})."

- [ ] #release-exec-leaf {Definition: release execution leaf binding gross amount and slot, §sec:bridgeinexec}

  > "This effect's contribution to \texttt{executionRoot} (Def.~\ref{def:execroot}) is $\mathrm{leaf}_i=\htwo([4,\mathit{tx\_index},\mathit{idx}_{\mathrm{lo}},\mathit{idx}_{\mathrm{hi}},a_{\mathrm{lo}},a_{\mathrm{hi}},0^{6}],\ \htwo(C_{\mathrm{rel}},\mathit{nf}))$. $\mathit{tx\_index}=n_{\mathrm{tx}}$ (Def.~\ref{def:placement}~P5). $\mathit{idx}=\mathit{idx}_{\mathrm{lo}}+2^{16}\mathit{idx}_{\mathrm{hi}}$ is the recorded $S$ slot (Def.~\ref{def:placement}; each limb MUST lie in $[0,2^{16})$, Def.~\ref{def:amounts}), and $(a_{\mathrm{lo}},a_{\mathrm{hi}})=(a\bmod 2^{16},\lfloor a/2^{16}\rfloor)$ binds the wire gross amount $a$ so the block AIR's coinbase release-fee calculation and the batched bridge-block proof's reserve debit and $\mathit{batch\_digest}$ agree on the exact gross value even where floor rounding maps two gross values to the same $\mathit{net}$. The release inserts $C_{\mathrm{rel}}$ at that slot under Def.~\ref{def:placement}~P3."

## Consensus spec — Bridge: Release validity rules (rule:releaseheight, rule:bridgein)

- [ ] #rule-releaseheight {Consensus Rule: Release height eligibility (ramp), rule:releaseheight}

  > "A block at height $h\le\mathrm{AGG\_LAG}=\valAGGLAG$ containing any release is invalid (\texttt{ReleaseAtRampHeight}). At $h>\valAGGLAG$, every included release is subject to Rule~\ref{rule:bridgein}."

- [ ] #rule-bridgein-0-registration {Consensus Rule: Release validity (0) registration, rule:bridgein}

  > "A release batch (Def.~\ref{def:release}, Def.~\ref{def:relayedextra}) and each release within it are valid only if all hold: (0) Registration. $\mathit{chain\_id}$ is registered (Def.~\ref{def:registry}; \texttt{NotRegistered})."

- [ ] #rule-bridgein-1-param-binding {Consensus Rule: Release validity (1) parameter opening binding, rule:bridgein}

  > "(1) Parameter and public-input binding. Let $P_0,\ldots,P_4$ be the batch witness's five canonical parameter Words, in Def.~\ref{def:register}'s order. The identity fold of Def.~\ref{def:registry} satisfies $\mathrm{fold}([\mathrm{DOM\_CHAIN\_ID},0^{11}];P_0,\ldots,P_4)=\mathit{chain\_id}=\mathit{registered\_leaf.chain\_id}$, and every release in the batch has $\mathit{release.chain\_id}=\mathit{chain\_id}$. The values $\mathit{burn\_contract}=P_0$, $\mathit{anchor\_genesis}=P_1$ and $\mathit{release\_vk\_commit}=P_3$ are read from this bound opening and from nowhere else, with $P_1=\mathit{registered\_leaf.anchor\_state}$ under Rules~\ref{rule:bridgeregister} and~\ref{rule:staticanchor}. A batch with a failed parameter or anchor binding is invalid (\texttt{ParamMismatch})."

- [ ] #rule-bridgein-1-proof-verifies {Consensus Rule: Release validity (1) proof and VK commitment, rule:bridgein}

  > "The supplied batch proof verifies under the supplied release wrapper VK and frozen envelope (Def.~\ref{def:envelope}), and the parsed VK's commitment equals $P_3$. Proof/VK decoding or verification failure, or a commitment mismatch, makes the batch invalid (\texttt{BridgeReleaseBadProof})."

- [ ] #rule-bridgein-1-pi-equalities {Consensus Rule: Release validity (1) PI equalities, both sides must enforce, rule:bridgein}

  > "The proof's $\mathit{chain\_id}$ equals the batch's $\mathit{chain\_id}$; its $\mathit{burn\_contract}$ equals $P_0$; its $\mathit{anchored\_head}$ equals the entry's fixed $\mathit{anchor\_state}$; its $b_{\mathrm{cnt}}$ equals the batch's release count in this single block (batch atomicity: all $b_{\mathrm{cnt}}$ committed releases MUST be included together in order, with no partial consumption); and its $\mathit{batch\_digest}$ equals the Word fold of Def.~\ref{def:release} computed directly from the release section's wire gross amounts and fields $(a_j,\mathit{dest\_owner}_j,\mathit{nf}_j)$, from which each release's $\mathit{release\_fee}(a_j,h)$ and minted coin amount $\mathit{net}_j=a_j-\mathit{release\_fee}(a_j,h)$ are deterministically derived at inclusion height $h$. A verified proof failing any of these equalities is invalid (\texttt{BridgeReleaseUnboundPI}). Native validation of the body's release-witness section and the chain aggregate MUST both enforce these checks. The block algebraic intermediate representation (AIR) binds release effects but does not verify the spend-layer batch proof."

- [ ] #rule-bridgein-2-domain {Consensus Rule: Release validity (2) domain, rule:bridgein}

  > "(2) Domain. The batch digest's four domain limbs (Def.~\ref{def:release}) name the signing-domain pair $(\texttt{network\_id},\texttt{fork\_id})$ computed from the network's schedule at the release height. Native validation and the composed block proof MUST enforce the equality; a batch naming any other pair is invalid (\texttt{BridgeReleaseDomainMismatch})."

- [ ] #rule-bridgein-3-no-replay {Consensus Rule: Release validity (3) no replay, rule:bridgein}

  > "(3) No replay. Applied sequentially in block order, each release's key $v$ derived by Def.~\ref{def:nullifierset} from $(\mathit{chain\_id},\mathit{nf})$ is absent from the running nullifier tree and is inserted by that release. A release whose key already exists in the tree or repeats an earlier release in the same block is invalid (\texttt{BridgeReleaseReplayedNullifier})."

- [ ] #rule-bridgein-4-reserve {Consensus Rule: Release validity (4) reserve decrement, rule:bridgein}

  > "(4) Reserve decrement. Applied sequentially in block order against the running registry balance after this block's registrations and locks (Rule~\ref{rule:transition}), each release satisfies $\mathit{balance}[\mathit{chain\_id}]\ge a$ (\texttt{BridgeReleaseReserveUnderflow}) and sets $\mathit{balance}'[\mathit{chain\_id}]=\mathit{balance}[\mathit{chain\_id}]-a$; all other chains' balances and every $\mathit{anchor\_state}$ are unchanged."

## Consensus spec — Block structure: header

- [ ] #def-block-indices {Definition: block composition and body indices}

  > "A block consists of a header and the body of Def.~\ref{def:bodygrammar}, including any release and witness sections. Coinbase has body index~$0$; transactions have indices $1,\ldots,n_{\mathrm{tx}}$. Genesis contents are specified in Chapter~\ref{sec:params}."

- [ ] #def-header-versions {Normative rule: header size, formatVersion and rulesVersion, Def. def:header}

  > "The header is exactly $\valHEADERBYTES$ bytes. From genesis onward, $\texttt{formatVersion}$ MUST equal $\specFormatVersion$ and $\texttt{rulesVersion}$ MUST equal $\valRulesVersion$; other values are invalid. $\texttt{hashPow}$ is derived, not stored (Def.~\ref{def:hdrid})."

- [ ] #def-header-field-table {Definition: header field table with semantics, Def. def:header}

  > "formatVersion 4 uint32 byte-layout version; hashPrevBlock 32 digest identifier of the parent header; payloadRoot 32 digest binds the block payload (Def.~\ref{def:payload}); nTime 4 uint32 block timestamp, Unix seconds; median-time-past (MTP-11), Rule~\ref{rule:headervalid}; future-time activation, Rule~\ref{rule:futuretime}; nBits 4 uint32 difficulty target, compact encoding; nNonce 4 uint32 proof-of-work search space; stateRoot 48 word the new state root $R'$; the prior root is the parent's stateRoot; rulesVersion 4 uint32 consensus rule set and body grammar (Def.~\ref{def:bodygrammar}); extraNonce 8 uint64 auxiliary proof-of-work search space; ringRoot 48 word the new coinbase-ring root $Q'$ (Def.~\ref{def:ring}); executionRoot 48 word bound by the composed block proof (Def.~\ref{def:execroot}); bridgeRoot 48 word bridge trees and this block's bridge-op digest (Def.~\ref{def:bridgeroot}); baseFee 8 uint64 $b(h)$, from the parent (Rule~\ref{rule:basefee})."

- [ ] #def-header-roots-canonical {Normative rule: header Word roots canonical; parent supplies prior roots, Def. def:header}

  > "The four Word roots MUST satisfy Def.~\ref{def:word}'s canonical encoding. The two digest fields are opaque $32$-byte strings. The parent header supplies $R_{\mathrm{prev}}$ and $Q_{\mathrm{prev}}$; genesis roots are specified in Chapter~\ref{sec:params}. Registry and nullifier roots are committed together with the bridge-op digest by $\texttt{bridgeRoot}$ (Def.~\ref{def:bridgeroot})."

- [ ] #def-bridgeroot {Definition: bridge header commitment and bridgeOpDigest, Def. def:bridgeroot}

  > "$\mathit{bridgeStateRoot} = \htwo(\htwo(\mathit{registryRoot},\mathit{nullifierRoot}),[\mathrm{DOM\_BRIDGE\_ROOT},0^{11}])$, $\mathit{bridgeRoot} = \htwo(\mathit{bridgeStateRoot},\mathit{bridgeOpDigest})$, $\mathit{bridgeOpDigest}$ is $\mathrm{fold}(0^{12};\cdot)$ over this block's lock, release and registration execution leaves in Def.~\ref{def:placement}~P5 order; it is $0^{12}$ if none."

- [ ] #def-hdrid {Definition: header identifier}

  > "The header identifier is \texttt{hashPow} (Def.~\ref{def:pow}). \texttt{hashPrevBlock} of a child is the parent's \texttt{hashPow}."

## Consensus spec — Block structure: payloads and body

- [ ] #def-payload-mth {Definition: payloadRoot RFC 6962 MTH, Def. def:payload}

  > "\texttt{payloadRoot} is the RFC~6962 Merkle Tree Hash (MTH) over the items' canonical serializations $d_0,\ldots,d_{m-1}$, using SHA-256 with the RFC~6962 leaf and internal-node tags: $\mathrm{MTH}(\{\}) = \mathrm{SHA256}(\varepsilon)$, $\mathrm{MTH}(\{d\}) = \mathrm{SHA256}(\mathtt{0x00}\Vert d)$, $\mathrm{MTH}(D) = \mathrm{SHA256}(\mathtt{0x01}\Vert \mathrm{MTH}(D[0{:}k_{\rm split}])\Vert \mathrm{MTH}(D[k_{\rm split}{:}m]))\ (m>1)$. Here $\varepsilon$ is empty, $D$ is the ordered list of $m$ items, and $k_{\rm split}$ is the largest power of two strictly less than $m$."

- [ ] #def-payload-items {Definition: payloadRoot item list, Def. def:payload}

  > "For a non-genesis block, the items are, in order: 1. Coinbase, when present: \texttt{u8} output count, then each amount (\texttt{u64}) and owner (Word), in output order. No salt or placement slot is included. 2. Matured slots: the \texttt{u32} count $n_{\mathrm{mat}}$, followed by the $n_{\mathrm{mat}}$ \texttt{u32} slots in ring-pop order (Def.~\ref{def:bodygrammar}). This leaf is present even when $n_{\mathrm{mat}}=0$. 3. Transactions in body order, each encoded by \S\ref{sec:txwire}. 4. Releases in body order, each encoded by Def.~\ref{def:releaseleaf}. [...] The listed encodings define the leaf bytes; no separate framing leaf is added. $\texttt{payloadRoot}$ hashes this item projection, not the whole serialized body. Payload vectors are \path{conformance/payload_kats.json}."

- [ ] #def-releaseleaf {Definition: release payload leaf, Def. def:releaseleaf}

  > "For each release and its covering batch witness from Def.~\ref{def:relayedextra}, excluding section counts: $\mathit{release\_leaf}=\mathrm{encode}(\mathit{release})\Vert\mathrm{SHA256}(\mathrm{encode}(\mathit{batch\_witness}))$. The release record is $156$ bytes and the hash is $32$ bytes. The batch-witness encoding includes its release count, both length prefixes, batch proof bytes, VK bytes and five parameter Words. Because the payload commitment hashes the witness bytes, nodes MAY prune raw batch-witness bytes after aggregate coverage without invalidating \texttt{payloadRoot}."

- [ ] #relayedextra-presence {Normative rule: release/witness sections both absent or both present, Def. def:relayedextra}

  > "The Release and Release-witness sections share the producer-body encoding (Def.~\ref{def:bodygrammar}). They MUST be both absent ($n_{\mathrm{rel}}=0,m=0$) or both present with $1\le n_{\mathrm{rel}}\le\texttt{MAX\_BRIDGE\_PROOFS}$ and $1\le m\le\texttt{MAX\_RELEASE\_BATCHES}$; anything else is invalid. Each present section is \texttt{u32}-count-prefixed and the parse is exact."

- [ ] #relayedextra-release-section {Definition: release section record and fee derivation from wire gross, Def. def:relayedextra}

  > "Release section. \texttt{u32} $\mathit{n\_releases}$, then per release in block order: $\mathit{chain\_id}$ (Word) $\Vert$ \texttt{u64} $a$ (gross amount, $\le\texttt{MAX\_RELEASE\_AMOUNT}$) $\Vert$ $\mathit{dest\_owner}$ (Word) $\Vert$ $\mathit{nf}$ (Word) $\Vert$ $\mathit{idx}$ (\texttt{u32}, $<\mathrm{CAPACITY}$) --- $156$ bytes each. Every node and proof derives $\mathit{release\_fee}(a,h)$ and $\mathit{net}=a-\mathit{release\_fee}(a,h)$ from the wire gross amount $a$ at authenticated inclusion height $h$ (Def.~\ref{def:release}); $\mathit{idx}$ is the released coin's slot in $S$ (Def.~\ref{def:placement}~P3). Release amounts MUST satisfy Def.~\ref{def:release}."

- [ ] #relayedextra-witness-section {Definition: release-witness section and exact partition, Def. def:relayedextra}

  > "Release-witness section (prunable). \texttt{u32} batch count $m$ ($1\le m\le\texttt{MAX\_RELEASE\_BATCHES}$), then per batch witness in order: \texttt{u32} $b_{\mathrm{cnt}}\ge 1$ $\Vert$ \texttt{u32} $\mathit{proof\_len}$ ($\le \texttt{MAX\_RELEASE\_PROOF\_BYTES}$) $\Vert$ $\pi$ $\Vert$ \texttt{u32} $\mathit{vk\_len}$ ($\le \texttt{MAX\_RELEASE\_VK\_BYTES}$) $\Vert$ $\mathit{vk}$ $\Vert$ the $5$ parameter Words in Def.~\ref{def:register}'s order. The batch counts MUST partition the release section exactly: $\sum_{r=0}^{m-1} b_{\mathrm{cnt},r}=n_{\mathrm{rel}}$, with batch $r$ covering the contiguous slice of $b_{\mathrm{cnt},r}$ releases starting at index $\sum_{q<r} b_{\mathrm{cnt},q}$. These are an untrusted opening of the registered identity until Rule~\ref{rule:bridgein}(1) checks their fold against the batch's releases and registry key. [...] A conformant codec MUST reproduce the accept/reject results of \path{conformance/parse_boundary_kats.json}."

- [ ] #bodygrammar-coinbase-total {Normative rule: body emission field and coinbase section, Def. def:bodygrammar}

  > "This grammar applies to non-genesis blocks under the header's $\texttt{rulesVersion}$. A slot is a \texttt{u32} $<\mathrm{CAPACITY}$ (P1). Serialize these sections in order: Coinbase total. Wire field \texttt{emission}: a \texttt{u64} that MUST equal the coinbase total prescribed by Rule~\ref{rule:coinbase}. A mismatch makes the body invalid (\texttt{BodyMalformed}). Coinbase. \texttt{u8} $n_{\mathrm{cb}}$ ($1 \le n_{\mathrm{cb}} \le \mathrm{MAXCB}$), then per output \texttt{u64} $\mathit{amount}$ $\Vert$ $\mathit{owner}$ (Word); the salt is derived (Rule~\ref{rule:cbsalt}). Count and amounts MUST satisfy Rule~\ref{rule:coinbase}. Coinbase outputs enter the ring (Def.~\ref{def:ring}); they receive an $S$ slot at maturity (Matured slots, below)."

- [ ] #bodygrammar-matured-slots {Normative rule: matured slots section, Def. def:bodygrammar}

  > "Matured slots. \texttt{u32} $n_{\mathrm{mat}}$, then $n_{\mathrm{mat}}$ slots --- the destination slot of each coinbase output the ring pops at this height (Def.~\ref{def:ring}), in ring-pop order. The section is mandatory even when empty ($n_{\mathrm{mat}}=0$ for $h \le$ the ring size). $n_{\mathrm{mat}}$ MUST equal the popped count and be $\le \mathrm{MAXCB}$ (\texttt{MaturedCountMismatch}). Transactions. \texttt{u32} $n_{\mathrm{tx}}$, then each transaction in its canonical wire encoding (\S\ref{sec:txwire}), which carries one slot per input and one per output. Releases, witnesses. The trailing sections of Def.~\ref{def:relayedextra}, with their absence and count rules; each release record already includes its destination slot."

- [ ] #bodygrammar-exact-parse {Normative rule: exact body parse and byte-exact re-serialization, Def. def:bodygrammar}

  > "The parse is exact: a short or long body, a missing or out-of-range section, a count over its bound, trailing bytes or a non-canonical Word is invalid (\texttt{BodyMalformed}). Re-serialization of an accepted body MUST reproduce its bytes exactly. Pinned by \path{conformance/producer_body_kats.json}, \path{parse_boundary_kats.json} and \path{placement_kats.json}."

- [ ] #rule-bodysize {Consensus Rule: Serialized body size, rule:bodysize}

  > "A block whose serialized producer body (Def.~\ref{def:bodygrammar}) exceeds $\texttt{MAX\_PAYLOAD}=\valMAXPAYLOAD$ bytes MUST be rejected. Equality is permitted by this size rule. The length includes every byte of every body section, including counts, placement fields, releases and witnesses. It excludes the header, outer length prefixes, transport framing and separately supplied chain aggregates. It is the serialized byte length, not fee occupancy or transaction virtual size. No dedicated \texttt{BlockReject} ordinal is assigned to this failure; rejection is mandatory regardless of the diagnostic representation (\S\ref{sec:reasons}). Aggregate objects have their own \texttt{MAX\_AGG\_SIZE} limit (Def.~\ref{def:aggwire})."

- [ ] #def-capclass-load {Definition: capacity-class load L and L_cap, Def. def:capclass}

  > "Let $N_{\mathrm{sig}}$ be the total number of transaction inputs and define $S_{\mathrm{fee}}=n_{\mathrm{cb}}+n_{\mathrm{in}}+n_{\mathrm{out}}+n_{\mathrm{v2}}+n_{\mathrm{v3}}+n_{\mathrm{rel}}$, $S_{\mathrm{real}}=S_{\mathrm{fee}}+n_{\mathrm{matured}}$, where $n_{\mathrm{cb}}$ is the coinbase output count, $n_{\mathrm{in}}$ and $n_{\mathrm{out}}$ the block's real input and output counts, $n_{\mathrm{v2}}$ and $n_{\mathrm{v3}}$ the counts of txVersion=2 lock and txVersion=3 registration transactions, $n_{\mathrm{rel}}$ the release count, and $n_{\mathrm{matured}}$ the number of popped coins. $L=\max(N_{\mathrm{sig}},\lceil S_{\mathrm{fee}}/\valSEGPERSIG\rceil)$, $L_{\mathrm{cap}}=\max(N_{\mathrm{sig}},\lfloor S_{\mathrm{real}}/\valSEGPERSIG\rfloor+1)$."

- [ ] #def-capclass-selection {Normative rule: class selection and BlockClassInvalid, Def. def:capclass}

  > "The base-fee update uses $L$. Class selection MUST use $L_{\mathrm{cap}}$. The selected class MUST be the smallest $c\in\{\valSIGCLASSES\}$ satisfying $c\ge L_{\mathrm{cap}}$. If no class fits, the block is invalid (\texttt{BlockClassInvalid}). A class-$c$ block wrapper verifies the block AIR proof for capacity class $c$, admitting at most $\valSEGPERSIG c-1$ real segments and $c$ signatures. A real segment is one non-padding operation counted by $S_{\mathrm{real}}$. The class set is pinned by the aggregate verifier artifacts (Def.~\ref{def:aggwire})."

## Consensus spec — Proof of work and difficulty

- [ ] #def-nbits-compact {Definition and normative rule: nBits compact decode/encode, Def. def:nbits}

  > "For the unsigned $32$-bit compact encoding $n=\texttt{nBits}$, set $e=n\gg24$ and $m=n\mathbin{\&}\mathtt{0x007fffff}$. Reject if the sign bit $\mathtt{0x00800000}$ is set or $e>32$. [...] A header MUST have $\texttt{nBits}=\mathrm{CompactEncode}(T(h))$ (Def.~\ref{def:asert}) and a decoded target $T_{\rm dec}$ satisfying $0<T_{\rm dec}\le\texttt{MAX\_TARGET}$. PoW uses $T_{\rm dec}$, not the pre-encoding target $T(h)$."

- [ ] #def-powdigest {Definition: PoW digest limb sequence over the full header, Def. def:powdigest}

  > "Construct a limb sequence from the complete header of Def.~\ref{def:header}: 1. Start with $\mathrm{DOM\_POW}$. 2. Append every header field in wire order. Scalars contribute their $16$-bit limbs, least-significant first: two per $32$-bit field and four per $64$-bit field. A $32$-byte digest $u$ contributes $u[2i]+2^8u[2i+1]$ for $i=0,\ldots,15$. Each Word root contributes its twelve native field limbs; reject non-canonical root limbs before evaluating PoW (Def.~\ref{def:word}). 3. The sequence has $\valPOWLIMBS$ meaningful limbs. Append zeros to $\valPOWWORDS\times12$ limbs and split into $\valPOWWORDS$ consecutive Words $W_k$. Set $\mathit{pow\_digest}=\mathrm{fold}(W_0;W_1,\ldots,W_{\valPOWWORDS-1})$. Serialize it as a $\valPOWDIGESTBYTES$-byte Word. No extra seed or length Word is folded."

- [ ] #def-pow-hashpow {Definition: hashPow and PoW predicate, Def. def:pow}

  > "Let $B$ be the complete $\valHEADERBYTES$-byte header, and $P$ its serialized PoW digest. Compute the ordinary, unkeyed $32$-byte BLAKE3 hash: $\texttt{hashPow}=\mathrm{BLAKE3}(\mathrm{BE32}(\mathrm{DOM\_POW\_OUTER})\Vert\mathrm{LE32}(\valHEADERBYTES)\Vert B\Vert P)$. [...] A header satisfies PoW if and only if its Word roots have canonical encodings and $\sum_{i=0}^{31}\texttt{hashPow}[i]\,2^{8i}\le\mathrm{CompactDecode}(\texttt{nBits})$, with a valid target under Def.~\ref{def:nbits}. Genesis uses the same hash and PoW predicate."

- [ ] #def-asert {Definition: ASERT difficulty adjustment, Def. def:asert}

  > "The absolutely scheduled exponentially rising targets (ASERT) rule uses $T(h)=\texttt{MAX\_TARGET}$ at heights $0$ and $1$. For $h\ge2$, use the parent timestamp $t_{\rm parent}$ and anchor $(h_a,t_a,T_a)=(1,t_1,\texttt{MAX\_TARGET})$, where $t_1$ is block~1's own timestamp. [...] (1) $e:=((t_{\rm parent}-t_a)-I(h-1-h_a))\,2^{16}\ \mathbf{div}\ \lambda$, where signed division truncates toward zero. [...] (4) $X:=T_aF$ using at least $512$-bit arithmetic; [...] Compare before shifting; implementation-width overflow MUST NOT affect the result. (5) Return $T(h):=\max(1,\min(X,\texttt{MAX\_TARGET}))$. Set the header's $\texttt{nBits}=\mathrm{CompactEncode}(T(h))$. Implementations MUST reproduce \path{conformance/difficulty_kats.json}."

## Consensus spec — Coinbase ring

- [ ] #def-ring-structure {Definition: coinbase ring tree and ring leaf, Def. def:ring}

  > "The ring $G$ is a depth-$d_{\rm ring}$ binary Merkle tree with $2^{d_{\rm ring}}$ slots and root $Q$. Depth is a per-network consensus parameter satisfying $1\le d_{\rm ring}\le32$; mainnet uses $d_{\rm ring}=\valRINGDEPTH$ ($\valRINGSLOTS$ slots, maturity $\valCOINBASEMATURITY$ blocks). Internal nodes use $\htwo$ with the child order of Def.~\ref{def:depth}. The ring-leaf and composed block proof PI layouts fix $\mathrm{MAXCB}=2$. A slot holds an ordered list $c_0,\ldots,c_{m-1}$ with $0\le m\le\mathrm{MAXCB}$. Its leaf is $\mathrm{ring\_leaf}(c_0,\ldots,c_{m-1})=\htwo(x_0,x_1)$, where $x_j=c_j$ for $j<m$ and $x_j=\EMPTY$ otherwise ($j=0,1$). Every present commitment MUST differ from $\EMPTY$. Genesis has all slots empty, so $Q_{\mathrm{genesis}}=z_{d_{\rm ring}+1}$ under Def.~\ref{def:stateroot}'s zero ladder (\S\ref{app:kat})."

- [ ] #def-ring-pop-insert {Normative rule: ring pop, replace and matured insertion, Def. def:ring}

  > "At height $h\ge1$, pop slot $h\bmod2^{d_{\rm ring}}$, then replace its contents with block $h$'s coinbase commitments in output order. For $h\le2^{d_{\rm ring}}$ the popped list is empty; otherwise it is block $h-2^{d_{\rm ring}}$'s coinbase. Insert the popped coins into $S$ in that order, using the body's matured slots (Def.~\ref{def:bodygrammar}). The updated ring root $Q'$ MUST equal the header's $\texttt{ringRoot}$. A coinbase created at height $h$ is first spendable at height $h+2^{d_{\rm ring}}+1$, since a coin inserted at maturity cannot be spent in the same block (P2)."

## Consensus spec — Ledger rules: transaction validity

- [ ] #rule-validtx-preamble {Consensus Rule: Per-transaction validity preamble, rule:validtx}

  > "$\Valid_{\mathit{tx}}(\mathit{tx};R,b,h)$ requires the transaction format and expiry rules of \S\ref{sec:tx}, and the following checks against the parent state root $R$ and the including header's base fee $b$ at inclusion height $h$:"

- [ ] #rule-validtx-1-2-membership-sig {Consensus Rule: validtx (1) membership, (2) signatures}

  > "1. The transaction's real inputs have distinct slots $i$ satisfying $\Mem(C_{\mathrm{in}},i,R)$. 2. Every real input's signature verifies against its owner and $\dig(\mathit{tx})$ (Defs.~\ref{def:wots}, \ref{def:digest}, \ref{def:sig})."

- [ ] #rule-validtx-3-outputs-floor {Consensus Rule: validtx (3) nonempty outputs and FLOOR}

  > "3. Every real output commitment differs from $\EMPTY$ (\texttt{CommitmentIsEmpty}). If there are at least two outputs, or if $\texttt{txVersion}=2$ (Def.~\ref{def:bridgelock}), each amount is at least $\FLOOR$ (\texttt{BelowFloor}). All amounts satisfy Def.~\ref{def:amounts}."

- [ ] #rule-validtx-4-realized-fee {Consensus Rule: validtx (4) realized fee, vsize and fee ceiling}

  > "4. The realized fee is $\mathit{realized\_fee}=\lfloor b\,\mathrm{vsize}(\mathit{tx})/\mathrm{VSIZE\_REF}\rfloor$. Here $\mathrm{vsize}$ is the canonical serialized transaction length excluding placement fields, and $\mathrm{VSIZE\_REF}$ is the $1$-in/$2$-out reference size. $\mathit{realized\_fee}+\mathit{sec\_fee}$ MUST NOT exceed $\mathit{fee\_max}$ (\texttt{FeeCeilingExceeded}). Lock amounts and registration burns are outside this ceiling."

- [ ] #rule-validtx-5-conservation {Consensus Rule: validtx (5) conservation, exact integer arithmetic}

  > "5. Conservation holds over real inputs and outputs: $\sum a_{\mathrm{in}}-\sum a_{\mathrm{out}}-a_{\mathrm{lock}}-f_{\mathrm{reg}}=\mathit{realized\_fee}+\mathit{sec\_fee}$. A transaction violating this equality is invalid (\texttt{BadConservation}). Here $a_{\mathrm{lock}}=0$ outside version~2, $f_{\mathrm{reg}}=\mathrm{REGISTRATION\_FEE}$ for version~3 and zero otherwise, and $\mathit{sec\_fee}$ follows Rule~\ref{rule:secfee}. All sums, differences and fee calculations in this rule are exact integer arithmetic, not field arithmetic or unsigned wrapping subtraction. Intermediate values are signed and wide enough for the operands and products. [...] Version-specific lock and registration checks also apply. Membership reads only $R$; block-wide input uniqueness is Rule~\ref{rule:indep}."

- [ ] #rule-cbsalt {Consensus Rule: Coinbase salt derivation, rule:cbsalt}

  > "For coinbase output index $0\le i<n_{\rm cb}\le\mathrm{MAXCB}$ at height $h$, the salt MUST be $\htwo([(h\bmod 2^{32})\bmod p,0^{11}],\ [i,0^{11}])$. A different salt is invalid (\texttt{CoinbaseBadSalt})."

## Consensus spec — Ledger rules: block validity — header, bridge position and base fee

- [ ] #rule-headervalid {Consensus Rule: Header validity (PoW, parent, MTP-11), rule:headervalid}

  > "A header MUST satisfy PoW (Def.~\ref{def:pow}) and the difficulty-target requirements of Def.~\ref{def:nbits}. At $h>0$, \texttt{hashPrevBlock} MUST identify a valid parent header, and the timestamp MUST exceed the median of the nearest $\min(h,11)$ ancestor timestamps. Sort ascending and select zero-based index $\lfloor n/2\rfloor$ for $n$ timestamps. Genesis has no MTP lower bound. Activation additionally requires time eligibility under Rule~\ref{rule:futuretime}."

- [ ] #rule-futuretime {Consensus Rule: Future-time activation (local-time, node-only), rule:futuretime}

  > "Let $\texttt{MAX\_FUTURE\_BLOCK\_TIME}=7200$ seconds. At local system time $t_{\mathrm{now}}$, a block is eligible for activation only if $\texttt{nTime}\le t_{\mathrm{now}}+\texttt{MAX\_FUTURE\_BLOCK\_TIME}$. A block exceeding this bound may be stored but MUST NOT activate or contribute work to fork choice until it becomes eligible. It is not permanently invalid; eligibility changes as local time advances."

- [ ] #rule-bridgeposition-count {Consensus Rule: Bridge count limits, rule:bridgeposition}

  > "A block MUST contain at most $\texttt{MAX\_BRIDGE\_PROOFS}=\valMAXBRIDGEPROOFS$ bridge operations in total: $n_{\mathrm{v2}}+n_{\mathrm{v3}}+n_{\mathrm{rel}}\le\texttt{MAX\_BRIDGE\_PROOFS}$ (Table~\ref{tab:consts}), and at most $\texttt{MAX\_RELEASE\_BATCHES}=\valMAXRELEASEBATCHES$ batch release proofs (Def.~\ref{def:relayedextra}); exceeding either bound is invalid (\texttt{BridgeProofsOverLimit})."

- [ ] #rule-bridgeposition-suffix {Consensus Rule: Bridge transactions form a contiguous suffix, rule:bridgeposition}

  > "All $\texttt{txVersion}{=}2$ lock and $\texttt{txVersion}{=}3$ registration transactions in a block MUST form a contiguous suffix of the transaction list: no $\texttt{txVersion}{=}1$ transaction may appear after any $\texttt{txVersion}{=}2$ or $\texttt{txVersion}{=}3$ transaction. A block violating this suffix order is invalid (\texttt{BridgeTxNotLast}, \S\ref{sec:reasons}). Proof enforcement is specified in Def.~\ref{def:blockproof}."

- [ ] #rule-basefee-bytes {Consensus Rule: Base-fee update, byte metric B(h), rule:basefee}

  > "The header field \texttt{baseFee} is $b(h)$. A header whose \texttt{baseFee} $\ne$ the prescribed value is invalid (\texttt{BaseFeeWrong}). Genesis: $b(0)=\FFEE$. $B(h)=\valBODYFRAMINGBYTES+\valCOINBASEOUTVBYTES\cdot n_{\mathrm{cb}}(h)+\sum_{\mathit{tx}\in h}\mathrm{vsize}(\mathit{tx})+\valRELEASEVBYTES\cdot n_{\mathrm{rel}}(h)$, where $n_{\mathrm{cb}}(h)$ is this block's coinbase output count, $\mathrm{vsize}(\mathit{tx})$ the fee metric of Rule~\ref{rule:validtx}(4), $n_{\mathrm{rel}}(h)$ the release count. Release witness bytes are not in $B(h)$."

- [ ] #rule-basefee-update {Consensus Rule: Base-fee update formula and clamping, rule:basefee}

  > "$\tau_B = \texttt{TARGET\_PAYLOAD} = \texttt{MAX\_PAYLOAD}/2$. $L(h)$ is the congestion load of Def.~\ref{def:capclass}; $\tau_L = \texttt{TARGET\_LOAD} = \texttt{TOP\_SIG\_CLASS}/2$. $(U,\tau)$ is whichever of $(B(h),\tau_B)$ and $(L(h),\tau_L)$ has the larger occupancy ratio $U/\tau$ (cross-multiplication over integers; ties resolve to bytes). $D = \texttt{BASE\_FEE\_MAX\_CHANGE\_DENOM} = 8$. Compute, using integer arithmetic with $128$-bit intermediates, $c=b(h)+\max(1,\lfloor b(h)(U-\tau)/(\tau D)\rfloor)$ if $U>\tau$; $b(h)-\max(1,\lfloor b(h)(\tau-U)/(\tau D)\rfloor)$ if $U<\tau$; $b(h)$ if $U=\tau$; $b(h+1)=\min(\mathrm{BASE\_FEE\_MAX},\max(\FFEE,c))$. The ceiling is $\mathrm{BASE\_FEE\_MAX}=\valBASEFEEMAX$; clamp the full sum before narrowing it. Full nodes MUST independently recompute the prescribed update and reject a mismatch. The base step uses $(b(0),B(0),L(0))=(\FFEE,0,0)$; $B(0)=L(0)=0$ are sentinels, not metrics of the genesis body. Proof bindings are specified in Def.~\ref{def:blockproof}. Pinned by \path{conformance/fee_model_kats.json}."

## Consensus spec — Ledger rules: block validity — independence, state transition, coinbase and security fee

- [ ] #rule-indep {Consensus Rule: Independence (all txs against parent root), rule:indep}

  > "All transactions validate against the same $R_{\mathrm{prev}}$ (the parent header's \texttt{stateRoot}) and the including block's base fee $b$: (i) $\forall\,\mathit{tx}\in\mathit{txs}:\ \Valid_{\mathit{tx}}(\mathit{tx}; R_{\mathrm{prev}}, b,h)$; (ii) the block's recorded input slots satisfy Def.~\ref{def:placement}~P2."

- [ ] #rule-transition-steps {Consensus Rule: Block transition steps 1-3, rule:transition}

  > "Starting from the parent's state, ring, registry and nullifier roots: 1. Apply the state updates in P5's order: matured coinbase insertion, transactions in body order, then released-coin insertion. Enforce P1--P9 (Def.~\ref{def:placement}). 2. Pop the maturity slot and replace it with this block's coinbase commitments (Def.~\ref{def:ring}); the popped list is empty for $h\le 2^{d_{\rm ring}}$. 3. Apply all bridge operations sequentially in canonical block order (Rule~\ref{rule:bridgeposition}): first every $\texttt{txVersion}{=}2$ lock credit and $\texttt{txVersion}{=}3$ registration insert in transaction order, then every op-$4$ release debit and chain-separated nullifier-IMT insertion (Def.~\ref{def:nullifierset}, Rule~\ref{rule:bridgein}) in release-section order. Each operation reads the registry and nullifier roots exiting the preceding operation."

- [ ] #rule-transition-balance-roots {Consensus Rule: Block transition balance update and root equalities, rule:transition}

  > "For each registered spend layer $c$, applying the block's operations in sequence yields net balance update $\mathit{balance}'[c]=\mathit{balance}[c]+\sum_{\text{lock at }c} a_{\mathrm{lock}}-\sum_{\text{release at }c} a$, subject to every intermediate release satisfying $\mathit{balance}_{\mathrm{cur}}[c]\ge a$ at its step in the sequence (Rule~\ref{rule:bridgein}(4)). The resulting state and ring roots MUST equal \texttt{stateRoot} and \texttt{ringRoot}, respectively. The resulting registry and nullifier roots, together with this block's $\mathit{bridgeOpDigest}$, MUST give \texttt{bridgeRoot} under its header-commitment formula (Def.~\ref{def:bridgeroot})."

- [ ] #rule-coinbase-value {Consensus Rule: Coinbase reward value equation, rule:coinbase}

  > "$\mathrm{value}(\cb)=\emis(h)+\sum_{\mathit{tx}}\mathit{sec\_fee}(\mathit{tx})+\sum_{\mathit{rel}}\mathit{release\_fee}(a_{\mathit{rel}},h)$, where $\mathrm{value}(\cb)$ is the sum of this block's coinbase output amounts, $h$ is its height and $\mathit{release\_fee}(a_{\mathit{rel}},h)$ is the per-release fee of Def.~\ref{def:release}. Under- or over-claiming is invalid (\texttt{CoinbaseWrongEmission}). Realized transaction fees and registration fees are burned. Security fees and release fees are paid to the coinbase."

- [ ] #rule-coinbase-emission-bounds {Consensus Rule: emission schedule and coinbase bounds, rule:coinbase}

  > "$\emis(h) = \texttt{EMISSION\_INITIAL}\gg \lfloor h/\texttt{HALVING\_INTERVAL}\rfloor$ (integer floor halving, reaching $0$). For $h\ge1$, $1\le n_{\mathrm{cb}}\le\mathrm{MAXCB}$ (\texttt{CoinbaseWrongEmission}). Each coinbase output amount lies in $[0,A_{\max}]$ and is \FLOOR-exempt. A block whose required coinbase total exceeds $\mathrm{MAXCB}\cdot A_{\max}$ is invalid (\texttt{CoinbaseWrongEmission})."

- [ ] #rule-secfee {Consensus Rule: Security fee schedule, rule:secfee}

  > "At inclusion height $h$, let $k=\lfloor h/\texttt{HALVING\_INTERVAL}\rfloor$. $\mathit{sec\_fee}(\mathit{tx})=\lfloor r_{\mathrm{bps}}[k]\cdot\sum_{\real} a_{\mathrm{in}}/10^{4}\rfloor$. $k$: 0..6 -> 4; 7 -> 12; 8 -> 16; 9 -> 18; 10 -> 19; $\ge11$ -> 20 (r_bps[k])."

## Consensus spec — Activation and coverage (§sec:join)

- [ ] #join-activation-def {Definition: activation and connectable prefix, §sec:join intro}

  > "To activate a block is to connect it to the node's selected active chain and apply its state transition; merely storing a header, body or proof is not activation. A connectable prefix is a chain prefix without gaps in parent linkage whose blocks are available, natively valid, time-eligible under Rule~\ref{rule:futuretime} and covered as required by Rule~\ref{rule:aggproof}."

- [ ] #rule-join {Consensus Rule: Header--transition consistency (native re-execution), rule:join}

  > "The prior state root is the parent's \texttt{stateRoot} ($R_{\mathrm{genesis}}$ for genesis). The transition MUST produce the roots committed by the header (Rule~\ref{rule:transition}). Full nodes MUST re-execute the transition, compare the committed roots and enforce all native validity rules. Connecting it to the active chain additionally requires the activation precondition in Rule~\ref{rule:aggproof}."

- [ ] #rule-forkchoice-max-height-work {Consensus Rule: HIST_MAX_HEIGHT and work definition, rule:forkchoice}

  > "The greatest valid non-genesis height is $\texttt{HIST\_MAX\_HEIGHT}=\valHISTMAXHEIGHT$; a higher block cannot activate under this rules version. For a non-genesis block $B$ with decoded target $T_B$, define $\mathrm{work}(B)=\lfloor 2^{256}/(T_B+1)\rfloor$, $\mathrm{cumWork}(B)=\mathrm{cumWork}(\mathrm{parent}(B))+\mathrm{work}(B)$, with genesis cumulative work zero. Arithmetic is exact and MUST NOT wrap."

- [ ] #rule-aggproof-coverage {Consensus Rule: Aggregate availability coverage window, rule:aggproof}

  > "A block $B$ at height $N>\valAGGLAG$ MUST NOT activate until the node holds a verified aggregate for a block $A$ on the same branch with $\mathrm{height}(A)\ge N-\valAGGLAG$. Here ``same branch'' means $A=B$, $A$ is an ancestor of $B$, or $B$ is an ancestor of $A$; sharing only a common ancestor is insufficient. Heights $N\le\valAGGLAG$ are exempt from this coverage requirement."

- [ ] #rule-aggproof-external-verifier {Consensus Rule: external aggregate verifier bindings, rule:aggproof}

  > "Aggregate production is permissionless and has no designated producer. [...] The external aggregate verifier MUST: 1. check the framing, size and proof under Def.~\ref{def:aggwire}; 2. bind its public inputs to independently derived chain values: the genesis state root and header identifier; $A$'s \texttt{stateRoot}, \texttt{hashPow} and height; native cumulative work at $A$; the \texttt{network\_id} of the bound genesis identifier; and $\mathrm{root}(F_1)$ recomputed from the bound genesis identifier (\S\ref{sec:hist}). The aggregate circuit's additional internal transition and header bindings are specified by Def.~\ref{def:chainagg}; they are enforced by the profile-designated verifying key rather than supplied again as external verifier arguments."

- [ ] #rule-aggproof-deferral {Consensus Rule: deferral, no native fallback, aggregate diagnostics, rule:aggproof}

  > "Nodes MUST defer activation for missing coverage without marking the block or its descendants permanently invalid. There is no native-validation fallback. Nodes MUST re-evaluate coverage when a suitable aggregate arrives and for the branch considered during fork choice or reorganization. Coverage from an abandoned branch counts only where the same-branch condition still holds. Nodes MUST reject malformed, oversized, invalid or incorrectly bound aggregate objects using the aggregate diagnostics in \S\ref{sec:reasons}; such an object alone does not invalidate the block it names. A local verifier failure establishes neither proof nor block invalidity."

## Consensus spec — Reject reasons (§sec:reasons)

- [ ] #reasons-preamble {Normative rule: reject every violation; codes are diagnostics, §sec:reasons}

  > "The transaction- and block-validation enums \texttt{RejectReason} and \texttt{BlockReject} match \path{conformance/consensus_constants.json}; ordinals are append-only and never reused. Codec diagnostics are separate. \texttt{TxInvalid} carries a \texttt{RejectReason}; other diagnostics have no enum ordinal. Reject every validity-rule violation, including failures with no assigned code. Codes are not fork-choice inputs; reference-API mappings are informative."

- [ ] #reasons-vector-scope {Normative rule: vector outcome scope and reason normativity, §sec:reasons}

  > "Every vector's accept/reject outcome is normative for its stated check, not necessarily whole-block validity. Reasons are informative unless the artifact manifest tags the case with a named abstract check and \texttt{reason\_scope: normative}. Tags identify cases by JSON pointer and name. This also governs explanations in combined \texttt{expect} fields. No total diagnostic precedence is required."

- [ ] #reasons-outside-enums {Normative table: failures outside the numbered enums, §sec:reasons}

  > "Bad PoW, prescribed \texttt{nBits} mismatch, MTP violation: Reject under Rule~\ref{rule:headervalid} [...]. Unsupported header version or rules version: Reject under Def.~\ref{def:header} and Rule~\ref{rule:join} [...]. Parent unavailable: Do not accept until the parent and required ancestry are available and validated. [...] State, ring, bridge or payload root mismatch: Reject under Rule~\ref{rule:join} and Def.~\ref{def:payload}. \texttt{ExecRootMismatch} names only the execution-root check. Standalone transaction parse failure: Reject before transaction validation [...]. Signature parsing also enforces the leaf-index bound. Registry or nullifier capacity exhausted: Reject the insertion at capacity (Def.~\ref{def:bridgeimt}). No \texttt{BlockReject} ordinal is assigned. Body exceeds \texttt{MAX\_PAYLOAD}: Reject under Rule~\ref{rule:bodysize} [...]."

- [ ] #reasons-reference-only-chained-spend {Diagnostic definitions: reference-only in-block spend codes, §sec:reasons}

  > "3. \texttt{MalformedDuplicateInput}: reference-only mapping to \texttt{InputSlotConsumed} within one transaction. [...] 5. \texttt{UnknownInput}: reference-only; an input commitment is absent from the supplied state. 6. \texttt{ChainedSpendNotAllowed}: reference-only; spending a slot created in this block. 7. \texttt{DoubleSpendInBatch}: reference-only mapping to \texttt{InputSlotConsumed}."

- [ ] #reasons-fee-below-minimum {Diagnostic definition: FeeBelowMinimum vs exact equation, §sec:reasons}

  > "13. \texttt{FeeBelowMinimum}: fee-stage diagnostic for the surplus after deducting the lock amount or registration fee below the prescribed $\mathit{realized\_fee}+\mathit{sec\_fee}$; whole-block validity is the exact equation in Rule~\ref{rule:validtx}."

- [ ] #reasons-bridge-release-diagnostics {Diagnostic definitions: release amount and derived-coin diagnostics, §sec:reasons}

  > "\texttt{BridgeReleaseMalformed}: a non-canonical Word in $\mathit{chain\_id}$, $\mathit{dest\_owner}$, or $\mathit{nf}$. \texttt{BridgeReleaseAmountOverflow}: reference-only diagnostic for a decoded gross amount $a>A_{\max}$. \texttt{BridgeReleaseAmountLimitExceeded}: $\texttt{MAX\_RELEASE\_AMOUNT}<a\le A_{\max}$. \texttt{BridgeReleaseBelowFee}: $\mathit{net}=a-\mathit{release\_fee}(a,h)<\FLOOR$ (Def.~\ref{def:release}). \texttt{BridgeReleaseBadDerivedCoin}: Def.~\ref{def:release}, derived commitment and salt."

- [ ] #reasons-bridgetxnotlast-precedence {Diagnostic rule: BridgeTxNotLast reported even if tx otherwise invalid, §sec:reasons}

  > "13. \texttt{BridgeTxNotLast}: Rule~\ref{rule:bridgeposition}, contiguous bridge-transaction suffix order. This reason is reported even if that transaction is also otherwise invalid."

- [ ] #reasons-reserved-coinbase {Reserved diagnostics table: coinbase floor-exempt, duplicates allowed, §sec:reasons}

  > "BlockReject / 2 CoinbaseBelowFloor: Coinbase is floor-exempt; BlockReject / 3 CoinbaseDuplicateCommitment: Duplicates allowed; BlockReject / 8 ReleaseBeforeAggLag: Replaced by ReleaseAtRampHeight; RejectReason / 8 DuplicateNewCommitment: Index-keyed state; RejectReason / 21 BridgeLockFieldsInV1: Version-selected parse."

- [ ] #reasons-aggregate-diagnostics {Diagnostic definitions: aggregate and block-admission diagnostics, §sec:reasons}

  > "\texttt{BridgeProofsOverLimit}: Rule~\ref{rule:bridgeposition}, bridge-operation count or batch release-proof count. \texttt{MissingAggregate}: no verified same-branch aggregate meeting the coverage floor; defer activation (Rule~\ref{rule:aggproof}; heights $\le \valAGGLAG$ exempt). \texttt{AggregateTooLarge}: exceeds $\texttt{MAX\_AGG\_SIZE}$ [...]. \texttt{AggregateInvalid}: framing, version or decode failure, or verification under the pinned key fails. \texttt{AggregatePiMismatch}: public inputs do not equal the verifier-derived values of Rule~\ref{rule:aggproof}(2). \texttt{BlockClassInvalid}: $L_{\mathrm{cap}}$ exceeds the top capacity class (Def.~\ref{def:capclass}); the block is invalid, not merely withheld from relay."

## Consensus spec — Zero-knowledge proving: proof-system objects (§sec:proofs)

- [ ] #proofs-coverage-remark {Remark: what the composed block proof and aggregate attest and do not, §sec:proofs}

  > "Together, the composed block proof and chain aggregate attest recorded-slot state transitions, conservation, emission, XMSS authorization, execution and bridge effects (reserves, nullifiers and foreign proofs), PoW against the declared target and cumulative work. Native validation remains required by Rule~\ref{rule:join}; aggregate verification does not establish ASERT, MTP-11 or $\mathit{payloadRoot}$ validity (Def.~\ref{def:asert}, Rule~\ref{rule:headervalid}, Def.~\ref{def:payload})."

- [ ] #def-execroot-leaf {Definition: execution-root leaf layout and tags, Def. def:execroot}

  > "There is one leaf per operation, in P5 order (Def.~\ref{def:placement}). For each operation, set $\mathrm{leaf}_i=\htwo(A_i,W_i)$ with $A_i=[4,\mathit{tx\_index},\mathit{idx}_{\mathrm{lo}},\mathit{idx}_{\mathrm{hi}},a_{\mathrm{lo}},a_{\mathrm{hi}},0^6]$ if $\mathit{op\_type}=4$ (release); $[\mathit{op\_type},\mathit{tx\_index},\mathit{idx}_{\mathrm{lo}},\mathit{idx}_{\mathrm{hi}},0^8]$ if $\mathit{op\_type}\in\{0,1,2,3,5\}$. The slot is $\mathit{idx}_{\mathrm{lo}}+2^{16}\mathit{idx}_{\mathrm{hi}}$, with two $16$-bit limbs; both are zero for locks and registrations. [...] Transaction indices follow P5: zero for matured coins, $1$-based for transactions, and $n_{\mathrm{tx}}$ for releases. Tags: 0 Input delete -> Input commitment; 1 Output insert -> Output commitment; 2 Matured coinbase insert -> Coin commitment; 3 Lock -> $\htwo(\mathit{lock\_word},\mathit{mint\_commitment})$; 4 Release -> $\htwo(C_{\mathrm{rel}},\mathit{nf})$; 5 Registration -> $\htwo(\mathit{chain\_id},\mathit{chain\_id})$."

- [ ] #def-execroot-fold {Definition: executionRoot fold and shared witness, Def. def:execroot}

  > "Set $\mathit{executionRoot}=\mathrm{fold}(0^{12};\mathrm{leaf}_0,\ldots,\mathrm{leaf}_{|\mathrm{ops}|-1})$ (Def.~\ref{def:wordfold}). There is no padding. The same witnessed $(\mathit{op\_type},\mathit{tx\_index},\mathit{idx},C)$ operation records determine both $R\to R^\prime$ and $\mathit{executionRoot}$. Pinned by \path{conformance/execution_kats.json}."

## Consensus spec — Composed block proof (Def. def:blockproof): obligations, public inputs and in-proof rules

- [ ] #blockproof-intro {Definition preamble: composed block proof obligations, Def. def:blockproof}

  > "The composed block proof denotes the one-block obligations below, realized by component proofs and aggregate-circuit bindings. Together they attest the state transition, coinbase accounting and ring transition. It MUST enforce Rule~\ref{rule:bridgeposition}'s count and position limits."

- [ ] #blockproof-tx-auth-eff {Normative rule: transaction authorization binds R, digest and effect summary, Def. def:blockproof}

  > "Transaction authorization MUST bind the prior state root $R$, the signed digest of Def.~\ref{def:digest} and the transaction's realized effects. The internal effect summary is $\eff=[n_{\mathrm{in}},n_{\mathrm{out}},\mathit{fee\_max}_{\mathrm{lo}},\mathit{fee\_max}_{\mathrm{hi}}]\Vert C_{\mathrm{in}}[0:n_{\mathrm{in}}]\Vert C_{\mathrm{out}}[0:n_{\mathrm{out}}]$. It contains $4+12(n_{\mathrm{in}}+n_{\mathrm{out}})$ field elements, without padding. The fee-ceiling limbs use the low/high encoding of Def.~\ref{def:amounts}."

- [ ] #blockproof-eff-digest-expiry-ceiling {Normative rule: eff connected to signed digest; expiry and fee ceiling in-proof, Def. def:blockproof}

  > "The proof MUST connect $\eff$ to Def.~\ref{def:digest}'s version-specific signed data, including expiry and bridge suffixes. For the floating output, owner and salt are signed and the amount follows Rule~\ref{rule:validtx}. Signature verification MUST use the message expanded from that digest. For each transaction, the composed block proof MUST establish $h\le\mathit{expiry\_height}$ and $\mathit{realized\_fee}+\mathit{sec\_fee}\le\mathit{fee\_max}$ using the authenticated block height $h$ and the limits in the signed digest (Def.~\ref{def:txexpiry} and Rule~\ref{rule:validtx}). The verifier profile (\S\ref{sec:verifierprofile}) specifies the concrete wrapped-proof interfaces."

- [ ] #blockproof-padding-prefix {Normative rule: real flags prefix and padding semantics, Def. def:blockproof}

  > "In padded circuit representations, real flags MUST form a prefix ($\mathit{real}_{k+1}\Rightarrow\mathit{real}_k$). Padding has zero amount limbs, contributes nothing to conservation and carries no signature. Wire encodings contain only real records."

- [ ] #blockproof-air-pi-layout {Definition: block AIR 166 public inputs layout, Def. def:blockproof}

  > "The block AIR has $166$ public inputs in this order. Offsets count field elements; intervals are half-open. Words have $12$ limbs; scalar pairs are low/high $16$-bit limbs except the componentwise amount sums specified below. [0,12), [12,24) Entering and exiting state roots; [24,26) Block emission $\emis(h)$; [26,38) First coinbase commitment; [38,40), [40,42) Input and output amount sums; [42,54) Execution root; [54,66) Input-owner digest; [66,78) First real input commitment, or zero if none; [78,90) Input-message digest; [90,94) Base fee: four LE $16$-bit limbs, upper two zero; [94,106) Realized-fee digest; [106,118) First matured commitment, or zero if none; [118,120) Block height; [120,132) Bridge-op digest; [132,144), 144 Second coinbase commitment and presence bit; [145,157), 157 Second matured commitment and presence bit; 158, 159 Current fee occupancy $B(h)$, $L(h)$; [160,162), 162, 163 Parent base fee, $B(h-1)$, $L(h-1)$; [164,166) \texttt{network\_id}: low/high $16$-bit limbs."

- [ ] #blockproof-presence-bits {Normative rule: coinbase/matured commitment and presence inputs, Def. def:blockproof}

  > "Commitment and presence inputs MUST describe the actual coinbase and maturation lists. Absent commitments are zero; present commitments are nonzero. Presence bits are boolean, and a second commitment is present only if the first is present."

- [ ] #blockproof-amount-sums-no-wrap {Normative rule: limb-wise amount sums and no-wrap bound, Def. def:blockproof}

  > "The amount sums add each amount's low and high limbs separately in the field, without carrying: input deletes contribute to the input sum; transaction outputs and lock amounts contribute to the output sum. These sums do not wrap in the field under the capacity-class bound: $N_{\rm inputs}\le\texttt{TOP\_SIG\_CLASS}=\valSIGCLASSTOP$, and the number of output/lock terms is at most $S_{\rm real}\le\valSEGPERSIG\cdot\valSIGCLASSTOP-1$. Each term's limb is at most $2^{16}-1$. The constants MUST satisfy $\valSIGCLASSTOP(2^{16}-1)<p$, $(\valSEGPERSIG\cdot\valSIGCLASSTOP-1)(2^{16}-1)<p$."

- [ ] #blockproof-pi-digests {Definition: owner, message, fee digests in block AIR PIs, Def. def:blockproof}

  > "All folds in this paragraph use initial Word $0^{12}$. In real-input order, the owner digest folds the owners and the message digest folds each input's message Word. That Word folds $[M_j,0^{11}]$ for the sixteen expanded message groups $M_j$ in Def.~\ref{def:digest}, in group order. The fee digest folds $\mathrm{amount\_word}(\mathit{realized\_fee})$ once per transaction in body order. The bridge-op digest is defined in Def.~\ref{def:bridgeroot}. The network key designated by the verifier profile (\S\ref{sec:verifierprofile}) fixes this layout and the wrapped proof interface. Verifiers MUST enforce the count, encodings and bindings of that interface."

- [ ] #blockproof-aggregate-header-binding {Normative rule: aggregate binds Q, bridgeRoot and header fields; versions bound to key, Def. def:blockproof}

  > "The chain aggregate binds $Q\to Q^\prime$ and $\mathit{bridgeRoot}$ (Def.~\ref{def:chainagg}); they are not block AIR public inputs. Within the aggregate circuit, $R'$, $Q'$, $\mathit{executionRoot}$, $\mathit{bridgeRoot}$, $\mathit{baseFee}$, the authenticated block height and parent linkage are bound to the header data from which $\mathit{id}_{\mathrm{latest}}$ is derived. The external verifier checks the smaller independently supplied list in Rule~\ref{rule:aggproof}. The proof MUST bind $\texttt{formatVersion}$ and $\texttt{rulesVersion}$ to the profile-designated key."

- [ ] #blockproof-path-index-slot {Normative rule: path index bits equal recorded slot, Def. def:blockproof}

  > "For every state-tree operation, the authenticated path's index bits MUST equal its recorded slot in the \texttt{executionRoot} computation (Def.~\ref{def:placement}~P7)."

- [ ] #blockproof-basefee-binding {Normative rule: base-fee update enforced in-proof and carried by aggregate, Def. def:blockproof}

  > "The composed block proof MUST enforce Rule~\ref{rule:basefee}'s update from authenticated parent fee and occupancy values. The chain aggregate MUST bind them to the preceding aggregate's values, or to Rule~\ref{rule:basefee}'s prescribed genesis fee and occupancy at the base step. The derived fee MUST equal the current header's \texttt{baseFee} and the value used for every transaction's realized fee and burn. The composed block proof MUST enforce this block's occupancy metrics; the aggregate MUST carry them and the current base fee forward."

## Consensus spec — Composed block proof (Def. def:blockproof): aggregate equalities 1-7

- [ ] #blockproof-eq1-matured {Normative aggregate equality 1: matured coinbase, Def. def:blockproof}

  > "The aggregate MUST enforce these public-input equalities: 1. Matured coinbase. The leaf popped from the ring opens to $c_0,\ldots,c_{m-1}$; the proof recomputes $\mathrm{ring\_leaf}$ (Def.~\ref{def:ring}) and \textsc{insert}s exactly those $c_j$ into $R$."

- [ ] #blockproof-eq2-ring-push {Normative aggregate equality 2: ring push, Def. def:blockproof}

  > "2. Ring push. The pushed leaf equals $\mathrm{ring\_leaf}$ of $\cb_h$'s output commitments."

- [ ] #blockproof-eq3-fee-split {Normative aggregate equality 3: fee split and coinbase total with signed carry, Def. def:blockproof}

  > "3. Fee split. The composed block proof MUST enforce each transaction's realized fee and conservation equation (Rule~\ref{rule:validtx}), including lock amounts and registration burns. The sum of the $\le\mathrm{MAXCB}$ coinbase outputs (each in $[0,A_{\max}]$, committed by $[26,38)$ and $[132,145)$) is enforced internally over un-normalized $16$-bit limb sums with signed carry to equal $\emis(h)+\sum_{\mathit{tx}}\mathit{sec\_fee}(\mathit{tx})+\sum_{\mathit{rel}}\mathit{release\_fee}(a_{\mathit{rel}},h)$ (Rule~\ref{rule:coinbase}), supporting totals up to $\mathrm{MAXCB}\cdot A_{\max}$ (including $A_{\max}+1$) while public input $[24,26)$ carries only $\emis(h)$. Each release's gross amount $a$ is bound to both this coinbase release-fee sum and the batched bridge-block proof via the release execution leaf (\S\ref{sec:bridgeinexec}), with emission and fee schedules evaluated at the authenticated block height $h$."

- [ ] #blockproof-eq4-5-ring-slot-salt {Normative aggregate equalities 4-5: ring slot and coinbase salt, Def. def:blockproof}

  > "4. Ring slot. The ring path's slot $i_{\rm ring}$ satisfies $i_{\rm ring} \equiv h\pmod{2^{d_{\rm ring}}}$ at authenticated block height $h$ ($d_{\rm ring}$ in Def.~\ref{def:ring}). 5. Coinbase salt. The commitment salt equals the value prescribed by Rule~\ref{rule:cbsalt} at that height."

- [ ] #blockproof-eq6-segment-boundaries {Normative aggregate equality 6: component/segment boundaries, Def. def:blockproof}

  > "6. Component boundaries. If the prover splits a block transition into consecutive proved segments, each segment's exiting state and ring roots MUST equal the next segment's entering roots. These segments introduce no separate consensus object; mismatched boundaries MUST be unsatisfiable."

- [ ] #blockproof-eq7-effect-op {Normative aggregate equality 7: effect--op equality, Def. def:blockproof}

  > "7. Effect--op equality. Each transaction's input deletes and output inserts MUST match its full commitments in $\eff$, including multiplicity. Its lock or registration operation MUST match the version-specific signed fields. Placement and order MUST follow Def.~\ref{def:placement}~P5--P7. No transaction effect may be omitted and no extra transaction operation added."

## Consensus spec — Bridge-tree allocation and lock proof bindings (Def. def:bridgeallocation, §sec:bridgebind)

- [ ] #bridgeallocation-proof {Definition: bridge-tree allocation proof obligations, Def. def:bridgeallocation}

  > "The composed block proof MUST establish the predecessor's membership, the new key's non-membership and both leaf updates of Def.~\ref{def:bridgeimt}. Let $j$ be the new leaf's slot and $R_1$ the intermediate root after updating the sorted predecessor's pointer but before writing the new leaf. Each insertion proof MUST establish: 1. $1\le j<2^{\valTREEDEPTH}$, with the append path's index equal to $j$; 2. the updated predecessor's $\mathit{next\_index}=j$; 3. slot $j$ opens to $\EMPTY$ under $R_1$; 4. slot $j-1$ opens to a non-$\EMPTY$ Word under that same $R_1$. The predecessor update's exiting root MUST equal the insertion's entering root. The opening of $j-1$ is against $R_1$, not the root before the predecessor update. For a prefix-filled tree (occupied slots exactly $[0,i_{\rm next})$), these boundary openings identify $j=i_{\rm next}$; the native allocator stores $i_{\rm next}$ off-root."

- [ ] #bridgebind-b1-registry {Normative lock proof binding B1: registry update, §sec:bridgebind}

  > "For each lock, the composed block proof MUST enforce all of the following: B1 (registry update). The proof establishes membership of the credited $\mathit{chain\_id}$ and enforces exactly the update of Def.~\ref{def:bridgelock}, with no $S$ insert for the lock. The credited amount equals the signed $a_{\mathrm{lock}}$. Ordinary spend and coinbase operations do not modify registry leaves or $\mathit{registryRoot}$."

- [ ] #bridgebind-b2-signature {Normative lock proof binding B2: signature over full v2 digest, §sec:bridgebind}

  > "B2 (signature). The signature verifies against the complete version-$2$ $\dig(\mathit{tx})$ of Def.~\ref{def:digest}, including counts, fee ceiling, expiry, coin words and suffix. The version and $\mathit{tx\_index}$ agree with the executed transaction."

- [ ] #bridgebind-b3-cross {Normative lock proof binding B3: cross-bindings and root chaining across bridge ops, §sec:bridgebind}

  > "B3 (cross-bindings). (1) The execution leaf's $(\mathit{lock\_word},\mathit{mint\_commitment})$ equal the digest's $(W_{\mathrm{lock}},W_{\mathrm{mint}})$. (2) The wire routing key, digest $W_{\mathrm{chain}}$, key used to derive $\mathit{mint\_commitment}$ and credited registry key are equal. (3) Each lock update connects its entering registry root to its exiting registry root and includes the lock leaf in $\mathit{executionRoot}$ and $\mathit{bridgeOpDigest}$ (Defs.~\ref{def:execroot} and~\ref{def:bridgeroot}). Across the block's ordered bridge operations (Rule~\ref{rule:transition}), each operation's exiting registry and nullifier roots equal the next operation's entering roots; the first operation's entering roots equal the parent block's roots and the last operation's exiting roots equal the block's final roots committed in \texttt{bridgeRoot}."

## Consensus spec — Chain aggregate and history accumulator (§sec:integrated)

- [ ] #chainagg-pi-layout {Definition: chain aggregate public-input layout (587), Def. def:chainagg}

  > "The chain aggregate over the capacity-class wrappers uses the following ordered public inputs. [...] A root is a $12$-limb Word; an identifier is sixteen little-endian $16$-bit groups of its $32$ bytes. [0,12) $R_{\mathrm{genesis}}$; [12,24) $R_{\mathrm{latest}}$; [24,40) $\mathit{id}_{\mathrm{genesis}}$; [40,56) $\mathit{id}_{\mathrm{latest}}$; [56,72) Cumulative work, sixteen little-endian $16$-bit limbs; 72 Height (number of non-genesis blocks aggregated); [73,85), [85,97) $Q_{\mathrm{genesis}}$, $Q_{\mathrm{latest}}$; [97,109), [109,121) Initial and latest registry roots; [121,133), [133,145) Initial and latest nullifier roots; 145, 146 Latest base fee: low and high $16$-bit limbs; 147, 148 Latest fee occupancy $B(h)$ and $L(h)$ (Rule~\ref{rule:basefee}); [149,151) \texttt{network\_id}: low/high $16$-bit limbs; [151,163) $\mathrm{root}(F_1)$, derived from $\mathit{id}_{\mathrm{genesis}}$ and checked by the verifier; [163,451) History frontier $\mathit{hist\_peaks}_{\mathrm{latest}}$: $24$ Words in increasing peak-index order; [451,459) Cyclic circuit digest ($8$ field elements); [459,587) Constants/sigmas Merkle cap ($16$ hashes of $8$ elements)."

- [ ] #chainagg-pinned-key-network {Normative rule: PI count, pinned digest/cap, network-pair binding, Def. def:chainagg}

  > "The pinned production key has $587$ public inputs (\path{conformance/mainnet/fold_vk.json}); verifiers MUST enforce that count. The final digest and cap, in cap-index order, MUST equal those of the pinned verifying key, in addition to successful proof verification. The aggregate circuit binds the network pair to the network identified by $\mathit{id}_{\mathrm{genesis}}$ and to each wrapped block AIR's network pair. $\mathit{id}=\texttt{hashPow}$ (Def.~\ref{def:hdrid}); history values follow \S\ref{sec:hist}. The fee and occupancy fields are carried under Rule~\ref{rule:basefee}."

- [ ] #chainagg-step-linkage {Normative rule: per-block entering roots, parent linkage, cum work, base case, Def. def:chainagg}

  > "Each block's entering $(R, Q, \mathit{registryRoot}, \mathit{nullifierRoot})$ MUST equal the previous aggregate's latest values; each block's $\texttt{hashPrevBlock}$ MUST equal the previous $\mathit{id}_{\mathrm{latest}}$; $\mathit{cum\_work}$ MUST advance by that block's work. The base case pins $R_{\mathrm{genesis}}$, $Q_{\mathrm{genesis}}$, the sentinel-initialized registry and nullifier roots (Defs.~\ref{def:registry}, \ref{def:nullifierset}), and $\mathit{id}_{\mathrm{genesis}}$. $\mathit{bridgeRoot}_{\mathrm{latest}}$ is derived from the latest bridge state and the tip's bridge-op-digest."

- [ ] #chainagg-bridge-branch {Normative rule: bridge branch selection and batched bridge-block proof, Def. def:chainagg}

  > "When $\mathit{bridgeOpDigest}=0^{12}$ (a block with no bridge operations), the chain aggregate constrains $\mathit{registryRoot}_{\mathrm{next}}=\mathit{registryRoot}_{\mathrm{prev}}$ and $\mathit{nullifierRoot}_{\mathrm{next}}=\mathit{nullifierRoot}_{\mathrm{prev}}$ directly without requiring an identity bridge-aggregate proof. When $\mathit{bridgeOpDigest}\ne 0^{12}$, the chain aggregate verifies one batched bridge-block proof that establishes the sequential registry and nullifier transitions over all $1\le k\le\texttt{MAX\_BRIDGE\_PROOFS}$ bridge operations (Rule~\ref{rule:transition}), binds their leaves to $\mathit{bridgeOpDigest}$ (Def.~\ref{def:bridgeroot}) and verifies up to $\texttt{MAX\_RELEASE\_BATCHES}$ batch release proofs ($\Pi_{\mathrm{meta}}$) covering all releases in the block under Rule~\ref{rule:bridgein}(1)."

- [ ] #chainagg-bridge-sel-zero-preimage {Rationale/normative: bridge_sel derived in-circuit; zero-preimage assumption, Def. def:chainagg}

  > "The branch selector $\mathit{bridge\_sel}=(\mathit{bridgeOpDigest}\ne 0^{12})$ is derived deterministically inside the aggregate circuit rather than chosen by the prover; soundness of this conditional bypass relies on zero-preimage resistance of the Poseidon2-$w24$ fold (Def.~\ref{def:bridgeroot}): no computationally bounded adversary can exhibit a non-empty sequence of $k\ge 1$ valid bridge execution leaves whose $12$-limb ($\approx 372$-bit) $\mathit{bridgeOpDigest}$ equals $0^{12}$."

- [ ] #chainagg-pow-work {Normative rule: aggregate decodes nBits, checks PoW, advances work, Def. def:chainagg}

  > "Per block the aggregate decodes that header's $\texttt{nBits}$, checks $\texttt{hashPow}\le$ target and advances cumulative work under Rule~\ref{rule:forkchoice}. The aggregate circuit binds the tip header limbs as specified by Def.~\ref{def:blockproof}; Rule~\ref{rule:aggproof} specifies the external verifier inputs."

- [ ] #def-aggwire {Definition and normative rules: aggregate wire object, Def. def:aggwire}

  > "The relay object is the chain-aggregate proof (Def.~\ref{def:chainagg}), encoded as four ASCII bytes \texttt{SAGG}, one version byte \texttt{0x01}, then the proof bytes. The complete object MUST be at most $\texttt{MAX\_AGG\_SIZE}=\valMAXAGGSIZE$ bytes. Verifiers MUST reject oversized objects before parsing and reject a different magic or version. They MUST verify under \path{conformance/mainnet/fold_vk.bin} and check that key's bytes against the SHA-256 in \path{conformance/mainnet/fold_vk.json}. The proof bytes MUST be in canonical encoding as in Def.~\ref{def:envelope}: decoding and re-encoding them MUST reproduce them exactly. The aggregate is a separate object, excluded from header preimages and block identifiers; it need not accompany each block or be included in block serialization."

- [ ] #hist-intro-constants {Definition: history accumulator constants, §sec:hist}

  > "The aggregate carries a Poseidon2 Merkle Mountain Range over header identifiers. Constants: $\texttt{HIST\_PEAKS} = \valHISTPEAKS$ frontier entries, $\texttt{HIST\_MAX\_HEIGHT} = \valHISTMAXHEIGHT$ ($= 2^{24}-2$), and the domain tags $\mathrm{DOM\_HIST\_LEAF}$, $\mathrm{DOM\_HIST\_NODE}$, $\mathrm{DOM\_HIST\_BAG}$ (\S\ref{sec:domainsep}). Pinned by \path{conformance/history_accumulator_kats.json}."

- [ ] #def-histleaf {Definition: history leaf, node and bag, Def. def:histleaf}

  > "For a block identifier $\mathit{id}$ (Def.~\ref{def:hdrid}) let $g_{\mathit{id}}$ be its sixteen little-endian $16$-bit groups (bytes $2g, 2g{+}1$ for $g\in[0,16)$). Then $\mathrm{leaf}(\mathit{id}) = \Hsh([\mathrm{DOM\_HIST\_LEAF},g_{\mathit{id}},0^{7}])[0:12]$, $\mathrm{node}(l, r) = \htwo(\htwo(l,r),[\mathrm{DOM\_HIST\_NODE},0^{11}])$, $\mathrm{bag}(p, a) = \htwo(\htwo(p,a),[\mathrm{DOM\_HIST\_BAG},0^{11}])$, where $l,r$ are the left and right child Words, $p$ is a peak Word, and $a$ the bagging accumulator."

- [ ] #def-histappend {Definition: frontier occupancy, append and root, Def. def:histappend}

  > "$F_n$ has $\texttt{HIST\_PEAKS}$ entries and count $0\le n\le2^{24}-1$. Entry $i$ holds a height-$i$ peak iff bit $i$ of $n$ is set; otherwise it is zero. Determine occupancy from $n$, never from an entry's value. Leaf $h$ is $\mathrm{leaf}(\mathit{id}_h)$, including genesis at $h=0$; thus $F_1$ has only entry~0 occupied. To append leaf Word $x$: 1. Reject $n>\texttt{HIST\_MAX\_HEIGHT}$; set $c=x$. 2. Visit entries $i=0,\ldots,\texttt{HIST\_PEAKS}-1$ using bits of the entering count $n$. If bit $i$ is set, set $c=\mathrm{node}(F_n[i],c)$ and clear that entry. Otherwise store $c$ in entry $i$ and stop; higher entries remain unchanged. 3. Reject carry beyond the last entry; increment the count to $n+1$. For $\mathrm{root}(F_n)$, start with $a=[\mathrm{DOM\_HIST\_BAG},n,0^{10}]$. Visit occupied entries in descending order, setting $a=\mathrm{bag}(F_n[i],a)$; return $a$."

- [ ] #rule-histappend {Consensus Rule: History accumulator step, rule:histappend}

  > "For block $h$, the aggregate MUST enforce $1\le h\le\texttt{HIST\_MAX\_HEIGHT}$ and append $\mathrm{leaf}(\mathit{id}_h)$ to $F_h$ using the aggregate-verified identifier. The base step ($h=1$) derives $F_1$ from the genesis identifier; later steps use the preceding aggregate's frontier. The aggregate MUST expose $F_{h+1}$ as the latest frontier and re-derive $\mathit{hist\_anchor}=\mathrm{root}(F_1)$ from the genesis identifier at every step under Rule~\ref{rule:aggproof}. The merge schedule uses height bits $0$ through $23$; bits $24$ through $31$ MUST be zero. The height limit is specified in Rule~\ref{rule:forkchoice}."

## Consensus spec — Verifier profile (§sec:verifierprofile)

- [ ] #def-verifying-key-designation {Definition: network designates VK bytes}

  > "The network definition MUST designate the exact block-proof and chain-aggregate verifying-key bytes and their digests under \S\ref{sec:verifierprofile}."

- [ ] #verifierprofile-scope {Normative scope: verifier profile does not replace native validation, §sec:verifierprofile}

  > "This specification adopts the profile in \path{docs/spec/verifier-profile.json} to define proof encodings and verification behavior not specified algorithmically here. The profile covers aggregate and registered release proofs: parsers, verifier-key formats, Fiat--Shamir transcripts, extension fields, width-$16$ Poseidon2, FRI, recursion and public-input bindings. It does not replace native block validation or the registry, reserve and nullifier rules."

- [ ] #verifierprofile-designation-rules {Normative rules: profile designation, acceptance reproducibility, §sec:verifierprofile}

  > "The designated profile MUST identify the immutable source revision including vendored changes, locked dependencies, exact build settings and toolchain, verification entry points, network VK artifacts and release-envelope common-data artifact. Each release verifier profile MUST also designate $D_{\rm release}$ (Def.~\ref{def:envelope}). Each artifact MUST have an exact byte format and cryptographic digest. The profile MUST fix runtime options that change acceptance; developer or test modes MUST NOT substitute for the designated mode. Independent implementations MUST reproduce the designated acceptance behavior under the same trusted inputs, including parsing behavior. Changes affecting acceptance require an explicit consensus-version decision."

- [ ] #verifierprofile-vk-trust {Normative rule: aggregate VK trusted, release VK untrusted, §sec:verifierprofile}

  > "Aggregate VK bytes are trusted network configuration. Release VK bytes are untrusted verifier-only data checked against the registered commitment and trusted envelope common data; they MUST NOT supply the common data themselves. Verifiers MUST use the designated profile and key rather than library defaults."

- [ ] #verifierprofile-designation-fri-params {Normative designation: profile version, release common data, FRI parameters, §sec:verifierprofile ¶Designation}

  > "Profile version $1$ fixes the source and dependency digests, Rust \texttt{nightly-2026-08-16} and the Linux x86-64 reference verifier. Release envelope version $\valEnvelopeVersion$ uses the serialized common data in \path{docs/spec/verifier-profile/release-common.bin}. The production inner FRI parameters are blowup $16$, $57$ queries and $16$ grinding bits; outer recursion uses blowup $16$, $54$ queries and $22$ grinding bits with reduction arity $4$. Both extension degrees are $8$. The verifier initializes FRI mode $0$ before constructing common data or verifying a proof and keeps that mode fixed for its lifetime."

## Consensus spec — Security, constants, genesis and signing domain (Ch. Constants)

- [ ] #security-formal-conditional {Informative statement: Lean proves conditional soundness/completeness, §sec:security}

  > "The Lean formalization proves conditional soundness and completeness results for the value-relevant consensus model. The companion paper [12] maps the formal results to this specification and records their assumptions."

- [ ] #constants-artifact-bundle {Normative rule: artifact bundle and generated TeX, Ch. Constants}

  > "Bundle version $5$ has manifest SHA-256 [...] and is enumerated in \path{docs/spec/spec-artifacts.json}, which records the specification, rules and export versions and the exact SHA-256 and byte length of each file. The listed files and stated scopes are normative; unlisted files are not. The bundle includes \path{conformance/consensus_constants.json}, the generated TeX values, the width-$24$ hash and Bitcoin-anchor profiles, envelope pins and selected conformance suites. Generated TeX MUST reproduce those source values. Vector inputs and expected results constrain only their stated cases. The conformance suite is export $\valExportVersion$ [...]. Component cases specify their named checks; satisfying one component case does not establish whole-block validity."

- [ ] #constants-table-core {Consensus values table (selected value-relevant rows), Table tab:consts}

  > "$\MAXIN$, $\MAXOUT$: $\valMAXINPUTS$, $\valMAXOUTPUTS$; MAXCB: $\valMAXCB$ coinbase outputs; fixed by Def.~\ref{def:ring}; MAX_RELEASE_PROOF_BYTES; MAX_RELEASE_VK_BYTES; MAX_RELEASE_AMOUNT: $\valMAXRELEASEAMOUNT$ units, gross; Units per coin; $A_{\max}$; $\FFEE$: $\valFFEEUNITS$ units; base-fee floor and minimum release-fee floor (Def.~\ref{def:release}); $\FLOOR$; EMISSION_INITIAL; HALVING_INTERVAL: $\valHALVING$ blocks; emission is zero from era $\valEMISSIONZEROERA$; State depth; capacity; Ring depth; maturity; MAX_PAYLOAD; TARGET_PAYLOAD: MAX_PAYLOAD/2; Fee occupancy bytes: framing / coinbase output / release; SIG_CLASSES; SEG_PER_SIG_EQUIV; TOP_SIG_CLASS (largest capacity class); TARGET_LOAD: TOP_SIG_CLASS/2; VSIZE_REF fee-accounted bytes (Rule~\ref{rule:validtx}(4)); BASE_FEE_MAX_CHANGE_DENOM; BASE_FEE_MAX units per reference transaction; [...] AGG_LAG; MAX_AGG_SIZE bytes, including framing; HIST_PEAKS; HIST_MAX_HEIGHT; [...] MAX_BRIDGE_PROOFS lock, register and release operations per block; MAX_RELEASE_BATCHES batch release proofs per block; MIN_LOCK_AMOUNT (smallest gross clearing $\FLOOR$ at terminal $40$ bps); REGISTRATION_FEE ($\valREGFEEFLOORMULT\times\FLOOR$), burned; RELEASE_EPOCH_CAP reserved; UNLIMITED at launch."

- [ ] #constants-vsize-ref-placement {Normative note: reference tx placement bytes and total emission, Ch. Constants}

  > "The $1$-in/$2$-out reference transaction adds $12$ placement bytes to its fee-accounted size. Total scheduled emission is $\valTOTALSUPPLYCOINS$ coins before burns (Rule~\ref{rule:coinbase})."

- [ ] #constants-state-occupancy-bound {Derived constant: live-state occupancy bound at history limit, Table tab:consts}

  > "Derived live-state occupancy at the history limit: $\lfloor\valTerminalIssuedUnits/\valFLOORUNITS\rfloor+\valMAXCB\cdot\valHISTMAXHEIGHT=\valStateOccupancyBound<\valCAPACITY$ (margin $\valStateCapacityMargin$ slots); cleared slots are reusable from the following block (P3)."

- [ ] #genesis-network-pins {Normative rule: network definition pins genesis, MAX_TARGET, ring depth, VKs}

  > "A network definition MUST fix the exact genesis header and identifier, the exact \texttt{MAX\_TARGET} and its compact encoding, ring depth and profile-designated verifier-key bytes and digests. The genesis timestamp is the header's timestamp; the ASERT anchor is defined in Def.~\ref{def:asert}. Different ring depths require their corresponding network keys."

- [ ] #genesis-contents {Definition: genesis block contents}

  > "Genesis has height zero, no coinbase, transactions or releases, and no registered spend layers. It has no serialized producer body. Its parent identifier is $0^{32}$ and its base fee is $\FFEE$. Its payload root is the value fixed in the network-designated genesis header. Its state and ring are empty. Genesis roots for ring depth $7$ are listed in \S\ref{app:kat}. The configured genesis header MUST satisfy the header rules, including PoW. Conformance fixture headers do not select a network's genesis."

- [ ] #signingdomain-ids-schedule {Normative rule: network_id values and fork_id schedule, §sec:signingdomain}

  > "The network identifiers are $\valMainnetNetworkId$ for mainnet, $\valTestnetNetworkId$ for testnet and $\valRegtestNetworkId$ for regtest. Each launch schedule contains one entry: $\mathit{fork\_id}=0$, activated at height zero. Each network definition MUST fix an unsigned $32$-bit \texttt{network\_id} and a schedule of unsigned $32$-bit \texttt{fork\_id} values. Activation heights MUST strictly increase, starting at zero; identifiers MUST NOT repeat within the schedule. At inclusion height $h$, the entry with greatest activation height $\le h$ applies, including during historical validation and reorgs."

- [ ] #signingdomain-binding {Normative rule: native and proof bind digest to configured pair at authenticated height, §sec:signingdomain}

  > "Networks requiring replay isolation MUST use distinct \texttt{network\_id} values. A fork requiring replay isolation MUST activate a distinct signing-domain pair; ordinary upgrades preserve the pair. Native signature validation and the composed block proof MUST bind the digest to the configured pair at the authenticated block height. Transactions MUST NOT select either value; neither is a transaction wire field. Transaction identifiers MUST be computed using the signing domain applicable at inclusion. A transaction identifier is stable across heights within one signing domain. Authorizations for a previous domain do not carry across its replacement."

- [ ] #signingdomain-releases {Normative rule: releases and replay-isolating forks, §sec:signingdomain}

  > "Releases bind the domain they name in the batch digest (Def.~\ref{def:release}) and are accepted only where the active pair equals the named pair (Rule~\ref{rule:bridgein}(2)); a burn valid before a replay-isolating activation is claimable only on the side that keeps the old pair. A fork that requires replay isolation MUST re-register every bridged chain whose remote burn format cannot carry the domain, so that such chains' pre-fork burns are inert on the new side."

- [ ] #kat-reference-suites {Normative rule: conforming implementation reproduces artifact-bundle suites, §app:kat}

  > "A conforming implementation MUST reproduce the cases in the normative artifact bundle, including these suites (paths relative to \texttt{conformance/}): Transaction encodings and digests tx_kats.json; Registry registry_kats.json; Registration envelopes registration_kats.json; Payload commitments payload_kats.json; Nullifier set nullifier_kats.json; Release verification bridge_release_kats.json; Difficulty adjustment difficulty_kats.json; Execution commitments execution_kats.json; Fee model fee_model_kats.json; History accumulator history_accumulator_kats.json; Producer body producer_body_kats.json; Parser boundaries parse_boundary_kats.json; Placement placement_kats.json; Coinbase coinbase_kats.json."

- [ ] #kat-genesis-roots {Reference values: genesis roots, §app:kat}

  > "$R_{\mathrm{genesis}} = z_{30}$ (empty depth-$30$ state tree) 0b0d385d50091c12003c74d130a81da81614843263228c4e42d42ae64908ac2f5fc32e7b371ab14f0c2abd9e34b2270d; $Q_{\mathrm{genesis}} = z_8$ (empty depth-$7$ ring) 7d4c31d106a60a1731fa077e5db28ce02f25ab6d628bcf68354847186281a3160b83cc2f2df9fd613a4b80a54be0d65c; $\mathit{registryRoot}_{\mathrm{genesis}}$ 7a975ed4[...]3a7ba0ef; $\mathit{nullifierRoot}_{\mathrm{genesis}}$ 606ef4ca[...]0931ef1d; $\mathit{bridgeRoot}_{\mathrm{genesis}}$ 57a58162[...]76b51f0b. Root Words below use display hex: concatenate each canonical limb as eight hex digits in limb-index order. This differs from wire encoding, which emits each limb as four little-endian bytes (Def.~\ref{def:word})."

## Consensus spec — References and encoding conventions (Ch. References; end of Ch. Constants)

- [ ] #refs-sha256-rfc6962-normative {Normative references: FIPS 180-4 SHA-256 and RFC 6962 §2.1 MTH, scope limited to Def. def:payload}

  > "[2] NIST, \emph{Secure Hash Standard}, FIPS~180-4. (Normative: SHA-256 in Def.~\ref{def:payload}.) [...] [8] B.~Laurie, A.~Langley, E.~Kasper, \emph{Certificate Transparency}, RFC~6962, \S2.1. (Normative only for the SHA-256 Merkle Tree Hash construction in Def.~\ref{def:payload}; not for Certificate Transparency's other protocols.)"

- [ ] #refs-plonky2-goldibear-verifier {Reference: vendored GoldiBear Plonky2 is the recursion implementation reference; upstream does not identify the verifier}

  > "[9] Plonky2, as adapted by the vendored GoldiBear fork in \path{prover/fold/vendor/plonky2_goldibear}. (Implementation reference for recursion, \S\ref{sec:proofs}; generic upstream Plonky2 does not identify the network's verifier. The verifier artifact and configuration are designated under \S\ref{sec:verifierprofile}.) [...] [5] Telos Network Plonky3, revision \texttt{cf7bd91}; KoalaBear width-$24$ Poseidon2 profile and proving substrate. (Profile provenance for Def.~\ref{def:hash}; the canonical algorithm and vectors are fixed by the normative artifact named there.)"

- [ ] #encoding-hex-conventions-pd {Encoding convention: display hex vs wire limb order; SHA-256 byte-order hex; parameter digest PD}

  > "Root Words below use display hex: concatenate each canonical limb as eight hex digits in limb-index order. This differs from wire encoding, which emits each limb as four little-endian bytes (Def.~\ref{def:word}). SHA-256 digests use byte-order hex. The parameter digest $\mathrm{PD}$ is SHA-256 of the width-$24$ profile's \texttt{round\_constants.beginning}, \texttt{partial} and \texttt{ending} arrays, in that order (Def.~\ref{def:hash}). Each canonical value is encoded as four little-endian bytes; full-round arrays use row-major order (rounds before lanes). The $215$ constants occupy $860$ bytes."

## Generated consensus constants (docs/spec/generated/consts.tex, profile-consts.tex)

- [ ] #genconsts-source-of-truth {Normative note: generated constants pipeline, docs/spec/generated/README.md}

  > "`consts.tex` | `docs/spec/tools/gen_spec_consts.py` | `\val*` macros for the consensus constants in `conformance/consensus_constants.json`; `profile-consts.tex` | `docs/spec/tools/gen_spec_artifacts.py` | source-derived limits and envelope pins. [...] Change it in the reference implementation, regenerate the conformance JSON with `cargo run --bin gen_conformance`, regenerate `consts.tex` with `python3 docs/spec/tools/gen_spec_consts.py`, and commit all three."

- [ ] #genconsts-values-tx-fee {Generated values: tx, amount and fee constants, consts.tex}

  > "\valMAXINPUTS{32} \valMAXOUTPUTS{32} \valAMAX{4,294,967,295} \valMAXRELEASEAMOUNT{1,000,000,000} \valFFEEUNITS{2} \valFLOORUNITS{21,000} \valBASEFEEDENOM{8} \valBASEFEEGENESIS{2} \valBASEFEEMAX{4,294,967,295} \valVSIZEREF{7,527} \valBODYFRAMINGBYTES{13} \valCOINBASEOUTVBYTES{56} \valRELEASEVBYTES{152} \valSECBPSRAMP{4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19} \valSECBPSTERMINAL{20} \valSECBPSTERMINALFROM{11} \valEMISSIONINITIAL{50,000,000} \valHALVING{210,000} \valREGISTRATIONFEE{210,000} \valMINLOCKAMOUNT{21,084} \valEMISSIONZEROERA{26}"

- [ ] #genconsts-values-structure {Generated values: tree, signature, header, capacity and bridge limits, consts.tex}

  > "\valTREEDEPTH{30} \valXMSSHEIGHT{16} \valAUTHNODES{16} \valWOTSW{4} \valWOTSCHAINLEN{3} \valWOTSCHAINS{133} \valKPSEEDELEMS{5} \valKPTREEELEMS{4} \valSIGBYTES{7,192} \valRINGSLOTS{128} \valRINGDEPTH{7} \valCOINBASEMATURITY{128} \valHEADERBYTES{292} \valMAXPAYLOAD{33,488,896} \valAGGLAG{6} \valSIGCLASSES{128, 256, 512} \valSIGCLASSTOP{512} \valSEGPERSIG{8} \valMAXAGGSIZE{524,288} \valPOWDOM{0x53505057} \valPOWWORDS{9} \valPOWLIMBS{99} \valMAXBRIDGEPROOFS{32} \valMAXRELEASEBATCHES{4} \valMAXCB{2} \valMAXRELEASEPROOFBYTES{524288} \valMAXRELEASEVKBYTES{262144} \valEnvelopeVersion{1} \valReleaseTraceWidth{215} \valReleaseNumPis{84} \valRulesVersion{1} \valMAXTARGET{2^{232}} \valMAXTARGETCOMPACT{1e010000} \valMainnetNetworkId{1} \valTestnetNetworkId{2} \valRegtestNetworkId{3}"

- [ ] #genconsts-header-offsets {Generated values: header byte offsets, consts.tex}

  > "\valOffNVersion{0} \valOffHashPrevBlock{4} \valOffPayloadRoot{36} \valOffNTime{68} \valOffNBits{72} \valOffNNonce{76} \valOffStateRoot{80} \valOffRulesVersion{128} \valOffExtraNonce{132} \valOffRingRoot{140} \valOffExecutionRoot{188} \valOffBridgeRoot{236} \valOffBaseFee{284}"

## Normative profile — network-parameters.json (docs/spec/)

- [ ] #netparams-profile {Normative artifact: network parameters profile}

  > "\"profile_version\": 1, \"spec_version\": \"1.7\", \"max_target_hex\": \"0000010000000000000000000000000000000000000000000000000000000000\", \"max_target_compact\": \"0x1e010000\", \"signing_network_ids\": { \"mainnet\": 1, \"testnet\": 2, \"regtest\": 3 }, \"launch_fork_schedule\": [[0, 0]], \"publication_genesis\": { \"identifier_hex\": \"0000...0000\", \"role\": \"dummy publication value; not an operational network pin\" }"

## Normative artifacts — release-envelope dimensions (spec-artifacts.json, verifier-profile.json, registration_kats.json, generated/profile-consts.tex)

- [ ] #artifacts-registration-kats-num-pis-normative {Normative scope: registration_kats.json release_num_pis declared normative, docs/spec/spec-artifacts.json}

  > "\"path\": \"conformance/registration_kats.json\", [...] \"normative_scope\": \"supported_envelope_versions, release_trace_width and release_num_pis normative; envelope_conformance.min_* describe the standalone prover configuration and do not select the recursive release envelope; vectors constrain their stated cases only\""

- [ ] #registration-kats-envelope-dimensions {Normative value: release_trace_width 215, release_num_pis 84, conformance/registration_kats.json (same values in consensus_constants.json registration.envelope_conformance)}

  > "\"envelope_conformance\": { \"release_trace_width\": 215, \"release_num_pis\": 84, \"min_log_blowup\": 1, \"min_num_queries\": 216, \"min_pow_bits\": 16 }"

- [ ] #profileconsts-release-num-pis {Generated macro: valReleaseNumPis = 84, docs/spec/generated/profile-consts.tex}

  > "% GENERATED by docs/spec/tools/gen_spec_artifacts.py; source-derived limits and envelope pins. [...] \newcommand{\valReleaseTraceWidth}{215} \newcommand{\valReleaseNumPis}{84}" (generated from `registration_kats.json` `envelope_conformance.release_num_pis`; the macro is not referenced in the spec body, which states the wrapper count as the literal $57$ in Def.~\ref{def:release})

- [ ] #verifierprofile-json-release-pi-counts {Normative profile values: release statement/wrapper PI counts and common data, docs/spec/verifier-profile.json "release"}

  > "\"release\": { \"envelope_version\": 1, \"common_data\": { \"path\": \"docs/spec/verifier-profile/release-common.bin\", \"bytes\": 765, [...] \"format\": \"CommonCircuitData<KoalaBear, 8, 8>, SpecieGateSerializer\" }, \"proof_format\": \"ProofWithPublicInputs<KoalaBear, Poseidon2KoalaBearConfig, 8, 8>::from_bytes with designated common data\", \"vk_format\": \"VerifierOnlyCircuitData<Poseidon2KoalaBearConfig, 8, 8>::from_bytes\", \"statement_public_inputs\": 49, \"wrapper_public_inputs\": 57, \"degree_bits\": 15, \"dummy_table\": { \"rows\": 2, \"columns\": 1, \"entries\": \"all zero\" }, \"d_release\": [ 815330850, [...] 1927623686 ] }"

- [ ] #verifierprofile-json-acceptance-scope {Normative scope statement: verifier profile acceptance scope, docs/spec/verifier-profile.json}

  > "\"acceptance_scope\": \"Proof decoding, cryptographic verification and public-input checks at the named entry points. Native block validity, registered trust inputs and network selection are independently required. Local process failure is not an acceptance verdict.\""

## Conformance docs (conformance/README.md, conformance/KAT-CONSUMERS.md, informative)

- [ ] #conformance-normative-scope {Scope statement: consensus_constants normative, KATs normative only for stated checks; per-network fold keys and ring depth}

  > "The numeric values in `consensus_constants.json` are normative. Each KAT is normative for the checks it states, not a claim of whole-block validity or a complete network definition. [...] | `mainnet/fold_vk.*`, `regtest/fold_vk.*` | Fold verification keys and metadata per network (ring depth 7 on mainnet, 3 on regtest) |"

- [ ] #conformance-generated-by-reference {Descriptive statement: top-level vectors produced by the Rust gen_conformance reference}

  > "The top-level JSON files are produced by `gen_conformance`: `(cd prover/validity && cargo run --release --bin gen_conformance)`. `VERSION` is generated from the reference source. It is a revision label, not a digest of the directory; the bundle and vendor manifests carry the file hashes. The fold keys and aggregate fixtures have their own producers."

- [ ] #conformance-vector-caveats {Reading notes: payload_kats and header_kats limits}

  > "`header_kats.json` does not designate a network genesis. `payload_kats.json` checks release-leaf serialization with sample witness bytes, not the validity of a release proof. In `xmss_signature_kats.json`, a WOTS leaf's `owner` is the leaf public key; a coin owner is an XMSS root."

- [ ] #katconsumers-check-limits {Scope statement: KAT consumer check does not establish independence}

  > "The consumer check confirms that every family is listed and that the C++ checkers cited in the first table exist and appear in the default `make check` target. It does not run the tests, inspect individual cases, or establish implementation independence. [...] A test that calls the same helper that generated a vector does not compare independent implementations. The rows name consumers that recompute or parse the stated values through another path. Each KAT covers its listed cases, not all inputs or whole-block validity."

- [ ] #katconsumers-native-vs-air-rows {Consumer table rows: families compared against AIR, and witness-bundle parity gap}

  > "| `execution_kats` | `check_exec.cpp` plus `pq_w24_exec_digest_vs_circuit.rs`: operation digest and AIR public inputs. | [...] | `occupancy_kats` | `check_occupancy_kats.cpp` plus `occupancy_equivalence.rs`: payload size, load, and AIR accumulators. [...] | `producer_body_kats` | `producer_body_kat_tests.cpp` checks producer-body framing and emitter fields; whole-block acceptance is separate. | [...] | `witness_bundle_v1` | `witness_bundle_tests.cpp` and fold codec tests check hand-authored bytes and `bridge_v3` cases; parity with the production emitter is not checked here. |"

## Node spec — BLOCK-BODY-WIRE-FORMAT.md (node/specs/)

- [ ] #bodywire-two-framings {Descriptive statement: relayed body vs producer body framings, intro}

  > "This document describes the byte format accepted by the node's relayed-body codec and the items used to compute `payloadRoot`. The consensus specification defines block validity, placement, release sections and the payload commitment. The producer body sent to the fold is a different framing: it begins with an emission value and uses self-delimiting transactions."

- [ ] #bodywire-byte-layout {Definition: relayed block-body byte layout, §Byte layout}

  > "u8 n_cb 1..MAX_OUTPUTS at parse (1..MAXCB at connect); n_cb × (u64 amount | Word owner) coinbase outputs; salts are derived; u32 n_matured mandatory, including when zero (<= MAXCB); n_matured × u32 slot destination slots for popped coinbase outputs (< CAPACITY); u32 n_tx (<= 0xFFFF); n_tx × (u32 tx_len | tx_len bytes) exact canonical transaction wire bytes; if releases are present: u32 n_releases 1..=MAX_BRIDGE_PROOFS (32); n_releases × (Word chain_id | u64 gross | Word dest_owner | Word nf | u32 slot); u32 n_batches 1..=MAX_RELEASE_BATCHES (4); n_batches × (u32 b_cnt | u32 proof_len | proof | u32 vk_len | vk | 5 × Word params) with 1 <= b_cnt <= 32 and sum(b_cnt) == n_releases"

- [ ] #bodywire-section-rules {Normative description: section ordering and decode failures, §Byte layout}

  > "Every body starts with its coinbase. The matured-slot section follows the coinbase and precedes the transaction count. Input and output placement slots are inline inside each transaction's wire bytes; the release slot follows its statement fields. Release and batch-witness sections are both absent when there is no release. A present zero-count release section, a missing or empty batch-witness section, `n_batches > 4`, `b_cnt == 0`, or `sum(b_cnt) != n_releases` fails decoding. The body has no trailing bytes. Genesis has no body. It is installed as a fixed anchor and identified by its hard-coded hash; its body is an empty byte buffer, and the rules in this document do not apply to it."

- [ ] #bodywire-decode-vs-validity {Descriptive statement: parse-time vs connect-time boundaries, §Decode and validity boundaries}

  > "The codec parses 1–32 (`MAX_OUTPUTS`) coinbase outputs, checks each amount against `A_MAX` and each owner Word for canonical form (`< P`). Block validity further limits coinbase outputs to `MAXCB = 2`. At parse time, `n_matured <= MAXCB`, each slot is below `CAPACITY`, `n_tx <= 0xFFFF`, each transaction length fits the remaining bytes and each transaction decodes at exactly that length. The matured count must also equal the count popped from the parent ring at connect time. For releases, `1 <= n_releases <= MAX_BRIDGE_PROOFS (32)`, each `gross <= MAX_RELEASE_AMOUNT (1,000,000,000)`, each slot is below `CAPACITY`, `1 <= n_batches <= MAX_RELEASE_BATCHES (4)`, each `1 <= b_cnt <= 32`, `sum(b_cnt) == n_releases`, and each batch proof (`<= 512 KiB`) and verifier key (`<= 256 KiB`) is length-bounded before allocation. Word canonicality is checked on all decoded fields. [...] parent-relative validity and state application happen later."

- [ ] #bodywire-payload-projection {Descriptive statement: payloadRoot item projection in node codec, §payloadRoot item projection}

  > "1. The coinbase item: `n_cb` followed by its output records. 2. The matured item: the matured-slot section's exact bytes, `n_matured` followed by each slot, all little-endian `u32`. It is always present; an empty section gives the 4-byte item `00000000`. 3. Each transaction's full canonical wire bytes. Its outer `tx_len` prefix is excluded. 4. Each release item: its 156-byte statement (`chain_id | gross | dest_owner | nf | slot`), followed by `SHA256` of the encoding of the batch witness that covers it (`b_cnt | proof_len | proof | vk_len | vk | 5 × Word params`). Each release item is 188 bytes; the releases of one batch carry the same digest."

- [ ] #bodywire-uncommitted-counts {Rationale passage: which counts are not payload items, §payloadRoot item projection}

  > "The matured section is one item, so its count and its slots are bound together: a body with an altered matured section has a different `payloadRoot` and therefore a different block hash. The transaction count, the release and batch-witness section counts and the outer transaction length prefixes are not items; they still affect parsing and validity. With no items, as for genesis, the payload root is `SHA256` of the empty byte string. The header's `payloadRoot` must equal the root recomputed from the decoded body."

## Node spec — FOLD-PRODUCER-STATE-MACHINE.md (node/specs/, normative for the node): node/daemon boundary, reply handling and coverage (§4, §10)

- [ ] #foldprod-boundary {Normative scope: node/daemon boundary and FOLD call}

  > "**Boundary.** The two sides meet at a single call, `FOLD(prev_agg, block, witness_bundle) → (rc, agg)` (§4), and the `witness_bundle` wire format (§7). The node's side of both is normative here and the daemon's side in the prover spec; the wire format is pinned by a shared KAT (§7c). The daemon holds no chain state; the node owns all of it."

- [ ] #foldprod-fold-inputs {Normative rule: what the node MUST supply to FOLD, §4}

  > "`prev_agg` — `agg(H-1)`, taken only from the aggregate store (§1b); empty for the base step. Specie genesis is height 0; the first fold is height `H==1`, whose `prev_agg` is empty (it folds onto the daemon's internal genesis), so there is no `agg(0)` and the node MUST NOT expect or store one. The node MUST NOT supply un-vetted bytes from any other source. `block_wire` — the 292-B header ‖ producer body for block `H`. `witness_bundle` — the Merkle multiproofs the fold consumes, extracted against `R_{H-1}` per §7. The node MUST ensure the bundle was extracted against the CoinState whose root equals block `H-1`'s committed `stateRoot` (§7b) before issuing the call."

- [ ] #foldprod-rc-handling-never-condemn {Normative rule: reply handling; halt only on rc>0; never condemn, §4}

  > "The node MUST handle the reply per §3: commit on `rc=0` (I5). On `rc<0` it branches on the typed reason (I4): a transient result is re-issued with identical inputs; a `BundleDecode` result is surfaced and re-encoded or version-reconciled (RECONCILE→ASSEMBLE, or STALLED), never re-issued unchanged and never halted. It halts only on `rc>0`, and never condemns a block (I6)."

- [ ] #foldprod-daemon-guarantees {Normative statement: daemon guarantees the node relies on, §4}

  > "(a) `FOLD` is a pure function of its arguments given the VK, so re-issue is safe and there is no cursor to manage; (b) the daemon verifies the supplied witness in-circuit and fails closed (`rc>0`) on a bundle that does not authenticate; (c) the daemon returns a typed reason identifying the failed weld, whose sign obeys §3 (decode/version/size = `rc<0`; root/π disagreement = `rc>0`), never collapsed to a single code. [...] For a block without a bridge operation, the daemon builds the identity bridge aggregate from the node-supplied registry/nullifier roots and its fixed sample proofs, and may memoize it by that root pair (prover spec §4)."

- [ ] #foldprod-coverage-never-verdict {Design rule: coverage is availability, never a verdict, §10}

  > "**Coverage is availability, never a verdict.** Follows CSM §3. A block is withheld for missing coverage, never condemned; coverage may go available→unavailable→available and the node MUST treat it as live state. **The witness bundle is the only interface.** Every cross-boundary behavior the node depends on — the fold call and the bundle format (pinned by its KAT), including the sequential intermediate-root registry and nullifier semantics (§7c), is stated here or in the prover spec. A conforming node MUST NOT rely on any other node↔daemon contract."

## Node spec — FOLD-PRODUCER-STATE-MACHINE.md (node/specs/, normative for the node): witness bundle and sequential bridge execution (§7, §9)

- [ ] #foldprod-witness-s-stream {Normative definition: state-SMT stream in class-padded AIR segment order, §7a}

  > "The bundle has two ordered streams, because the state tree and the bridge trees are touched by different op sets in different orders. [...] 1. **State-SMT (S) stream — class-padded AIR segment order.** One `R_{H-1}` path per AIR segment, in canonical segment order: coinbase insert, matured-coinbase inserts, transaction segments (including bridge segments), then inactive class padding. Segments without a state-tree operation carry an untouched-slot placeholder. The daemon's in-circuit state fold consumes this class-padded stream in this order and count. The coinbase-only class-128 base step has 1,023 entries, including 1 coinbase placeholder and 1,022 inactive padding entries."

- [ ] #foldprod-witness-bridge-stream {Normative definition: bridge reg/null stream in block_tx24 AIR order, §7a}

  > "2. **Bridge (reg/null) stream — `block_tx24` AIR-segment order.** The registry/nullifier multiproofs, ordered as the bridge AIR folds them (op-3/op-5 in tx order, then the trailing op-4 [...]). This is not `Apply` order: `Apply` does not contain op-3/op-5, so this stream is neither in `Apply` order nor 1:1 with the S stream. op-4 (release) appears in both streams: its S-insert in stream 1, its reg/null multiproof in stream 2."

- [ ] #foldprod-witness-only-prev-paths {Normative rule: bundle carries only R_{H-1} paths; circuit is sole R_H check, §7a}

  > "The bundle MUST carry only `R_{H-1}` authentication paths (the post-insertion `R_H`/`Q_H` paths are not sent; the daemon reconstructs them in-circuit from the `R_{H-1}` paths + the ops applied in each stream's canonical order [...]; the circuit is the sole `R_H` check, prover spec §6). v1 blocks MUST carry no registry/nullifier components (stream 2 is empty)."

- [ ] #foldprod-depths {Normative rule: STATE_DEPTH vs RING_DEPTH sizing, §7a}

  > "`STATE_DEPTH` = 30 — the state-SMT depth. [...] It is a compile constant, the same on mainnet and regtest. `RING_DEPTH` = 7 mainnet / 3 regtest — the coinbase-ring depth. Sets `RING_SLOTS = 2^RING_DEPTH` (128 / 8), the ring auth-path length (`siblings[RING_DEPTH]`), and the maturation lookup `h − RING_SLOTS`. This is the depth that differs by network. [...] A decoder MUST size the S-path from its compiled `STATE_DEPTH` (never from `RING_DEPTH`) and the ring path from `RING_DEPTH` (never 30)."

- [ ] #foldprod-maturation-preimage {Normative rule: maturation-preimage obligation, §7a}

  > "The coinbase-ring witness for block `h` MUST include slot `h % RING_SLOTS`'s maturing coinbase preimages `(amount, owner, salt)` — sourced from block `h − RING_SLOTS` (`RING_SLOTS = 2^ring_depth`, the coinbase maturity), which the node has in its block store. The daemon recomputes the commitment and welds it to `ring.leaf_old`, so no matured coin is minted."

- [ ] #foldprod-bundle-size {Normative rule: bundle size bound, §7a}

  > "Bundle size is `O(class-padded segments × depth)`, bounded by the block's capacity class and independent of total live-coin count, but it can be several MB: a ~100-byte tx input expands to a ~1.4 KB depth-30 path, so a full class-1024 block reaches `MAX_BUNDLE_SIZE ≈ 25 MB` (prover spec §5.1). The node emitter MUST produce bundles within `MAX_BUNDLE_SIZE`."

- [ ] #foldprod-pinned-snapshot {Normative rule: extract against R_{H-1}, never live tip; stale bundle, §7b}

  > "The pinned view MUST be `R_{H-1}`, and `H−1` is generally below the tip (coverage lags by up to `AGG_LAG`). A leveldb snapshot created now (`GetSnapshot()`) pins the KV state as of the live tip (`R_tip`); it does not reconstruct `R_{H-1}`. [...] A view of the live tip MUST NOT be used as `R_{H-1}`. [...] If the tip advanced such that the pinned view is no longer `R_{H-1}`, the node MUST emit `bundle_stale`, discard the set, and re-assemble against the current parent. It MUST NOT issue a `FOLD` on a stale bundle."

- [ ] #foldprod-sequential-bridge {Normative rule: sequential bridge execution within a block, §7c}

  > "A block's `K` bridge operations (`0 <= K <= MAX_BRIDGE_PROOFS = 32`) execute strictly in canonical block order: first the contiguous suffix of bridge transactions (`rule:bridgeposition`: `BRIDGE_LOCK` and `BRIDGE_REGISTER` in transaction order), then op-4 releases in batch and item order. Starting from `(R_0, N_0) = (registryRoot_{H-1}, nullifierRoot_{H-1})`, operation `i` authenticates against the roots `(R_i, N_i)` left by operation `i - 1` and produces `(R_{i+1}, N_{i+1})`, with `(R_K, N_K) = (registryRoot_H, nullifierRoot_H)`. A registration or lock earlier in the block can therefore fund a later lock or release in the same block, and two releases in one block with the same nullifier conflict on `N_i`."

- [ ] #foldprod-native-fold-same-transition {Normative rule: three divergences that would split native connect and fold, §7c}

  > "**Native connect and the fold execute the same transition.** Three divergences would split them: 1. **Native connect validates against the running state.** `BridgeState::ApplyBlock` MUST validate and apply each bridge operation in canonical block order against the running registry and nullifier state. Validating releases against the block's starting state while the bridge-block AIR executes sequentially would reject blocks the fold accepts [...]. 2. **The node witness emitter emits intermediate-root paths.** For `K >= 2` the emitter MUST step a working registry and nullifier view operation by operation and authenticate witness `i` against `(R_i, N_i)`, never against `(R_0, N_0)`. Paths against the starting roots make a valid multi-operation block unprovable, which stalls aggregate production. 3. **Canonical order and suffix.** Native connect and the emitter MUST both enforce `rule:bridgeposition` and apply bridge transactions in transaction order before releases in batch and item order. Any other order changes `(R_i, N_i)`, `executionRoot` and `bridgeOpDigest`, and native and fold disagree."

- [ ] #foldprod-version-tag-depths {Normative rule: bundle version tag carries both depths; skew is clean reject, §7c}

  > "The version tag MUST carry both `state_depth` and `ring_depth` (§7a). [...] a regtest ring-depth-3 bundle MUST NOT parse against a mainnet ring-depth-7 core. `STATE_DEPTH` is 30 on both networks, but the tag MUST still carry it so a decoder bounds-checks its S-path reads against its own compiled `STATE_DEPTH`; this also catches a build mismatch. A version or depth skew in either depth MUST be a clean reject (`BundleDecode`, `rc<0`), never a mis-parse."

- [ ] #foldprod-bridge-flag-encoding {Normative rule: bridge_flag encoding/decoding, §7d}

  > "Emitters MUST emit: `bridge_flag = 0` when `K = 0` (no bridge operations); `bridge_flag = 1 ‖ op_tag ‖ witness` when `K = 1`; `bridge_flag = 2 ‖ count(u8) ‖ count × (op_tag ‖ witness)` when `K` is 2 to `MAX_BRIDGE_PROOFS` (32), each witness authenticated against its entering roots `(R_i, N_i)`. Decoders MUST match `bundle.rs`: `bridge_flag = 0` gives no items and `bridge_flag = 1` one item; `bridge_flag = 2` gives `count` items for `count` from 2 to 32; `count` of 0, 1 or more than 32 is `CountExceedsBound`. One operation is always `bridge_flag = 1`, so every bundle has exactly one encoding; any other flag is `BadFlag`. [...] the node MUST validate both depth tags, reject noncanonical `Word12` limbs, bound counts before allocation and reject trailing bytes."

- [ ] #foldprod-conformance-sequential-bridge {Conformance requirement: sequential bridge execution pinning test, §9}

  > "§7c (sequential bridge execution) | (a) A block where a `LOCK` funds a `RELEASE` in the same block (zero prior reserve), and a `[REGISTER, LOCK, LOCK]` block, are valid and provable when the emitter supplies intermediate-root `(R_i, N_i)` paths (`bridge_flag = 2`). (b) For that valid block, a bundle with paths against `(R_0, N_0)` fails to prove but native acceptance stands and the block is never condemned; regenerating the bundle against `(R_i, N_i)` lets the same block prove and fold. (c) A body that breaks `rule:bridgeposition` order (a `v1` transaction after a `v2`/`v3` bridge transaction) is invalid: rejected at connect and unprovable."

## Node spec — PROOF-HANDLING-SPEC.md (node/specs/, policy layer)

- [ ] #prooffhandling-gate {Normative rule: coverage gate and genesis ramp, §1}

  > "**Gate.** A block `B` at height `N` on branch `X` connects iff `coverage(X) ≥ N − AGG_LAG`. [...] Base case (genesis ramp). The gate passes unconditionally when `N ≤ AGG_LAG`: the required height is clamped at `0`, and genesis needs no proof because it is the anchor every aggregate binds to. Without this clause no block could connect before the first aggregate exists, and no aggregate can be folded without connected blocks. [...] Implementations MUST short-circuit before computing the floor, so the floor is `≥ 1` wherever the coverage comparison runs and `none` never satisfies the gate against a non-positive bound."

- [ ] #prooffhandling-scope-policy-layer {Scope statement: aggregate handling is policy, not consensus-committed, preamble}

  > "Scope: how Rule-aggproof aggregates move between nodes and gate block connection. The proof system itself — fold circuit, capacity classes, VK pinning — is out of scope. Proof handling stays at the policy layer rather than being consensus-committed (see §D6)."

- [ ] #prooffhandling-ivc-model {Definition: aggregate attests genesis-anchored chain 0..k; single retained aggregate, §1}

  > "The fold is IVC: `agg(k)` attests the genesis-anchored chain `0..k`, so a newer aggregate on a branch subsumes every older one on it. A node retains exactly one aggregate: `agg_active`, the newest verified aggregate on its active chain. `cursor` is its height, or `none` if none is held. `none` compares below any height."

## Node spec — NODE-ORCHESTRATION.md (node/specs/)

- [ ] #orch-submit-height-from-parent {Normative rule: height derived from block's own parent, §4 step 3}

  > "Derive the block's height as parent height + 1. Height MUST be taken from the block's own parent, never from the active tip: a competing-fork block arriving during a reorg does not extend the tip, and a tip-relative height would mis-derive its effects and wrongly reject the heavier chain."

- [ ] #orch-submit-recompute-bindings {Normative rule: recompute header↔body/state bindings before acceptance, §4 step 4}

  > "Recompute the header↔body/state bindings from the block's own parent and height, before acceptance, and reject a mismatch as consensus-invalid (the sender's fault): `payloadRoot` from the body (`src/tx` body codec; conformance `producer_body_kats.json`); and the state transition — `stateRoot`, `ringRoot`, `executionRoot`, and `bridgeRoot` — from the decoded body over (parent, height). These are the node's CheckBlock-equivalent gate, recomputed at the one point where both the parsed header and the full body are in hand."

- [ ] #orch-submit-outcomes {Normative rule: pending payload and outcome classification, §4 steps 5-7}

  > "Register the block's `(body, effects)` as the pending payload keyed by block hash, so the commit that follows persists exactly the bytes whose roots were just verified. [...] Classify the outcome by the resulting state, not by a boolean: `SYSTEM_ERROR` — a local node fault (engine poison / I/O). Never a peer penalty. `INVALID` — consensus-invalid (header rejected, or the block marked failed by a bad signature/value/state mismatch). The sender's fault. `ORPHAN` — parent unknown (step 2). `CONNECTED` — accepted [...]."

## Node spec — CSM-STATE-MACHINE.md (node/specs/): verdict polarity, admission and authority (§1, §3, §4, §8)

- [ ] #csm-valid-scripts-meaning {Definition: BLOCK_VALID_SCRIPTS level, §1a table}

  > "`BLOCK_VALID_SCRIPTS` | fully connected at least once: passed value, signatures, and `apply()==header.stateRoot`" [...] "The validity ladder is exactly `UNKNOWN → TREE → SCRIPTS`; no other level is stamped."

- [ ] #csm-admission-roots-verdict {Normative rule: parent-relative root admission at selection, §1c}

  > "**Parent-relative root admission.** Because every insertion door, bypasses included, funnels into `FindMostWorkCandidate`, the block's parent-relative consensus roots (`executionRoot`, `ringRoot`, `baseFee`) are verified there too, at selection, before the block is ever chosen: a lazy per-block verdict `{MATCH, TORN, LIE, DEFER}` [...] It re-derives those three roots from the block's body and its authenticated ancestry (`DeriveV9Transition` + `RequiredBaseFee`) and compares them to the header without committing. It does not check `stateRoot`, which needs the parent coin-state positioned at the parent, i.e. connect. Selection MUST NOT select any block whose verdict is not MATCH (it can never connect as-is) [...]"

- [ ] #csm-admission-lie-dropped-not-condemned {Normative rule: non-MATCH (incl. LIE) is dropped, never condemned, §1c}

  > "The drop polarity is the same as the connect-time park (§4): a non-MATCH block is dropped from selection, never condemned (`BLOCK_FAILED_VALID`) from the verdict. The four verdicts: MATCH = the three roots re-derive to the header (eligible; memoized); LIE = `payloadRoot` matches and every consumed ancestor body authenticates, yet a PoW-committed root misses (a lying header, still only dropped); TORN = this block's stored body does not reproduce its own header (a wrong or torn local body); DEFER = an ancestor body the derivation needs is not usable yet. The TORN-vs-LIE split rests on authenticated ancestry: the verdict re-checks each maturity-window ancestor body's `payloadRoot` against its own header [...]"

- [ ] #csm-polarity-block-invalid {Normative rule: block-invalid polarity and what counts, §3}

  > "1. **Block-invalid.** The block is invalid to every node (bad structure, signature, value rule, tx-expiry, bridge root, or a state-root mismatch with the local state proven sound). The CSM MUST mark the block and its subtree `BLOCK_FAILED_VALID`, and MUST punish the originating peer where one exists (the P2P receive path)."

- [ ] #csm-release-verify-unavailable {Normative rule: release verifier unavailable halts; no unbacked mint, §4}

  > "`RELEASE_VERIFY_UNAVAILABLE` is always `ENGINE_POISONED` (halt): the node does not skip-and-connect an unbacked mint, and there is no runtime degrade path; a release-required network with no verifier halts for the operator to fix the verifier or registry."

- [ ] #csm-derivecheckedeffects-order {Descriptive statement: DeriveCheckedEffects re-check order and stateRoot check site, §4}

  > "`DeriveCheckedEffects` re-checks this block's `payloadRoot` first, then `ringRoot`/`execRoot`, then `baseFee`, but does not re-check the parent's or the ancestors' `payloadRoot`. [...] The selection-time admission verdict re-derives `execRoot`/`ringRoot`/`baseFee` and drops a non-MATCH block before it is chosen, so in the common case a lying or torn block never reaches `ConnectTip`. The reconstruct check remains the backstop, for a body that rots between the MATCH verdict and connect, and because it is the sole site of the `stateRoot` check."

- [ ] #csm-one-authority-per-verdict {Design rule: one authority per verdict, §8}

  > "Each disposition verdict — connectability, coverage, prover result, condemn-versus-park — MUST have a single authority. An implementation MUST NOT decide the same verdict independently in more than one place: divergent copies of a decision rule will drift. New behavior MUST extend the existing authority for a verdict rather than introduce a second. ⚠ Not enforced by a test or CI gate."

- [ ] #csm-admission-default-match {Descriptive statement: admission verdict chain defaults to MATCH when unwired, §8}

  > "`ChainstateManager::AdmissionVerdictFor` — memoizer: cache hit → MATCH, no sink → MATCH, else delegate. `CoinStateCommitSink::VerifyRootsForAdmission` — forwarder: calls the admission verifier; unwired → MATCH. `NodeContext::VerifyBlockRootsForAdmission` — the classifier, the only site deriving a verdict from facts. `state_commit_sink.hpp`'s virtual default — returns MATCH."

## Node spec — CSM-STATE-MACHINE.md (node/specs/): invariants and commit protocol (§5, §7)

- [ ] #csm-commit-c3-rooteq {Normative rule: commit protocol, apply and RootEq against header.stateRoot, §7}

  > "C3  apply the transition → computed root + the mutation journal; require RootEq(computed, header.stateRoot)" [...] "The index entry's persisted status MUST reflect `BLOCK_VALID_SCRIPTS`, and MUST become durable only at C5, so that any entry that reaches durable storage has passed every gate through C3 [...]"

## Node spec — BRIDGE-IN-RELAYER.md (node/specs/, normative for relay, connect and witness-emitter boundaries)

- [ ] #relayer-consensus-boundary {Scope statement: document normative for its parts; consensus spec wins on validity, preamble}

  > "**Scope:** release-batch relay between peers, release-mempool admission and anti-DoS policy, the node's connect and witness-emitter boundaries, mempool ranking, miner template assembly, the RPC surface, and the permissionless relayer daemon (`relayer/`). This document is normative for those parts. **Consensus boundary:** protocol validity, block-body wire encodings, fee formulas and proof bindings are defined in [the consensus specification]. [...] Where this document and the consensus specification disagree on a validity rule, the consensus specification wins."

- [ ] #relayer-abi-rc-polarity {Normative table: C-ABI release rc polarity, relay vs block connect, §4.3}

  > "| `0` (`Foldable`) | Valid proof, VK commit, 57 PIs, `D_release`, and bounds | [...] | Pass release proof check | `5` (`PiUnbound`) | PI mismatch (includes live-anchor mismatch when an honest peer is on a different tip) | **Tip-dependent reject** [...] | **Condemn block as consensus-invalid** (anchor is fixed for that block) | `7` (`BelowFloor`) | Height/era-dependent dust floor (`gross - release_fee(h) < FLOOR`) | **Tip-dependent reject** [...] | **Condemn block as consensus-invalid** (height `h` is fixed for that block) | `3` (`ParamMismatch`) | Param-word / `chain_id` / registered-record mismatch | [...] | **Condemn block as consensus-invalid** | `1, 4, 6, 9` | Tip-independent structural / cryptographic fault (`Malformed`, `ProofOrVkRejected`, `AmountRange`, `AmountLimitExceeded`) | [...] | **Condemn block as consensus-invalid** | `< 0` (`-1`, `-2`, `-3` caught panic, `-100` `RELEASE_VERIFIER_UNAVAILABLE`) | **Local verifier / ABI fault** (our bug or missing/unavailable verifier) | Reject locally **without** peer penalty and **without** caching | Return **`CommitResult::RELEASE_VERIFY_UNAVAILABLE`** — MUST NOT condemn block as consensus-invalid |"

- [ ] #relayer-connect-step-a-b {Normative pipeline: connect Steps A and B (structure pre-screen, sequential ledger value gate), §6.1}

  > "Under the single whole-block `BridgeUnwindGuard`, which calls `m_bridge->RevertTo(bridge_mark)` on any return that does not commit: **Step A — Structure, bridge-op ceiling, expiry, suffix, ramp, and v3 envelope pre-screen:** `DeserializeBlockBody` (`Σ b_cnt == n_releases <= 32`, `m <= 4`), combined bridge-op cap `CountBridgeOps(bb) <= MAX_BRIDGE_PROOFS (32)` (`n_v2 + n_v3 + n_rel <= 32`), `NoTxAfterBridgeOp` (`rule:bridgeposition`), expiry check, `height <= AGG_LAG` release reject, and `CheckRegistrationEnvelope` on every v3 tx. **Step B — Sequential ledger value gate** [...] As `validate_block` iterates `txs` strictly in block order, maintain a local `block_registered` set: valid v3 txs add `tx.chain_id` (rejecting duplicates against parent `registry` or `block_registered`), and v2 locks check `parent_registry.contains(tx.chain_id) || block_registered.count(tx.chain_id)`. Result: `[REGISTER(C), LOCK(C)]` passes, while `[LOCK(C), REGISTER(C)]` fails `BridgeLockUnregisteredChain` (ordinal 26)."

- [ ] #relayer-connect-step-c {Normative pipeline: Step C unified sequential bridge connect, release verify inside ApplyBlock, §6.1}

  > "Release verification runs inside `ApplyBlock`: there is no separate verification pass and no pre-block snapshot. [...] For each batch witness [...] (at `height > AGG_LAG`): Validate all `b_cnt_r` releases share `cid`. **Distinguish unregistered chain vs. missing local registration metadata:** check `IsRegistered(cid)` FIRST. If `!IsRegistered(cid)` ⇒ genuine consensus reject `ApplyError::NotRegistered` (`VALUE_FAIL`). If `IsRegistered(cid)` is `true`, look up live `RegWordsFor(cid)` and `AnchorFor(cid)` [...]; if either is missing despite `IsRegistered(cid) == true`, return **`ApplyError::LocalStateMissing` → `CommitResult::RELEASE_VERIFY_UNAVAILABLE`** (a local state fault, which never condemns a valid block). [...] If `verifier` is installed: call `specie_accept_batch_release_stateless` on the actual placed 156-byte records (`rc < 0` ⇒ `ApplyError::VerifierUnavailable` → `CommitResult::RELEASE_VERIFY_UNAVAILABLE` on required-verify net; `rc > 0` ⇒ consensus reject `BadReleaseProof`). If `!verifier && require_verify` ⇒ `VerifierUnavailable`. Validate each release's `CheckRelease(height, gross)`, debit `m_registry` sequentially (`balance[cid] >= gross`), and insert `(cid, nf)` into `m_nullifier` sequentially (enforcing intra-block nullifier uniqueness). 3. Compute `m_bridge->BridgeRoot(bd)` and require equality with `expected_bridge_root48`."

- [ ] #relayer-fee-wire-rules {Normative rules: lock change floor, release net/fee, op-4 leaf, coinbase total, block_load counts releases, §6.1 item 3}

  > "A `BRIDGE_LOCK` (`txVersion = 2`) requires `change >= FLOOR (21_000)`. Releases: the wire release record carries `u64 gross <= MAX_RELEASE_AMOUNT`; derive `release_fee(gross, h)` and `net = gross - release_fee(gross, h) >= FLOOR`; op-4 execution leaf (`exec_root.hpp`) carries `[4, tx_index, idx_lo, idx_hi, gross_lo, gross_hi, 0^6]`; coinbase total `emission(h) + Σ sec_fee + Σ release_fee` supports up to `MAXCB * A_MAX` split across `1..=MAXCB` outputs. Body format: `DeserializeBlockBody` (`transaction.cpp`) parses `1..=MAX_RELEASE_BATCHES (4)` `WireBatchWitness` records whose `Σ b_cnt == n_releases` (`<= 32`); `ComputePayloadRoot` (`payload_root.cpp`) hashes `encode(WireBatchWitness)` for each release covered by that batch [...]. `block_load` counts `n_releases`, as `state_machine.rs` does."

- [ ] #relayer-why-verify-in-applyblock {Design note: release verification inside ApplyBlock keeps node in step with BridgeBlock24Air, §10}

  > "**Why release verification runs inside `BridgeState::ApplyBlock`:** A single block can contain `[REGISTER(C), LOCK(C), RELEASE(C)]`. Running the release verifier inside `ApplyBlock` (after applying `bb.txs` to `m_registry` + `m_reg_words`, under the single existing `BridgeUnwindGuard`) keeps the node in step with `BridgeBlock24Air` with atomic whole-block rollback."

- [ ] #relayer-registrant-translator-vk {Design note: real spend layers bring their own registered translator VKs; mock attestor isolated, §10}

  > "**Why `ChainProofBackend` isolates `BatchBurnAttestAir`:** `BatchBurnAttestAir` (`wrap_real_batch_burn_cached`) is an envelope attestor without source-chain consensus verification. Real spend layers bring their own registered translator VKs (`P_3`); isolating the mock prover behind `MockChainBackend` keeps the mock out of the production path."

- [ ] #relayer-tip-dependent-rationale {Design note: PiUnbound and BelowFloor tip-scoped on relay, strictly condemned at connect, §10}

  > "Under current static-anchor consensus rules (`rule:staticanchor`), a registered `chain_id` fixes its anchor for its lifetime (a reorg can remove a registration rather than swap its anchor), while `BelowFloor` depends on `release_fee(h)` across halving boundaries. Treating `rc == 5` as a conservative tip-scoped relay reject with no peer penalty avoids false blacklisting on tip/registration races and stays future-proof when anchor advancement activates, while block connect strictly condemns both against the block's authenticated parent/height."

## Prover spec — Fold prover interface (prover/fold/docs/fold-prover-interface.md): fold call, state location and bridge pre-checks (§1-§4)

- [ ] #foldif-call-stateless {Definition: fold call, statelessness, rc sign, §1}

  > "`fold(VK; prev_agg, block_wire, witness_bundle) -> agg(H) or a failure reason`. `VK`: the baked fold circuit and its constants. It does not depend on the chain and is the only state the prover keeps (§7). `prev_agg`: the aggregate at height H−1, at most `MAX_AGG_SIZE` (512 KiB). [...] It is absent for the first block. [...] The return code is signed: `0` means the aggregate is valid and the node commits it, `rc < 0` means retry, `rc > 0` means stop producing (§6.1). [...] The current version is `FOLD_PROTOCOL_VERSION = 3`."

- [ ] #foldif-core-adapter {Design statement: core vs adapter; adapter not used in production, §2}

  > "**The core**, `FoldCore` in `prover/fold/specie-fold/src/fold_core.rs`, implements the call in §1 and is the only code that touches the circuit. It holds only VK-side data. **The adapter**, `FoldProver` in `prover/fold/specie-fold/src/prove.rs`, holds the state trees, builds a bundle from each block and passes it to the core. Tests, benchmarks and single-machine development use it. Production does not. The adapter cannot produce a different result from the node path, because it runs the same core against the same VK, and a bundle it builds wrongly fails to prove."

- [ ] #foldif-proof-bytes-nondeterministic {Statement: proof bytes not reproducible; compare PIs, §2}

  > "Proof bytes are not reproducible. The FRI proof-of-work search runs in parallel and returns whichever valid nonce a thread finds first. Every such nonce verifies, so two runs on identical inputs give different bytes with the same public inputs. Consensus depends on the public inputs and on verification under the shared VK, so tests that compare two paths compare `public_inputs` and verification, never bytes."

- [ ] #foldif-state-location {Definition: core-held vs bundle-supplied state; header claims not in bundle, §3}

  > "The core holds only data derived from the bake: `cyc` [...], `tgts` [...], `class_sample_proofs` filler proofs for the block-size classes not used by a block; `work_proofs` proof-of-work target wraps, cached by `nBits`; `lock_sample`, `rel_sample`, `reg_sample` sample proofs for the three bridge operation wraps; `reg_genesis`, `null_genesis` genesis registry and nullifier roots; `burn_common` the fixed burn-envelope circuit data. [...] The height comes from the block. The new state root and ring root are the header's claims and are not in the bundle (§6)."

- [ ] #foldif-bridge-one-op {Prover-spec statement: at most one bridge operation per block (conflicts with spec MAX_BRIDGE_PROOFS = 32), §4}

  > "The fold verifies a bridge aggregate on every block. A block may contain at most one bridge operation (`MAX_BRIDGE_PROOFS = 1`). The producer refuses a block with more, and the circuit cannot prove one, because the aggregate's operation digest must equal the block's and a single-operation aggregate cannot match a digest of two operations. Block with a bridge operation: the core builds the aggregate from the bridge witness in the bundle (§5.3.1). Block without one: the core uses an identity aggregate that leaves the registry and nullifier roots unchanged. It depends on those roots, so the core caches it by the pair (`identity_agg_for`)."

- [ ] #foldif-bridgeroot-precheck {Normative statement: header bridgeRoot pre-check, §4}

  > "Before proving, the core checks that the header's `bridgeRoot` equals the root derived from the aggregate's output registry and nullifier roots and the block's operation digest. A mismatch, for example a header carrying bridge state from an abandoned fork, fails as `HeaderCanonUnmet` rather than inside the circuit."

## Prover spec — Fold prover interface (prover/fold/docs/fold-prover-interface.md): witness bundle (§5)

- [ ] #foldif-bundle-order {Normative definition: S-entry order matches proof segments, §5}

  > "**Order.** The state-tree entries match the block's proof segments one to one, in the order the block is applied: `CoinbaseInsert`, then `MaturedCoinbaseInsert`, then the transaction segments (input deletes, output inserts, bridge segments), then class padding. Every segment carries a path, including coinbase, bridge and padding segments, not only those that touch a coin."

- [ ] #foldif-parent-root-paths {Normative definition: two folds, only parent-root siblings sent, §5}

  > "**Which root the paths prove against.** The block circuit runs two folds over these segments: one proves each spent leaf is in the parent root R(H−1), the other computes the new root R′ from the parent root. The second needs the tree as it changes during the block, so its siblings differ from the parent's wherever two operations share a path prefix. Only the parent-root siblings are sent; the prover rebuilds the changing ones by replaying the block's operations on a scratch tree."

- [ ] #foldif-regnull-prev-roots {Prover-spec statement: registry/nullifier paths against previous block roots; no same-block funding (conflicts with spec rule:transition and FOLD-PRODUCER §7c), §5}

  > "**Registry and nullifier roots.** Registry and nullifier paths prove against the roots of the previous block, `registryRoot` and `nullifierRoot` at H−1, never against a root partway through the block. A later bridge operation in a block therefore does not see an earlier one's update: a lock cannot fund a release in the same block. With one bridge operation per block this follows automatically; the format fixes it as the rule."

- [ ] #foldif-size-bound {Definition: MAX_BUNDLE_SIZE derivation (uses TOP_SIG_CLASS 1024), §5.1}

  > "`PATH_BYTES = STATE_DEPTH · W12_BYTES = 30 · 48 = 1440`; `LEAF_PREIMAGE = 2 · W12_BYTES + 8 = 104`; `MAX_SEGS = 8 · TOP_SIG_CLASS − 1 = 8 · 1024 − 1 = 8191`; `RING_PATH_BYTES = RING_DEPTH_MAX · W12_BYTES = 7 · 48 = 336`; `MAX_BUNDLE_SIZE = fixed fields + 2 · MAX_SEGS · (PATH_BYTES + LEAF_PREIMAGE) + RING_PATH_BYTES + W12_BYTES + MAX_MATURED · LEAF_PREIMAGE + STREAM2_MAX_BYTES (one bridge operation (6102)) + margin`. `MAX_MATURED` is 256."

- [ ] #foldif-wire-envelope-body {Normative wire format: bundle envelope and body, §5.3}

  > "Integers are little-endian. `Word12` is twelve `u32` values (48 bytes); a decoder rejects a value `≥ p` (`p = 0x7F000001`) as `BundleDecode` rather than reducing it. No list has a length prefix unless shown, and there is no height field. Envelope, 7 bytes: MAGIC(4) = \"SWBN\"; VERSION(1) = 1; state_depth(1) must equal STATE_DEPTH (30); ring_depth(1) must equal the network's ring depth (7 mainnet, 3 regtest). Body: n_s(u32) ‖ n_s × S_entry; ring_slot; n_matured(u32) ‖ n_matured × CoinbasePreimage; bridge_flag(u8); [op_tag(u8) ‖ bridge witness] when bridge_flag = 1; [count(u8) ‖ count × (op_tag(u8) ‖ bridge witness)] when bridge_flag = 2. `S_entry = index(u64) ‖ leaf(Word12) ‖ siblings[state_depth] × Word12`; `ring_slot = index(u32) ‖ leaf_old(Word12) ‖ siblings[ring_depth] × Word12`; `CoinbasePreimage = amount(u64) ‖ owner(Word12) ‖ salt(Word12)`."

- [ ] #foldif-wire-field-rules {Normative rules: bundle field constraints and decode failures, §5.3}

  > "`n_s ≤ MAX_SEGS`, checked before any allocation. `S_entry.leaf` is the leaf in R(H−1): the empty slot for an insert, the spent commitment for a delete. Its siblings are the parent-root siblings (§5). `ring_slot` is present in every bundle, including one with `n_s = 0`. Its `index` must equal `h % RING_SLOTS`. `n_matured ≤ 256`; it is 0 below height `RING_SLOTS`. `bridge_flag` is 0, 1 or 2. [...] with 2 a `count` from 2 to `MAX_BRIDGE_PROOFS` (32) and that many tagged witnesses follow, in block order. [...] Decoding fails, always with `rc < 0`, on: a length over `MAX_BUNDLE_SIZE` (`TooLarge`), a wrong magic, version or depth (`StateDepthMismatch`, `RingDepthMismatch`), a flag other than 0, 1 or 2 (`BadFlag`), a flag-2 count outside 2 to 32 (`CountExceedsBound`), a tag other than 0, 1 or 2 (`BadBridgeTag`), a non-canonical `Word12`, or bytes left after the end (`TrailingBytes`)."

- [ ] #foldif-bridge-witness-records {Normative definition: bridge witness records and splice semantics, §5.3.1}

  > "`op_tag` is 0 for a lock, 1 for a registration and 2 for a release. [...] `RegEntry` `chain_id(Word12)`, `anchor_state(Word12)`, `mono(u32)`, `balance(u64)`, `next_index(u64)`, `next_value(Word12)` 164; `RegPath` `index(u64)`, `RegEntry`, `siblings[30]`; `NullPath` `low_index(u64)`, `low_key(Word12)`, `low_next_value(Word12)`, `low_next_index(u64)`, `siblings[30]`; `SlotOpening` `leaf(Word12)`, `siblings[30]`; `RegSplice` `low(RegPath)`, `new_index(u64)`, `new_siblings[30]`, `prev(SlotOpening)`; `NullSplice` [...]. A lock carries a `RegPath`, a registration a `RegSplice`, and a release a `RegPath` followed by a `NullSplice`. [...] The `low` path proves the predecessor entry against the entering registry or nullifier root, R0. In a splice, `new_siblings` proves the empty `new_index` slot against R1, the root after the predecessor's next pointer changes, and `prev` opens slot `new_index − 1` against the same R1. The new registry entry and nullifier key are derived from the block, not sent."

## Prover spec — Fold prover interface (prover/fold/docs/fold-prover-interface.md): trust boundary, failure codes and verifier profile (§6-§8)

- [ ] #foldif-trust-boundary {Normative statement: trust boundary ties that must not be removed, §6}

  > "A wrong bundle cannot prove a false block; at worst the block fails to prove. The bundle supplies witnesses, and the circuit ties them to consensus values: The block circuit computes the parent state root from the supplied paths as a public input, and the fold requires it to equal the root committed in `prev_agg`. The aggregate's entering registry and nullifier roots are tied to the running roots inside the circuit and so, through `prev_agg`, to the chain. The new state root and ring root are the header's claims. The circuit computes them from the parent roots and the block's operations in order, and requires them to match. The bundle does not contain them, and the core does not apply the block natively. These ties must not be removed."

- [ ] #foldif-native-prechecks {Normative table: core native pre-checks before proving, §6}

  > "parent state root | the root rebuilt from a bundle path against the root in `prev_agg` | `SRootMismatch`; registry and nullifier | on a block without a bridge operation, the identity aggregate's roots against those in `prev_agg` | `StaleRegNull`; ring | the new ring root computed from the slot against the header | `StateRootUnreachable`; release (`screen::accept_release_stateless`) | release proof, its public inputs, registered parameters, balance, anchor, nullifier | `StateRootUnreachable`; header | proof-of-work, previous block and ring links, `bridgeRoot` | `HeaderCanonUnmet`; block trace | the witness trace against the block constraints | `BlockTraceUnsatisfiable`. The release check reads balances, anchors and nullifiers from the bundle. That is safe because the circuit separately ties those values to `prev_agg`."

- [ ] #foldif-failure-code-sign {Normative rule: failure code sign discipline, §6.1}

  > "The sign tells the node what to do: a negative code is its own error to fix, a positive one is a disagreement that sending the same inputs again cannot fix. [...] −10 `BundleDecode`; −11 `ProveFailedTransient` reserved [...]; 10 `SRootMismatch` the parent state root differs from `prev_agg`; 11 `StaleRegNull`; 13 `StateRootUnreachable` the header's claimed roots cannot be reached, or the release check failed; 14 `BindingFailed`; 15 `ProveFailedDeterministic`; 16 `HeaderCanonUnmet`; 17 `BlockTraceUnsatisfiable`; 18 `BlockWrapOodMismatch`. A decode error must never take a positive code: the node treats any positive code after its own pre-send checks as a consensus fault, so a fixable encoding mistake would stop production. A root disagreement must never take a negative code, or the node would retry a real fork forever."

- [ ] #foldif-cyclic-vk-pin {Normative rule: consumers must pin fold VK natively, §6.2}

  > "The fold is a cyclic proof: it verifies its previous step against verifier data carried in its own public inputs, which is a witness, not a constant. That is sound because every consumer checks this data natively against the pinned fold VK before trusting the proof (`check_cyclic_proof_verifier_data`, in `specie_verify_aggregate` and in the core). A circuit that verified a fold proof without that native check would accept any cyclic circuit of the same shape."

- [ ] #foldif-designated-profile {Definition: designated verifier profile parameters (VK-relevant), §8}

  > "The baked circuit implements one pinned parameter set (rung 1). Every quantity below is part of the verification key; changing any of them changes the VK and requires a rebake plus a pin update. [...] Inner block circuit 2^18 rows; Block wrapper circuits at most 2^19 rows (enforced at build); Aggregate fold circuit 2^17 rows, 587 public inputs; Release batch wrapper 2^15 rows, 49 statement and 57 wrapper public inputs; Capacity classes (signatures per block) 128, 256, 512."

## Prover docs — Bridge gate outcomes (prover/docs/gate-outcomes.md, informative)

- [ ] #gateout-wrap-release-outcomes {Outcome table: native wrapped-release verification rejections, §`vk::verify_and_apply_wrap_release`}

  > "The verifier commitment, contract and anchor come from the chain's registration record. | `WrapReleaseError::BadProofOrVk` | the attacker's own verifier key, or a bad proof, against the registered commitment | reserve and nullifiers unchanged | `WrapReleaseError::PiUnbound` | verified proof fields differ from the release effect | unchanged | `WrapReleaseError::BelowFee` | `amount < F_FEE + FLOOR` | unchanged | `WrapReleaseError::Apply` | unbacked release, or replay at apply | unchanged (atomic) | `WrapReleaseError::Unregistered` | release for a chain with no record | unchanged | `WrapReleaseError::AmountRange` | `amount ≥ 2^32` | unchanged | `WrapReleaseError::AmountLimitExceeded` | gross release `amount > MAX_RELEASE_AMOUNT` | tree, nullifiers and reserve unchanged |"

- [ ] #gateout-apply-releases-atomic {Outcome table: apply_releases_12 rejections revert, no minimum pool, §`bridge_release::apply_releases_12`}

  > "A rejection reverts registry and nullifier changes. | `ReleaseError::NotRegistered` | release on an unregistered chain | registry and nullifier roots unchanged | `ReleaseError::InactivePool` | reserved: there is no minimum pool balance | never returned | `ReleaseError::ReserveUnderflow` | gross debit `> reserve` | roots and balance unchanged | `ReleaseError::ReplayedNullifier` | reuse of a spent nullifier | roots and balance unchanged, no partial debit |"

- [ ] #gateout-register-reference-only {Scope statement: Rust registration gate is reference only, §`bridge_register::apply_registrations_12`}

  > "This reference implementation backs the tests and conformance vectors. Production acceptance is decided by the node and the circuit. | `RegisterError::EnvelopeViolation` | unsupported envelope version | root unchanged (atomic) | `RegisterError::Duplicate` | an existing `chain_id` | root unchanged | `RegisterError::FeeInsufficient` | `fee_burned < REGISTRATION_FEE` | root unchanged |"

- [ ] #gateout-registry-errors {Outcome table: registry_w24 errors incl. monotone advance and capacity, §`registry_w24::Registry`}

  > "| `RegistryError::DuplicateRegistration` | duplicate registration | root unchanged | `RegistryError::ReserveUnderflow` | debit `> balance` | balance unchanged | `RegistryError::NotRegistered` | credit, debit or advance on an unregistered chain | unchanged | `RegistryError::NonMonotone` | advance with a non-increasing counter | unchanged | `RegistryError::RegistryFull` | registration beyond the `2^DEPTH` capacity | root unchanged (rejected before insertion) |"

- [ ] #gateout-producer-net-plus-ffee {Descriptive statement: producer/parser release debit stated as net + F_FEE, §Producer and body parser}

  > "These stop before a block proof is produced. A release debits the reserve by the coin's net amount plus the release fee `F_FEE`. | Replayed nullifier | producer returns `None` | Unbacked release (`net + F_FEE > reserve`) | producer returns `None` | Release without a burn witness | body parser returns `None` | Release with `net < FLOOR` | fold range check |" (contrast #def-release-fee and #rule-bridgein-4-reserve: gross debit with height-dependent ad valorem fee)

- [ ] #gateout-burn-release-bindings {Binding table: wrap_composed_release_bridged ties verified burn to release, §Burn and release bindings}

  > "`wrap_composed_release_bridged` ties the verified burn to the release. [...] | Witnessed verifier commitment = registered commitment | an unregistered verifier could authorize a release | Registered parameters derive the burn proof's chain ID | the burn proof could use another chain's parameters | Burn chain ID = debited reserve's chain ID | a burn on one chain could debit another chain's reserve | Burn destination = released coin's destination | a release could pay someone else | Burn nullifier = release nullifier | one burn could back several releases | Burn amount = gross reserve debit | a release could debit a different amount | Burn anchor = registered anchor | a release could use a stale anchor | Burn contract = registered burn contract | a release could use another contract | [...] The fold release path derives the chain ID from the registered parameter words through `chain_id_fold24`."

## Prover docs — Vendored Plonky3 modification record (prover/validity/vendor/PLONKY3-MODIFICATIONS.md, informative)

- [ ] #p3mod-preprocessed-commitment-pin {Modification #1: pin the preprocessed commitment in native verify, `p3-uni-stark/src/verifier.rs`}

  > "automatic preprocessing dropped the preprocessed-VK commitment, so a rogue prover could ship an arbitrary preprocessed table (the op-structure selectors: sc0/sc1, SCB coinbase, SREL bridge-release, STX2/slock/sreg, the coinbase-salt column, expiry-lane selectors) with a matching commitment and openings, and this verifier, which checked only the width, would accept it (e.g. mark an ordinary output `SREL=1`, minting coins). The fix re-derives the canonical preprocessed commitment from the AIR and requires the proof's to equal it, else `VerificationError::PreprocessedMismatch`. [...] none (native verify only). In-circuit, the recursion pins the preprocessed commitment separately."

- [ ] #p3mod-scope-no-air-change {Scope statement: what patches #1-#5 change, PLONKY3-MODIFICATIONS.md preamble}

  > "Patches #1–#3 change how the verifier checks proofs, #4 makes the prover refuse a height-1 trace, and #5 exists only in test builds. None changes an AIR, a circuit or a baked verifying key. Every change to these two directories gets an entry here in the same commit, and a `// SPECIE LOCAL MODIFICATION (see PLONKY3-MODIFICATIONS.md #N)` comment where the code changed."

- [ ] #p3mod-verify-panic-to-reject {Modification #2: catch_unwind over whole verify body; allocator aborts escape}

  > "a panic anywhere in verify (pre-PCS domain setup on an adversarial `degree_bits`, or the post-PCS constraint fold) becomes a clean `VerifierPanicked` rejection instead of unwinding through the caller. The inner FRI `catch_unwind` still distinguishes `FriPanicked`. [...] **Known limit (see #3):** `catch_unwind` catches panics, not allocator aborts. An untrusted length that drives a huge allocation aborts the process and escapes this wrap; #3 closes that."

- [ ] #p3mod-height-one-trace-refused {Modification #4: prover refuses a height-1 trace; honest traces have at least two rows}

  > "a height-1 trace collapses FRI to zero commit phases, so its low-degree test is vacuous and the proof carries far less than its claimed soundness, silently in release builds. Proving such a trace is refused at the single point every STARK proof passes through. Both production callers use this guard. **VK impact:** none (a prover-side refusal; honest traces have at least two rows)."

- [ ] #p3mod-test-forge-gating {Modification #5: test-only final-polynomial forgery seam and its feature gating}

  > "with the feature on and the thread-local nonzero, the proof commits a final polynomial its own folds do not reach, while the grinding witness, the query indices and every opening stay consistent with its transcript. [...] **Gating:** `test-forge` is enabled only by `specie-fold`'s `test-seams` feature, which only its self dev-dependency turns on, so only `cargo test` builds the seam; without it `commit_phase` is the upstream code. The validity prover workspace never enables it. [...] **VK impact:** none (prover-only, off in every production build)."

- [ ] #p3mod-shared-proof-format {Descriptive passage: shared production proof format between validity prover and fold}

  > "Both production provers use this crate. The fold reads the commitments, opened values, opening proof and degree through public fields to build its recursive verifier. Both entry points use the same proof encoding, preprocessing check and transcript order. The fold supplies its challenger to `prove_with_challenger` and `verify_for_fold` and propagates panics from its own prover pipeline. The validity entry points translate native verifier panics into errors as described in #2."

- [ ] #p3mod-preprocessed-columns {Modification #10: preprocessed columns committed, opened and checked}

  > "The shared prover commits the AIR's preprocessing, opens it at the local and next points, and includes the commitment and both openings in the serialized proof. Constraint folders expose both rows through `PairBuilder`. The verifier checks the designated commitment as described in #1. The fold reads public proof fields and supplies its challenger. The validity prover clones the configured challenger and contains verifier panics. The shared debug checker supplies both rows to AIRs that use preprocessing."

## Prover docs — Vendored Plonky3 divergence record (prover/validity/vendor/PATCHES.md, informative)

- [ ] #p3patches-shared-copy {Baseline statement: one vendored Plonky3 copy for validity, fold, plonky2 and cuda-dft}

  > "Every `p3-*` dependency in the validity prover, the fold workspace, the vendored plonky2 workspace and `cuda-dft` is a `path` dependency on this directory, so the whole prover builds against this one copy. Both production provers use `prover/validity/vendor/p3-uni-stark`. The examples in the Plonky3 workspace use its upstream `uni-stark/` member and its distinct proof encoding."

- [ ] #p3patches-avx512-packing {Patch inventory row: koala-bear AVX-512 packing selected by simd-avx512; packed vs scalar check}

  > "`koala-bear/Cargo.toml` | `nightly-features` also enables `p3-monty-31/nightly-features`, as `baby-bear/Cargo.toml` already does; without it the crate's AVX-512 packing fails to compile | build-only: selects the 16-lane packing that `specie-prover`'s `simd-avx512` feature asks for; `poseidon2_packed` checks it equals the scalar permutation"

- [ ] #p3patches-rayon-identical-proofs {Patch inventory row: maybe-rayon parallel by default; claims proofs identical}

  > "`maybe-rayon/Cargo.toml` | `default = [\"parallel\"]` (upstream ships serial-by-default, which single-threaded the prover) | perf-only: parallelism does not change constraint or commitment results, so proofs are identical" (contrast the fold-interface statement that proof bytes are not reproducible because the parallel FRI proof-of-work search returns whichever valid nonce a thread finds first)

- [ ] #p3patches-width24-constants-frozen {Patch inventory row: width-24 Poseidon2 round constants frozen from vendored crate into consensus module}

  > "`koala-bear/src/poseidon2.rs` | add an `#[ignore]`d `dump_width24_constants` test (freezes the width-24 round constants into our consensus module) | soundness-neutral: test-only, gated `#[ignore]`, no production code"

- [ ] #p3patches-fri-params-accessor {Patch inventory row: fri_params accessor used to reconcile caller FRI config against chain-committed descriptor}

  > "`fri/src/two_adic_pcs.rs` | add a read-only `fri_params() -> (log_blowup, num_queries, pow_bits)` accessor, used to reconcile a caller's FRI config against a chain-committed FRI descriptor | getter only; the transcript change in this file is listed separately"

## Prover docs — Vendored Plonky2 modification record (prover/fold/vendor/PLONKY2-MODIFICATIONS.md, informative)

- [ ] #p2mod-vk-neutral-rule {Process rule: plonky2 changes must be VK-neutral or re-pinned in lockstep}

  > "Before landing a plonky2 change, confirm it is VK-neutral, unless a VK change is intended and the consumers' pinned verification keys (the conformance fold-VK pins and the node's baked VK) are re-pinned in lockstep. Prover-only changes (retry counts, timing, logging) do not alter the circuit, the proof or verification, and are VK-neutral."

- [ ] #p2mod-perm-arg-retries {Modification #1: MAX_PERM_ARG_RETRIES 3 -> 10; prover panic halted node at block}

  > "The constant only bounds how many times the prover re-randomizes a wire (`F::rand()`) to dodge a PLONK permutation-argument division by zero before giving up. It does not touch the circuit, the produced proof or verification. [...] At the default of 3, a rare witness can exhaust all attempts and the prover panics (`\"Couldn't find random values avoiding permutation argument division by zero\"`). In Specie the prover is a consensus aggregate producer, so that panic (via `catch_unwind` → poisoned handle → `specie_fold_prove` rc 4/7) halted a test-network node at the block whose prove failed [...]. Raising the bound to 10 turns a ~p³ event into ~p¹⁰. **Defense in depth:** node-side recovery from a failed prove is outside this log; this change reduces how often it is needed."

- [ ] #p2mod-cache-generator-id {Modification #2: QuotientOrZeroGenerator id collision in durable fold-VK cache}

  > "`id()` returned a copy-pasted `\"QuotientGeneratorExtension\"`, colliding with the real `QuotientGeneratorExtension`'s id and making id-based generator serialization ambiguous (the durable fold-VK cache could not distinguish the two types on load). Fixed to return `\"QuotientOrZeroGenerator\"`. **VK impact:** none. `id()` names the generator for serialization only; it does not enter the circuit or the proof. This type is absent from `DefaultGeneratorSerializer`, so nothing depended on the wrong id; the fix hardens the cache path rather than fixing a live bug."

- [ ] #p2mod-shared-verifier-guards {Modifications #4, #5, #9: fold and validity share degree bound, preprocessing pin and two-row minimum}

  > "#4 — Bound the proof degree before computing domain sizes. The fold and validity verifiers share the degree bound in `p3-uni-stark/src/verifier.rs`. [...] #5 — Check the designated preprocessing commitment. Both verifiers derive the expected commitment from the AIR and compare it with the proof. The recursive verifier also pins it in-circuit. [...] #9 — Require at least two trace rows. The shared prover checks the trace height before committing."

- [ ] #p2mod-pi-weld-check {Modification #6: builder inspection for public-input weld check of composed components}

  > "expose, read-only, the registered public-input targets and the recorded copy constraints. The fold's compositions (`finish_composition` in `prover/fold/specie-fold/src/testkit.rs`) use them to assert that every public input of every verified component is welded (a copy constraint outside the verifier gadget's own span), exposed (registered as a public input) or explicitly waived. This is the structural fix for the class of defect where a component's selector public input is welded to nothing."

- [ ] #p2mod-canonical-bits {Modification #7: assert_canonical_bits sign fix; alias x + ORDER previously accepted}

  > "With `ORDER = 2^EXP0 - 2^EXP1 + 1`, a decomposition is non-canonical iff all `EXP0-EXP1` high bits are set and the low `EXP1` bits are not all zero. The check makes `hi_bits_sum - (EXP0-EXP1)` zero exactly in that case. The fork as vendored added the term (`hi_bits_sum + 7` for KoalaBear), which is never zero for a popcount in `[0, 7]`, so the assertion was vacuous and the alias `x + ORDER` was accepted for every alias-band `x`. **Where it is live:** the wrap verifier's two `low_bits(.., false, KoalaBear::EXP0)` calls in `prover/fold/specie-fold/src/wrap.rs`: the grinding sample and every FRI query index. A non-canonical decomposition there would let a prover present low bits other than the challenge's. **VK impact:** changes the wrap circuit, and so the fold VK. Every pinned fold VK was baked with the corrected check. **Evidence:** [...] (the honest `split_le` generator cannot emit the alias) [...]"

- [ ] #p2mod-subext-capacity {Modification #10: subextension gates; wrap 2^19 vs 2^20 against two-adicity; eval agreement surface}

  > "the extension gates' per-row capacity is `num_routed_wires / (k * D)`, so raising the circuit's `D` to lift recursive soundness shrinks capacity and inflates every circuit that does extension arithmetic, measured at 1.69x (420,225 → 708,776 gates), enough to push the block wrap from 2^19 to 2^20 and against the field's two-adicity. [...] the real `block_tx24` wrap measures 141,140 gates at both `D = 4` and `D = 8` with `D_INNER = 4`. [...] **VK impact:** moves the fold VK. [...] `specie-fold` ships its own `SpecieGateSerializer` with the two gates appended; existing tags are unchanged. **Soundness surface:** a gate whose `eval_unfiltered` and `eval_unfiltered_circuit` disagree compiles, proves and verifies. `test_eval_fns` on both gates is what establishes their agreement [...]"

- [ ] #p2mod-recursion-profile-pin {Modification #11: KoalaBear recursion profile defined and pinned by test}

  > "`plonk/circuit_data.rs` defines the production wire, challenge and FRI parameters. The test `specie_profile_pin::profile_differs_from_reference_in_exactly_four_fri_fields` compares the two configurations, and `shipped_profile_values_are_pinned` checks the production values."

- [ ] #p2mod-gpu-merkle {Modification #12: optional GPU Merkle construction; CPU path remains}

  > "`hash/merkle_tree.rs` exposes `GPU_MERKLE_CB`. The GPU-enabled caller installs a callback and enables `SPECIE_GPU_MERKLE` to build eligible digest layers. The CPU path remains available."

## Prover docs — Vendored Plonky2 divergence record (prover/fold/vendor/PATCHES.md, informative)

- [ ] #p2patches-koalabear-poseidon2-kat {Soundness note: KoalaBear Poseidon2 gates cross-checked against C++, native Rust and in-circuit truth vector}

  > "One post-import change is a logic change in a gadget the wrap verifier depends on: the canonical-bit check in `gadgets/range_check.rs` (category B, `PLONKY2-MODIFICATIONS.md` #7). The new soundness-relevant code is the three KoalaBear Poseidon2 files (the in-circuit hash the recursion uses over KoalaBear), which are the highest-value review target. They are pinned by known-answer tests: the KoalaBear Poseidon2 permutation is validated bit-for-bit against `prover/validity/vendor/koalabear_poseidon2_v3_truth.json` (the C++, native Rust and in-circuit implementations must all reproduce it), and the width-24 constants are frozen via the `dump_width24` test, so the gates are cross-checked against an independent reference rather than trusted."

- [ ] #p2patches-koalabear-additive {Divergence statement: KoalaBear support is additive; recursion core unmodified upstream}

  > "The block AIR proves over KoalaBear, so the fold must recurse over and verify KoalaBear proofs, but GoldiBear supported only Goldilocks and BabyBear. A KoalaBear field/config path was added alongside the existing ones. This is additive (new instantiations of the generic `GenericConfig`/hash/gate traits, following the Goldilocks/BabyBear pattern); it does not alter the existing recursion logic. [...] The generic recursion core (the `cyclic_recursion`/`dummy_circuit` algorithm) is upstream Telos; the import's edits there are KoalaBear type instances, not logic changes."

## Formal docs — ValidBlock field map (formal/docs/validblock-field-map.md, informative)

- [ ] #fieldmap-supplier-legend {Descriptive passage: field suppliers N/C/V/K/NB, validblock-field-map.md}

  > "[`ValidBlock`] is block validity in the Lean protocol model. Its `txs` field requires a `ValidTx` for every transaction. The tables below give the supplier of each field in `Specie.Block.BlockComposition.validBlock_scaffold`. If this page and the source disagree, the source is right. Abbreviations: `V`: the parent context, `ValidParent` (assumed); `N`: the node's native checks, `NativeChecks` (assumed); `C`: the component proofs, `ComponentProofs`, which include `ModPremises` (assumed); `K`: the cryptographic assumptions; `NB`: the `NativeBridge` input; `U`: `slot_facts_derived`, derived from `C`, `K`, `N`, `V` and the other scaffold inputs. A field supplied by a derivation theorem still rests on the assumed bundles its inputs come from."

- [ ] #fieldmap-nativebridge-same-block-funding {Descriptive passage: NativeBridge from wire run; same-block funding; foreign proof as input}

  > "For K=32, `BatchBridge.nativeBridge_of_wire_run` supplies all three fields of `NB` from a successful run on the placed release tail, the matching parent and body, and equality of the resulting bridge root with the header. Each batch is checked against the registry after the transactions execute, so a registration and lock can fund a withdrawal in the same block. Verification of the foreign proof remains an input."

- [ ] #fieldmap-block-native-fields {Table excerpt: block-validity fields supplied by native checks rather than the trace}

  > "`height` N.height; `prev` N.prev; `version` N.version; `pow` N.pow; `difficulty` N.difficulty; `time` N.time; `base_fee` V.base_fee; `parses` N.parses; `payload` N.payload; `size` N.size; `capacity` N.capacity; [...] `ring_root` `ring_root_next`, using `N.ring_root`; [...] `releases` NB.releases; `release_height` N.release_height; `release_amounts` N.release_amounts; `bridge` NB.bridge; `bridge_root` NB.bridge_root; [...] `execution_root` N.execution_root; `bridge_count` `N.bridge_ops`, transported by `BridgeShape.wire_bridge_count`; `bridge_position` `bridge_tx_suffix_derived`"

- [ ] #fieldmap-basefee-not-from-air {Descriptive statement: base_fee field not derived from AIR in scaffold}

  > "`base_fee` comes from `V.base_fee`. The extracted AIR also contains the base-fee rule, but the scaffold does not use it for this field."

- [ ] #fieldmap-tx-native-fields {Descriptive passage: transaction fields resting on native head checks and wire signature}

  > "`tx_econ_derived` combines component facts with the node's checks of the signed transaction head (`N.head_rules`), so its results are not purely AIR-derived. [...] `expiry` `N.head_rules` for the lower bound; `tx_econ_derived` for the height bound; [...] `authorized` `N.wire_sig` for the signature carried by each decoded input; [...] `fee_ceiling` `tx_econ_derived`, using `N.head_rules` on the signed wire head; `lock_amount` `tx_econ_derived` for locks; its collision conversion also uses `N.lock_amount`; `lock_chain` `N.lock_chain`; `lock_commitment` `K.no_zero_mint`; `register_chain` `N.register_chain`. [...] `authorized` rests on the node's check of the wire signature, `N.wire_sig`."

- [ ] #fieldmap-no-native-correspondence-theorem {Limitation statement: no theorem relates NativeChecks to node code}

  > "The model parameters `Q`, `H`, `BV` and `base`, and the inputs `ctx`, `st`, `hdr` and `body`, stand for the production objects; no theorem here relates `NativeChecks` or `ValidParent` to the node's code."

- [ ] #fieldmap-differences-from-production {Descriptive list: model differences from production}

  > "`ValidBlock.release_amounts` checks both gross caps, the price at the inclusion height and the net floor. `bridge_count` bounds locks, registrations and releases together, and `bridge_position` requires the bridge transactions to form a suffix. `AcceptsNow`, the bound on a block's timestamp against network time, is a separate predicate and not part of `ValidBlock`."

## Formal docs — NativeChecks inventory (formal/docs/nativechecks-inventory.md, informative): header, body and capacity entries (1-10)

- [ ] #nativechecks-intro {Descriptive passage: 21 native premises; Lean does not prove the node}

  > "[`NativeChecks`] collects the **21 fields** assumed natively by the Lean block composition (`validBlock_scaffold`) rather than derived from the proof trace. Every field is a consensus premise supplied from outside the Lean model [...]. This document does not claim that the C++ node is proved by Lean. The Lean theorem is conditional on `NativeChecks` (alongside `ValidParent`, `ComponentProofs`, `CryptoAssumptions`, and `BridgeEvidence`)."

- [ ] #nativechecks-height-structural {Inventory entry 1: height structural by index}

  > "Lean premise: `hdr.height = ctx.parent.height + 1`. Production enforcement: Structural by construction. Wire headers carry no height field; `BlockManager::AddToBlockIndex` assigns `pindex->nHeight = pprev->nHeight + 1` (and `0` at genesis) when indexing a header against its parent. Evidence and limits: Every connect, relay, and aggregate-verification path derives height from the indexed `CBlockIndex` rather than untrusted header bytes."

- [ ] #nativechecks-version-weaker {Inventory entry 3: formatVersion natively a minimum, exact only in-circuit}

  > "Lean premise: `hdr.formatVersion = Q.FORMAT_VERSION ∧ hdr.rulesVersion ∈ Q.ACCEPTED_RULES`. Production enforcement: `CheckBlockHeaderFields` enforces exact equality `header.rulesVersion == consensus::RULES_VERSION` (rejecting `\"bad-rulesversion\"` before PoW on every header path), and enforces a lower bound `header.nVersion >= MIN_BLOCK_VERSION` (rejecting `\"bad-version\"`). Evidence and limits: The `rulesVersion` conjunct is natively enforced at least as tightly as Lean assumes. The `formatVersion` conjunct is natively a minimum check rather than exact equality; exact format-version equality relies on the proof's header-limb binding."

- [ ] #nativechecks-difficulty-time {Inventory entries 5-6: ASERT and MTP native-only}

  > "5. `difficulty` [...] `ContextualCheckBlockHeader` compares `header.nBits` against `GetNextWorkRequired` / `RequiredBitsForHeader`, which computes the ASERT target via `specie::consensus::CalculateASERT` using 512-bit intermediate arithmetic and saturating shift clamping. [...] `Prim.asertNbits` remains an abstract parameter in the generic scaffold until wired to `AsertSpec`. 6. `time` [...] checks `header.nTime > pindexPrev->GetMedianTimePast()` (rejecting `\"time-too-old\"`). [...] Genuine native consensus rule (cannot be proved solely from the intra-block trace)."

- [ ] #nativechecks-parses-payload-size {Inventory entries 7-9: parse, payload root, size native}

  > "7. `parses` [...] Cross-implementation parser equivalence is vector-tested, not formally proved. 8. `payload` Lean premise: `hdr.payloadRoot = H.payloadRoot body.words`. Production enforcement: `specie::ledger::ComputePayloadRoot` recomputes the RFC-6962 SHA-256 Merkle root over coinbase, transaction, matured-slot, and release leaves. [...] 9. `size` [...] `NodeContext::SubmitBlock` rejects any block payload exceeding `specie::consensus::MAX_PAYLOAD_BYTES` (`33,488,896` bytes) [...]."

- [ ] #nativechecks-capacity {Inventory entry 10: capacity load vs block_load}

  > "Lean premise: `H.blockCapacityLoad cb_len total_in total_out n_v2 n_v3 matured_len releases_len <= Q.MAX_BLOCK_LOAD`. Production enforcement: `specie_core::block_capacity_load` and `specie_core::block_capacity_class` (`node/consensus/ledger.hpp`) compute proving capacity load against `TOP_SIG_CLASS = 512`, enforced at `NodeContext::SubmitBlock` and inside ledger block validation (`BlockClassInvalid`). [...] Callers must distinguish `block_capacity_load` (proving-class bound) from `block_load` (base-fee steering)."

## Formal docs — NativeChecks inventory (formal/docs/nativechecks-inventory.md, informative): ring, release, bridge, execution, transaction and lock entries (11-21)

- [ ] #nativechecks-ring-root {Inventory entry 11: ring root wire-to-proof binding}

  > "Lean premise: `∃ r, RingStep ctx.ring hdr.height (body.coinbase.map (commit H)) r ∧ hdr.ringRoot = ringRoot r`. Production enforcement: `NodeContext::DeriveV9Transition` / `ComputeRingTransition` pushes the wire coinbase commitments into the maturity ring and compares the resulting root against `header.ringRoot` [...]. Evidence and limits: This check supplies the wire-to-proof binding for coinbase outputs (`RingWelds` connects `header.ringRoot` to the trace coinbase)."

- [ ] #nativechecks-release-height {Inventory entry 12: release height both native and in-circuit}

  > "Lean premise: `body.releases ≠ [] → Q.AGG_LAG < hdr.height`. Production enforcement: Enforced natively at `NodeContext::SubmitBlock`, `BlockCommit::Connect`, and `node/consensus/ledger.hpp` (`AGG_LAG = 6`), rejecting any block carrying op-4 releases at `height <= AGG_LAG`. Also enforced in-circuit by the release-height constraint."

- [ ] #nativechecks-bridge-ops {Inventory entry 13: bridge op ceiling and suffix}

  > "Production enforcement: `BridgeOpsWithinCeiling` and `NoTxAfterBridgeOp` (`node/src/consensus/bridge_op_ceiling.hpp`), invoked at `NodeContext::SubmitBlock` and `BlockCommit::Connect`, enforce the combined per-block bridge-operation ceiling `n_v2 + n_v3 + n_rel <= MAX_BRIDGE_PROOFS` (`32`), the per-block release-batch cap `MAX_RELEASE_BATCHES` (`4`), and contiguous suffix placement (`v1* (v2|v3)*`)."

- [ ] #nativechecks-release-amounts {Inventory entry 14: release amount bounds on native and prover screening}

  > "Lean premise: `∀ r ∈ body.releases, 0 <= r.gross ∧ r.gross <= Q.A_MAX ∧ r.gross <= Q.MAX_RELEASE_AMOUNT ∧ r.net = r.gross - releaseFee Q H hdr.height r.gross ∧ Q.FLOOR <= r.net`. Production enforcement: `specie::consensus::CheckRelease`, `specie_core::release_net_ok`, and the prover release screening path (`prover/validity/src/bridge_verify.rs`, `prover/fold/specie-fold/src/screen.rs`) enforce `gross <= A_MAX`, `gross <= MAX_RELEASE_AMOUNT` (`1,000,000,000` units), and `net = gross - release_fee(height, gross) >= FLOOR` (`21,000` units)."

- [ ] #nativechecks-execution-root {Inventory entry 15: execution root native wire-to-trace link}

  > "Lean premise: `hdr.executionRoot = (opTable H body).foldl H.P ZERO`. Production enforcement: `NodeContext::DeriveV9Transition` builds the canonical operation list and MD-fold via `BuildBlockOps` (`node/src/chainstate/block_transition.hpp`), and `NodeContext::DeriveCheckedEffects` and `NodeContext::VerifyBlockRootsForAdmission` verify equality against `header.executionRoot`. Evidence and limits: Supplies the wire-to-trace execution link (`Specie.Protocol.ExecLink.exec_link_of_native`)."

- [ ] #nativechecks-tx-nonempty {Inventory entry 16: nonempty inputs/outputs native by necessity}

  > "Lean premise: `∀ tx ∈ body.txs, tx.inputs ≠ [] ∧ (tx.kind = .spend → tx.outputs ≠ [])`. [...] Genuinely native by necessity: a transaction emitting no operations produces no trace segment for the AIR to inspect."

- [ ] #nativechecks-wire-sig {Inventory entry 17: wire signature verified natively; SigVerify abstract}

  > "Lean premise: `∀ tx ∈ body.txs, ∀ inp ∈ tx.inputs, SigVerify inp.coin.owner (message hdr.height Q H tx) inp.sig`. Production enforcement: `VerifyBlockSignatures` (`node/src/chainstate/block_commit.cpp`) dispatches through `node/src/ledger/sig_scheme.h` to `VerifyXmssSig`, verifying each input's XMSS-root signature over the transaction digest seed under the input coin's owner root. [...] In the composed block theorem, `SigVerify` remains an abstract parameter rather than a proved equivalence to the C++ XMSS verifier."

- [ ] #nativechecks-head-rules {Inventory entry 18: wire head rules native; trace head checked separately}

  > "Lean premise: For each wire transaction, `1 <= tx.expiry ∧ hdr.height <= tx.expiry`, `0 <= tx.feeMax <= Q.A_MAX`, `tx.expiry <= Q.A_MAX`, and `realizedFee + secFee <= tx.feeMax`. [...] Wire-head bounds are checked natively because the execution operation table does not carry `fee_max` or `expiry`; the proof separately checks the trace head (`v1_head_attested`)."

- [ ] #nativechecks-lock-chain-register {Inventory entries 19-21: lock opening, lock amount, register chain_id}

  > "19. `lock_chain` [...] both `LockFields::mint_commitment` (`prover/validity/src/tx_wire.rs`) and C++ lock validation derive `mint_commitment` directly from the opening with canonical field-element checks [...]. Honest decoder-refinement assumption: closing it formally requires proving decoder correspondence between the wire opening and `Kind.lock`. 20. `lock_amount` Lean premise: `Q.FLOOR <= a ∧ a <= Q.A_MAX`. `validate_bridge_lock` enforces `MIN_LOCK_AMOUNT <= a_lock <= A_MAX` [...] plus `change >= FLOOR` on the required single change output. 21. `register_chain` [...] `RegParams::chain_id` and `validate_bridge_register` derive `chain_id` deterministically by folding the canonical parameter words with `DOM_CHAIN_ID`."

## Formal docs — Bridge fold bindings (formal/docs/bridge-fold-bindings.md, informative)

- [ ] #foldbind-extractor-gap {Descriptive statement: Lean extractor does not read fold connect/split_le}

  > "The Lean extractor reads the constraints in component `eval` functions, but not the fold's `connect` and `split_le` calls. The bridge conditions those calls enforce are listed here, each with the production check and the test that covers it. `ci/check_fold_weld_faithfulness.sh` fails if one of the test markers is missing from `prover/fold/specie-fold/tests`."

- [ ] #foldbind-release-gross-net-ffee {Descriptive statement: release reserve debit gross = net + F_FEE in fold seam}

  > "Lean: `Specie.Block.BridgeReleaseSeam`. The gross reserve debit is `gross = net + F_FEE`. [...] gross carry | `gross = net + F_FEE` across the 16-bit limb boundary | `release_bridged_component`, carry case (`net = 65535`, `gross = 65537`)"

- [ ] #foldbind-release-conditions {Table: release conditions enforced by the fold}

  > "`above_floor` fold range check `net ≥ FLOOR`; `backed` `balance_weld24`: prior reserve ≥ gross; `vk_bound` witnessed verifier commitment = registered commitment; `chain_bound`, `chain_selfcert` burn, debit and registered parameters share one derived `chain_id`; `dest_bound` burn destination = released coin destination; `nf_bound` burn nullifier = release nullifier; `amount_bound` burn amount = gross; `anchor_bound` burn anchor = registered anchor; `contract_bound` burn contract = registered contract."

- [ ] #foldbind-release-cap-replay {Descriptive statement: debit AIR cap vs model bound; replay via nullifier insertion}

  > "The debit AIR caps gross at `MAX_RELEASE_AMOUNT`; the Lean model states the larger bound `A_MAX`. Replay is prevented by the nullifier insertion, not by `NodeReleaseValidFull`."

- [ ] #foldbind-register-lock {Table: registration and lock conditions enforced by the fold}

  > "`fee_ok` registration fee ≥ `REGISTRATION_FEE`; `fresh_mono`, `fresh_bal` the new registry leaf has zero counter and balance; `anchor_bound`, `chain_selfcert` anchor and `chain_id` match the registered parameters; duplicate registration the chain is absent from the registry before insertion; lock balance a lock changes only the selected balance, by `a_lock`. The applicator checks the fee lower bound; transaction conservation makes the burn exactly `REGISTRATION_FEE`. `component_field_census` checks that every range-check bit the components use is constrained."

## Formal docs — Reject coverage (formal/docs/reject-coverage.md, informative)

- [ ] #rejectcov-soundness-definition {Definition: soundness/completeness of the block proof relative to node}

  > "Soundness of the block proof means: if a proof verifies, the block is valid by the node's rules. Equivalently, a block the node rejects has no accepted proof. (Completeness is the other direction: every valid block can be proved.) This page describes how each reject rule is tracked toward soundness. It locates where each rule is enforced and what evidence supports that; it does not by itself prove the implication."

- [ ] #rejectcov-registry-loci {Definition: coverage registry and loci}

  > "`prover/validity/tests/consensus_coverage.rs` assigns every Rust `RejectReason` and `BlockReject` a locus, using exhaustive matches so a new reason cannot be left out. [...] `ci/check_reject_completeness.sh` checks that the native reject codes (`node/consensus/ledger.hpp`) and the Rust ones (`state_machine.rs`) match. [...] `InCircuit` enforced by an AIR or fold constraint; `OpSequenceVk` enforced by the operation shape the verifier key commits to; `Poseidon2` follows from the stated hash property; `Obligation` a check the consumer must run, because the proof does not provide it; `Gap` neither proof enforcement nor an obligation assigned; `Retired` [...]; `NotARule` [...]. Some negative tests run `check_constraints` rather than a full FRI proof."

- [ ] #rejectcov-current-summary {Status statement: current coverage summary and its limits}

  > "consensus coverage (per-tx Reject): in-circuit=20 obligation=0 op-sequence-VK=5 poseidon2=1 GAP=0; evidence ladder: COVERED(extracted-fact discharge)=15 of SEAM-DISCHARGED=20 UNPROVABLE-BY-CONSTRUCTION=1 PARTIAL(in-circuit, legs named)=7 [...]. There are no `Gap` or `Obligation` rows. Seven in-circuit rows are `PARTIAL`. [...] `COVERED` is a result about named extracted gates and a seam, not a proof that the deployed verifier accepts only valid blocks."

## Formal docs — ModPremises (formal/docs/modpremises.md, informative)

- [ ] #modpremises-bundle {Descriptive passage: ModPremises gate bundle assumed, never constructed}

  > "The Lean library proves that a block satisfies the protocol's validity predicate `Specie.Protocol.ValidBlock ctx st hdr body st'` from three things: what a verified block proof establishes about the trace, the node's native checks, and the stated cryptographic assumptions. The proof-side input is a premise bundle, `ModPremises`, which the library assumes and never constructs. [...] 52 fields of `ModPremises` are `SatAllModP` assumptions: every gate in a named list vanishes modulo the field prime on the trace. Together they name 1,361 gates. The block-level theorems take the bundle as a hypothesis, so a successful `lake build` proves a conditional result."

- [ ] #modpremises-release-fields {Descriptive passage: release and bridge-suffix gate fields}

  > "The release fields cover bridge releases. The two release-gross gates force the low and high gross limbs to zero off release rows. The release-fee field constrains the fee limbs and their running total, the pricing field checks the gross, quotient and remainder, and the bridge-suffix field checks the sticky flag and which transaction may start after it."

- [ ] #modpremises-s1-native-precedes-coverage {Descriptive passage S1: which chain statement the node verifies}

  > "The implication starts when the production verifier accepts a **new aggregate for an indexed ancestor**. Native block acceptance can precede aggregate coverage for that block. [...] In the node, `DeriveAggVerifyInputs` reads the ancestor's serialized header, rules version and height from the block index. It derives cumulative mined work by subtracting genesis work, reads the genesis ID from that chain and supplies the protocol genesis state root. A verify-only node calls `FoldVerifier::Verify`, which selects the embedded key by the ancestor's rules version and the node's ring depth. A proving node uses `ProverClient::Verify`. [...] Both paths call the same Rust aggregate verifier."

- [ ] #modpremises-s1-verify-aggregate-bindings {Descriptive passage S1: specie_verify_aggregate bindings and missing formal correspondence}

  > "The Rust entry point `specie_verify_aggregate` checks the cyclic verifier data and verifies the proof under the selected key. It compares the authenticated public inputs with the expected genesis and tip state roots, genesis and tip header IDs, cumulative work, height and network. With the history feature it also checks the genesis history anchor. [...] The aggregate call receives the header and chain context. The body and immediate parent state enter the argument elsewhere. On the parent-known path, `SubmitBlock` derives the execution and ring commitments from the body. The recursive step connects the prior state and block ID and binds the verified block's execution digest to the header. A formal correspondence still has to show that the native inputs, circuit commitments and Lean block denote the same transition."

- [ ] #modpremises-s1-genesis-table {Descriptive statement: baked genesis table lacks mainnet}

  > "When verifying or proving, startup checks the embedded key digests. The verifier profile identifies the two key files and the reference verifier. The depth-seven key lives under `conformance/mainnet`. The current baked genesis table binds testnet and regtest and has no mainnet genesis entry."

- [ ] #modpremises-s3-class-selection {Descriptive passage S3: fold class selection and wrapper verification}

  > "`FoldCore::new` obtains wrapper verifier data and the preprocessed-column commitment for each signature class (128, 256 and 512). In `build_cyclic_ivc_canonicity_classed` the selectors must choose exactly one class. The circuit selects its constants cap and circuit digest, verifies the block wrapper proof, and connects its eight public commitment elements to the selected class's commitment. This binds the fixed column values as well as the wrapper key. The wrapper builder `real_wots24_ai_ntx` gets ordered symbolic constraints for the depth-30 `BlockWotsAir`. Its evaluator emits the wide `BlockAir` equations first, then the signature equations."

- [ ] #modpremises-s3-remaining-gap {Limitation statement: fingerprint and key digest do not prove trace correspondence}

  > "Neither a key digest nor the block-expression fingerprint proves that every accepted nested proof supplies the Lean trace. The remaining step is a checked argument for the wrapper's translation and the interpretation of its public inputs, fixed columns and witness rows as the trace on which Lean evaluates these gates. [...] Because S1–S3 are not proved here, the formal audit reports `CONDITIONAL` (exit code 3) when every check passes."

## Formal docs — Raw-witness influence inventory (formal/docs/raw-witness-inventory.md, informative)

- [ ] #rawwitness-invariant {Design invariant: free witness dimensions must influence a commitment}

  > "On real block rows, transaction content is free by design because a block producer chooses which transactions to include. The invariant to check is not that every trace cell is uniquely determined, but that **every free witness dimension influencing a consensus value consumed by the fold also influences a signature-bound or state-root commitment**."

- [ ] #rawwitness-pi-classes {Definition: block AIR public-input classes (Input / Commitment / ConsensusValue / Unconsumed)}

  > "**Input** | `r_old`, matured leaf, `mcb1`, `height`, parent triple (`PI_PARENT_BF`), `PI_FEE` (fold-derived `baseFee`) | Authenticated inputs pinned by the fold from carried state. **Commitment** | `r_new`, owner digest, message digest | State root or signature-bound digests welded to the WOTS/XMSS signature AIR. **ConsensusValue** | emission limbs, `AIN`, `AOUT`, `has2`, `has2mat`, `payload_len`, `block_load` | Values the fold consumes as consensus facts. **Unconsumed** | `spent_cin`, fee digest, op digest, bridge-op digest, `ccb`, `ccb1` | Exposed PIs not relied on as authorization by a proof-only verifier (`op digest` is welded to `header.executionRoot`, which full nodes cross-check against the block body). Flag condition: a free cell that influences at least one `ConsensusValue` PI and no `Commitment` PI."

- [ ] #rawwitness-structure-premise {Method assumption: op-class selectors fixed to honest values on real rows}

  > "Structure premise: fix the op-class selectors (`ISACT`, `DEL`, `INS`, `MAT`, `SLOCKW`, `SREGW`, `SRELW`, `SCB2`) to their honest values on real rows. The operation layout defines which block is being proved; sampling these selectors independently on real rows manufactures transitions belonging to different blocks. On padding-tail rows the selectors remain free."

- [ ] #rawwitness-fee-deriv-allowlist {Allowlist rationale: fee derivation, amount bits, coinbase carry, block load}

  > "Fee-derivation witnesses [...] Remainder, borrow, and carry bits of `FEE = floor(baseFee * vsize / VSIZE_REF)` are fixed by Euclidean division uniqueness given `PI_FEE` and the derived `vsize`. Amount range bits [...] 16+16-bit decomposition is unique given the amount limbs, which are bound by emission, conservation (`AIN`/`AOUT`), and leaf commitments. Shifted coinbase carry [...] Two-limb coinbase reward equation fixes the carry from the high-limb identity while the low-limb identity pins the limbs; the 12-bit shifted bound (`|kc| <= 2048`) prevents modular wraparound. Block-load witnesses [...] `BL_R` (3 bits) is the unique remainder of `(seg_total + 7) = 8 * Q + R`, and `BL_GE` is forced by non-negative 13-bit differences `BLOAD - NINACC >= 0` and `BLOAD - ceil(SEGACC / 8) >= 0`."

- [ ] #rawwitness-limits {Limitations of the analysis}

  > "Implications between determined copies: because the structure premise fixes op-class selectors on real rows, a missing implication between two independently determined copies of a transaction-version selector (for example, between a change-output segment and its funding delete run) is not a free dimension under this model. Those selector-consistency links are guarded directly by the negative tests [...]. Non-affine constraints: inequality- and hash-chain-determined witnesses fall outside affine elimination [...]. Sampling: liveness and large regime covers are sampled rather than symbolically proved; a clean run is automated evidence, not a formal proof."

- [ ] #rawwitness-terminal-stxew {Design statement: terminal STXEW/HASNEXT unconstrained; exact-fill padding premise}

  > "Terminal-row `STXEW` (`STXEW_COL`, column `2963`) and `HASNEXT` (`HASNEXT_COL`, column `2966`) in `prover/validity/src/air/block_tx24.rs` intentionally carry no booleanity constraint. [...] In principle `preprocessed_trace` can produce an exact-fill trace whenever `real = segs * (depth + 2)` is already a power of two, leaving no padding tail. [...] In production, `prover/fold/specie-fold/src/prove.rs` pads every baked capacity class so `segs * h < t.T` holds. [...] The `LAST`-guarded fee muxes that read terminal `STXEW` feed the fee digest, which sits in the `Unconsumed` PI class above and is not consumed as a consensus value by the fold. [...] The exact-fill case is closed at the lock and register corners by two last-row product gates, `STXEW * SLKTX = 0` and `STXEW * SRGTX = 0`."

## Formal docs — Architecture of the Lean library (formal/ARCHITECTURE.md, informative)

- [ ] #formalarch-layers {Definition: four Lean layers and what each is, formal/ARCHITECTURE.md}

  > "| `Specie.Gen` | Generated from the deployed AIR and ledger. Never edited by hand. | `Specie.Protocol` | The specification model: what a valid block is. | `Specie.Machines` | Reusable proof machinery, not specific to the block AIR. | `Specie.Block` | The proofs about the block AIR, built from the layers below. |"

- [ ] #formalarch-gen-regenerated {Descriptive statement: generated gate modules are regenerated and CI-checked, §`Specie.Gen`}

  > "The extracted gate modules (`Extracted*`, in the `Specie.Extracted.*` namespaces), the column symbol tables (`AirColumnSymbols`, the most-imported module), the permutation equations (`GenPerm*`), the column congruence components (`ColCongr*`), the field lifts over the extracted gates (`Lift*`) and `Poseidon2Consts`. These are regenerated when the circuit changes, and CI checks they are current."

- [ ] #formalarch-protocol-statement {Descriptive statement: Specie.Protocol is the statement of the chain, §`Specie.Protocol`}

  > "`ValidBlock` (block validity and the `Params` record), `ExecLink`, `SigVerifyInst` and `SupplyLedger`. This is the statement of what the chain is; the rest of the library proves the implementation meets it."

- [ ] #formalarch-refchain-wire {Descriptive statement: refchain instances and Aeneas wire proof live outside the lake build, §Outside the library}

  > "`formal/instances/` holds the reference-chain instances (`RefChain*`). `lake` does not build them; the scripts `ci/lean/validate_refchain_*.sh` compile each instance against the library and audit the axioms of every theorem they compile. `formal/wire/` proves that the Rust block-body decoder agrees with `decodeBody`, the library's `DecodeCorrespondsToRust`, through an Aeneas translation of the Rust. It is a separate Lean project built with the Aeneas toolchain [...]"

## Formal docs — INO lane map (formal/docs/ino-lane-map.md, generated, informative)

- [ ] #inolane-definition-and-agreement {Definition and requirement: INO lanes and dINO layout agreement}

  > "`INO` is main columns 0..23: the permutation input on the old Merkle path and for commitments. This map shows which gates constrain each lane, not the values a lane holds; the value layout per op kind and row is defined in `prover/validity/src/air/block_tx24.rs`. Any `selDataOfBlock` layout for `dINO` must agree with every row below. 172 positional `block_tx24` gates read at least one INO lane."

- [ ] #inolane-lanes-2-11-coverage {Generated table rows: lanes 2..11 constrained by only 5 gates each}

  > "| 2 | 5 | pp0 (3), pp1 (1), pp2 (1) | SLOCKW (1), SREGW (1) | OpStructure 2, LockContent 1, PathBit 1, StateRail 1 |" [...identical rows for lanes 3..11...] "| 0 | 19 | pp0 (6), pp1 (1), pp2 (1), pp3 (1), pp6 (3), pp7 (5) | SLOCKW (1), SREGW (1) | OpStructure 8, AcbBind 2, Grouping 2, LockContent 2, Amount 1, Floor 1 |" "| 12 | 8 | pp0 (4), pp1 (2), pp2 (1), pp6 (1) | SLOCKW (2), SREGW (2), SCB2C1 (1) | LockContent 3, Salt 2, ChangeWord 1, OpStructure 1, PathBit 1 |"

## Formal docs — Circuit-change runbook (formal/docs/circuit-change-runbook.md, informative)

- [ ] #runbook-classify-change {Procedure: what to re-run per kind of change, §0}

  > "| AIR constraints (`prover/validity/src/air/**`) | every step, from 1 | only the Lean model (`formal/Specie/**`) | from 3; extraction cannot have changed | a published artifact (VK, KAT, `EXPORT_VERSION`) | `ci/rebake.sh` in full; this page is its proof subset | `ci/formal_audit.sh` is not part of the release path. A bake's artifacts do not depend on Lean, so when the proof stages are skipped `rebake.sh` records them as `not_run`, not as passed."

- [ ] #runbook-extraction-semantics {Descriptive statement: extraction records evaluated constraints from the real BlockAir::eval, §1}

  > "This runs the real `BlockAir::eval` with the vendored `SymbolicAirBuilder` and records every `assert_zero` as an expression tree. It captures what the constraints evaluate to, not their source text, so a change in meaning is caught even when the text looks the same. If the extractor cannot resolve an obligation it fails and names every such obligation in one run. The files it wrote are then incomplete. Fix what it named and run it again; do not go on to step 2 with a partial write."

- [ ] #runbook-readback-compare {Descriptive statement: read-back compares extraction with committed files, §2}

  > "Without `EXTRACT_WRITE`, these compare the extracted constraints with the committed files and fail on any difference. Every later step assumes they pass."

- [ ] #runbook-identity-and-constants-pins {Descriptive statement: gates pinned by identity; constants compared with production, §3–§4}

  > "Gates are pinned by identity, not position. `check_no_positional_refs.py` matters most after adding or moving a definition: a golden identity line binds by position, so a new `def` inserted above a pinned one would take over its identity line." [...] "`check_lean_consts.py     # named constants, compared element by element with production` [...] A constant typed out by hand is invisible to a comparison by name, so `check_inline_consts.py` requires each large literal to be pinned by name or recorded as a coincidence with a reason."

- [ ] #runbook-generator-enumeration {Descriptive statement: uncovered gate is neither proved nor an obligation, §6}

  > "`check_generator_enumeration.py` catches a gate that no generator covers. Such a gate is neither proved nor recorded as an obligation, and nothing else would notice it."

- [ ] #runbook-differentials-real-trace {Procedure: model-vs-Rust differentials must use a real trace and every pinned gate, §7}

  > "Use a real trace: a random witness with no output segments makes some gates hold trivially. Compare every pinned gate, not a sample; a count of outstanding gates can read zero while gates in a carried bundle fail."

- [ ] #runbook-module-closure {Descriptive statement: unimported module is never type-checked, §9}

  > "Run this before building. `lake` and the axiom audit see only the import closure, so a module that nothing imports is never type-checked, even though it sits in the library folder."

- [ ] #runbook-full-gate-verdicts {Definition: PASS / CONDITIONAL / FAILED verdicts of the full Lean gate, §10}

  > "Set `SPECIE_NO_STAMPS=1` after a circuit change. Without it, stages whose inputs are unchanged reuse their previous result instead of running. [...] | `PASS` | 0 | every stage ran and passed | `CONDITIONAL` | 3 | proofs type-check and the axiom audit is clean, but a declared obligation remains (`modpremises_supplied_by_production`) | `FAILED` | 1 | a proof is broken, uses `sorry` or a custom axiom, or the build did not run | `CONDITIONAL` is not a failure; `FAILED` is."

## Formal docs — Rust decoder correspondence (formal/wire/README.md, informative)

- [ ] #wire-decode-corresponds-statement {Theorem statement: DecodeCorrespondsToRust direction and scope}

  > "This track proves that the Rust block-body decoder, `tx_wire::deserialize_producer_body_with_releases_and_witnesses_v2` in `prover/validity/src/tx_wire.rs`, agrees with the Lean model's decoder `decodeBody` (`Specie.Block.BodyWireDecode`). The statement is the model's `DecodeCorrespondsToRust`: whenever the Rust decoder accepts a body, the model accepts the same bytes and returns the same six components."

- [ ] #wire-assumptions-tail-word-reader {Assumptions: opaque tail parsers and word reader are axioms}

  > "The four tail parsers (`parse_matured`, `parse_tx`, `parse_releases`, `parse_release_witnesses`) and the checked word reader `word_from_bytes_checked_12` are left opaque, which Aeneas represents as axioms. [...] **The tail.** `TailAgrees`: on an accepted body, the opaque tail parsers return what the model's `tail` returns for the bytes after the coinbase section. It is satisfiable given `TailLocal`, that the tail's result depends only on those bytes. **Field elements** are interpreted through an abstract `fieldToInt`, so the result holds for any interpretation of the field."

- [ ] #wire-proved-content-prefix-only {Scope statement: only the coinbase prefix is verified; tx/release/witness grammar assumed}

  > "The proved content is therefore the prefix of the body: the emission and its `MAXCB * A_MAX` bound, the coinbase count and entries, and the check that emission equals the coinbase total. The transaction, release and witness grammar is identified with the model's by assumption, not verified. Each coinbase amount is still bounded by `A_MAX`."

- [ ] #wire-trusted-external-models {Trust statement: hand-written core models are trusted}

  > "`integration/FunsExternal.lean` and `lean/FunsExternal.lean` are hand-written models of the `core` items Aeneas leaves external (`Result::ok`, `Option`'s `Try::branch` and `from_residual`). They are trusted: if one is wrong, the theorems describe code that production does not run."

- [ ] #wire-hash-pin-stale-bound-history {Descriptive statement: decoder hash pin and the stale emission-bound incident}

  > "`wire_rec_patch.py` refuses to patch a `tx_wire.rs` whose SHA-256 differs from the one it records, so a change to the decoder requires re-deriving the twins and re-running Kani before the hash is updated. Re-pinning the hash without re-deriving is how a stale emission bound (`A_MAX` in the ADD, while production used `MAXCB * A_MAX`) slipped through: the guard hashed production, the proof was about the ADD."

## Formal docs — Verus suites (formal/verus/*/README.md, informative)

- [ ] #verus-caller-scope {Scope statement: which Rust code is live production vs differential reference}

  > "**Live Rust production paths:** `prover/fold/specie-fold/src/{encoding, canonicity, abi, screen, network_pins}.rs` and `relayer/src/{wire, journal}.rs`. **Rust differential references / test oracles:** `prover/validity/src/{state_machine, header, difficulty, history_w24, nullifier_w24, ring_w24, bridge_release, indexed_tree_w24, signing_domain, tx_wire, digest_w24, wots_w24, xmss_w24, sig, xmss_sig}.rs` — consensus enforcement in the deployed system lives in the C++ node and the Plonky3/Plonky2 AIR circuits (proved in Lean where applicable)."

- [ ] #verus-model-preconditions-unenforced {Scope statement: verified-model preconditions not enforced in production callees}

  > "Several verified models assume caller-enforced bounds (for example, `bridge_release::apply_releases_12` assumes `releases.len() <= 32` and `amount <= MAX_RELEASE_AMOUNT`, whereas production `apply_releases_12` in `bridge_release.rs` uses `checked_add(...).expect(...)`; `difficulty::asert_target` assumes bounded height/time deltas so `dt * 65536` fits in `i64`; `state_machine::realized_fee` and `vsize` assume bounded inputs)." [...] "Mutation controls on model-only functions test the strength of the model's specifications; they do **not** by themselves prove the production implementation matches the model (that link is tested differentially by `formal/verus/diff_tests/`)."

- [ ] #verus-base-fee-scope {Proved property and caller scope: base_fee_next, formal/verus/base_fee}

  > "**Functional specification:** `base_fee_next(b, payload_len, load) as nat == spec_base_fee_next(b as nat, payload_len as nat, load as nat)` and `F_FEE <= ret <= BASE_FEE_MAX`. [...] `lemma_agrees_with_lean_native_eq` proves equivalence to the signed-integer circuit expression `bfE` from `formal/Specie/Block/BaseFeeRows.lean::native_eq` for all `2 <= b` [...]. Cross-tool equivalence between the Verus `spec fn` and Lean's `def baseFeeNext` is **reviewed, not machine-checked** (separate provers). **Caller scope (honest boundary):** `prover/validity/src/state_machine.rs::base_fee_next` is the Rust differential reference and test/fixture helper [...]. Production base-fee enforcement lives in the C++ node (`RequiredBaseFee`) and the block AIR (`base_fee_next_model.rs` / `block_tx24.rs`, proved in Lean)."

- [ ] #verus-base-fee-tie-invariance {Finding: payload/load tie selector is equivalent under TARGET_PAYLOAD = 65,408·TARGET_LOAD}

  > "Flipping `>=` to `>` in the payload-vs-load selector is a **provably equivalent mutant** because `TARGET_PAYLOAD = 65_408 * TARGET_LOAD` cancels identically in integer floor division (`(b * (65_408 * diff)) / (65_408 * 2048) == (b * diff) / 2048`). Proved explicitly in `lemma_payload_load_tie`." [...] "the isolated file binds the resolved literals (`TOP_SIG_CLASS = 512`, `BASE_FEE_MAX = 4_294_967_295`)"

- [ ] #verus-fold-screen-properties {Proved properties: fold release screen gate and check_release_amount partition}

  > "**Release amount partition (`check_release_amount`, byte-exact):** exact overflow-free partition into `AmountRange`, `AmountLimitExceeded`, `BelowFloor`, and `Ok((fee, net))`. **Batch accept gate (verified model):** fail-closed `Foldable` iff theorem, DoS-bound pre-crypto rejection (cheap checks including `BelowFloor` return before proof deserialization or wrap verification), and non-emission of reserved verdicts (`Unregistered`, `StateRejected`). [...] Cryptographic soundness of `chain_id_12` and `verify_batch_burn_wrap` is out of Verus scope (assumed as modeled oracle inputs)."

- [ ] #verus-bridge-release-ramp-noop {Proved property: Rust apply_releases_12 model treats ramp-height releases as a no-op}

  > "**Ramp-height no-op (`height <= AGG_LAG = 6`):** returns `Ok(())` leaving both registry and nullifier set unchanged. **Exact acceptance iff (`height > AGG_LAG`):** succeeds iff every chain is registered, every per-chain sum is covered by pre-state balance, all nullifiers are fresh, and intra-block `(chain_id, nf)` pairs are pairwise distinct. **Full atomic rollback on any error** [...]" (contrast #rule-releaseheight, under which a release at a ramp height makes the block invalid)

- [ ] #verus-domain-and-order-properties {Proved properties: signing-domain injectivity, genesis pins, ring slot}

  > "**Signing domain separation:** `Network::from_id` bijection over `{1, 2, 3}`, `domain_limbs` injectivity (distinct `(network_id, fork_id)` pairs never collide), deterministic `fork_id_at_in`. **Genesis network pins (verified model):** well-formedness rejects duplicate networks, missing networks, or shared genesis IDs -> `resolve_network_of_genesis` is injective and fail-closed. [...] **Coinbase maturity ring:** `slot_of` in-bounds, `2^depth`-periodic, and collision-free across every window of `< 2^depth` consecutive blocks. [...] `network_pins.rs` is live fold-crate code; `signing_domain.rs`, `nullifier_w24.rs`, and `ring_w24.rs` are Rust references cross-checked against the AIR circuits and C++ node."

- [ ] #verus-asert-debug-assert-discharge {Proved properties: ASERT debug_assert sites discharged; panic-free only under bounds, formal/verus/difficulty_asert/README.md}

  > "1. **`cubic_factor` (byte-exact):** zero `u64` overflow across `0 <= frac < 65536`, exact Q16 polynomial value in `[65536, 131072]` (discharging `debug_assert!(factor <= u32::MAX as u64)`), and monotonicity. 2. **Signed exponent split:** for every `exponent: i64`, `0 <= (exponent & 0xffff) < 65536` (discharging `debug_assert!(frac < 65536)`) and exact floor decomposition `(exponent >> 16) * 65536 + (exponent & 0xffff) == exponent`. 3. **`asert_target` (verbatim body over modeled `U256`/`U512` helpers):** panic-free under the height/time bounds above, overflow-saturating on positive shifts, and always clamped strictly to `[1, max_target]`."

- [ ] #verus-history-mmr-debug-assert-discharge {Proved properties: history MMR debug_assert(!carry) discharged over 2^24 states, formal/verus/history_mmr/README.md}

  > "1. **Exhaustive `2^24`-state `debug_assert!(!carry)` discharge:** for every `count <= HIST_MAX_HEIGHT = 2^24 - 2`, `append` terminates with `carry == false`. 2. **Occupancy invariant:** slot `i` is `ZERO12` whenever bit `i` of `count` is `0`. 3. **`covering_peak` totality & aligned partition:** every `h < count` maps to a unique occupied peak `k` covering `[start, start + 2^k)` with `start % 2^k == 0`. 4. **`verify_leaf_at` panic-freedom & direction-bit equivalence** with `prove`."

- [ ] #verus-fold-abi-model-tier {Assurance tier: fold ABI verified model excludes catch_unwind and KoalaBear, formal/verus/fold_abi/README.md}

  > "**Tier: Verified model (NOT byte-exact bound).** Production code uses `plonky2::ProofWithPublicInputs`, `std::panic::catch_unwind`, `KoalaBear`, and raw FFI pointers (`*const u8`). `fold_abi_verus.rs` models the envelope header precedence, 5-word parameter canonicality, release-buffer record stride, and public-input offset disjointness over safe slices. **Link to production:** Enforced file SHA-256 pins + layout/guard anchors in `verify.sh` across all 4 production files. Automated differential test [...] verifying exact production constants (`AGG_MAGIC`, `AGG_VERSION`, `MAX_AGG_SIZE`, `NET_OFF_CLASSED`, `HIST_OFF_CLASSED`, `HIST_PEAKS`) and C-ABI fail-closed null-input rejection (`specie_verify_aggregate`)."

## Test docs — Differential harnesses (node/test/equivalence/*/README.md, informative; read for coverage)

- [ ] #fullblockdiff-seams {Coverage statement: full-block C++ vs Rust/AIR differential seams, full_block_diff/README.md}

  > "Test-only full-block differential harness and libFuzzer target linking unmodified C++ node block validation and transition code (`node/consensus/{ledger,indexed_ledger,exec_root}.hpp`, `node/src/tx/transaction.cpp`, `node/src/chainstate/block_transition.cpp`) directly against unmodified Rust `specie-prover`. [...] 1. **Placed-block lifecycle & rollback (`indexed_ledger.hpp` <-> `indexed_tree_w24`)** [...] 2. **Full `BlockBody` / bridge-in wire + `executionRoot` & `bridgeOpDigest` (`block_transition.cpp` <-> `tx_wire`, `exec_root_w24`, `air::block_tx24::bridge_op_digest_of_slots`)** [...] verifying bit-for-bit equality on `executionRoot`, `bridgeOpDigest`, canonical bridge-in re-encoding, and `payload_vbytes`. 3. **Full `validate_block` rule matrix (`ledger.hpp` <-> `state_machine`):** Cross-checks valid blocks (including same-block v3 register + v2 lock) and targeted fault cases (`CoinbaseWrongEmission`, `CoinbaseBadSalt`, `BridgeTxNotLast`, `ExpiredTx`, `BelowFloor` on v2 change, `BridgeLockUnregisteredChain`) against Rust `state_machine`. 4. **In-circuit AIR base-fee model (`ledger.hpp::base_fee_next` <-> `air::base_fee_next_model`):** Runs the STARK prover's `base_fee_next_model::{witness, check}` constraint model against C++ `base_fee_next` [...]"

- [ ] #diffconsensus-surfaces {Coverage statement: in-process C++ vs Rust consensus differential surfaces, diff_consensus/README.md}

  > "1. **Pure consensus math:** `emission`, `base_fee_next`, `sec_fee_bps`, `sec_fee`, `release_fee_bps`, `release_fee`, `release_net` / `check_release_amount`, `vsize`, `block_load`, `block_capacity_class`, `signing_domain::domain_limbs`, `CoinbaseRing::slot_of`, `target_from_nbits` / `GetTargetFromBits` (for `exp <= 32`; Rust rejects all `exp > 32`), `nbits_from_target` / `GetCompact`, and `CalculateASERT` / `asert_target`. 2. **Wire codecs & digests:** 292-byte `CBlockHeader` / `Header` round-trip, canonicality gate, `PowWords`, `PowHash`, v1/v2/v3 transaction `Deserialize` + canonical re-encode + `Txid` / `dig` (normalizing the known `n_out == 0` parse-vs-ledger reject point on v2/v3) [...] 3. **Stateful transitions & multi-block chain replay:** [...] `RegistryTree` + `apply_releases` / `apply_releases_12` (including atomic rollback and ramp-height no-op), `LedgerState` / `BlockStateTree` deterministic slot allocator, and chained multi-block sequences [...] checking all 5 consensus roots bit-for-bit at every block."

## Security docs — Reject reason enforcement channels (docs/security/REJECT-REASON-CHANNELS.md, informative)

- [ ] #channels-definitions {Definition passage: channel labels and scope of the table}

  > "A channel label identifies an enforcement point; it does not establish the soundness of the complete proof verifier. [...] The channel check checks that every variant is named here; it does not check the accuracy of the channel or explanation. Channels: `AIR` means a constraint in a proved component; `fold` means a constraint in the composed block proof; `proof verification` means checking a proof against its verifier key; `VK shape` means the audited operation shape committed by the verifier key; `native` means a node check. `Reserved` codes retain their ordinal but cannot arise from a canonical block."

- [ ] #channels-tx-shape-vk {Channel claims: tx shape/version reasons enforced by VK shape}

  > "`MalformedNoInputs`, `MalformedNoOutputs` | VK shape | The transaction shape requires inputs and outputs. [...] `BridgeLockInvalidOutputs` | VK shape | A version 2 lock has exactly one output. `BridgeRegisterInvalidOutputs` | VK shape | A version 3 registration has exactly one output. [...] `UnsupportedTxVersion` | VK shape and native | The decoder accepts versions 1–3; no other version has a valid operation shape."

- [ ] #channels-tx-air {Channel claims: tx reasons enforced in AIR}

  > "`TooManyInputs`, `TooManyOutputs` | AIR | Derived input and output counts are at most 32. `MalformedDuplicateInput`, `DoubleSpendInBatch` | AIR | Carried state roots prevent spending the same slot twice. `ChainedSpendNotAllowed` | AIR | Inputs must belong to the parent state. `UnknownInput` | AIR | Input membership is checked against the parent root. `BadConservation` | AIR | Input value equals output value plus derived fees and any lock or registration amount. `BadSignature` | AIR | The composed WOTS proof binds the signature to the input owner and message. `FeeBelowMinimum` | AIR | Exact conservation and fee derivation enforce the protocol fee; the base fee has a protocol floor. `IndexOutOfRange` | AIR | A recorded slot has 30 path bits and is below `2^30`. `InputSlotMismatch` | AIR | The recorded input slot holds the signed commitment in the parent state. `InputSlotConsumed` | AIR | A recorded input slot is consumed at most once in a block. `OutputSlotOccupied` | AIR | An output slot is empty in the parent state and has not been written earlier in the block. `AmountOverflow` | AIR | Amount limbs are range checked. `BelowFloor` | AIR | Each output of a transaction with at least two outputs, and the single floating change output of a version 2 bridge lock, meets `FLOOR`. `CommitmentIsEmpty` | Hash assumption | [...]"

- [ ] #channels-tx-bridge-expiry-ceiling {Channel claims: lock, expiry and ceiling reasons}

  > "`BridgeLockAmountOutOfRange` | AIR | `MIN_LOCK_AMOUNT ≤ a_lock ≤ A_MAX` (`21,084` units minimum). `BridgeLockUnregisteredChain` | AIR and fold | The lock requires membership of `chain_id` in the registry. `BridgeLockReserveMismatch` | AIR and fold | The credit equals `a_lock` and updates only the selected reserve. [...] `ExpiredTx` | AIR | The signed expiry height is at least the block height. `FeeCeilingExceeded` | AIR | The signed `fee_max` covers the realized fee plus the security fee."

- [ ] #channels-block-reasons {Channel claims: block reject reasons}

  > "`CoinbaseWrongEmission` | AIR and native | Coinbase has 1–`MAXCB` outputs; their sum equals `emission(height) + Σ sec_fee + Σ release_fee`. `InputReusedInBlock` | AIR | [...] `CoinbaseBadSalt` | AIR | The salt is derived from the bound height and coinbase output index. `BaseFeeWrong` | AIR and fold | The AIR derives the next base fee from the parent values, which the fold binds to carried state. `MaturedCountMismatch` | AIR and fold | Matured inserts correspond to the coinbase entries popped from the ring; the body parser checks their count. `ExecRootMismatch` | AIR and fold | The operation digest uses the recorded slots, binds them to Merkle paths, and equals the header root. `BodyMalformed` | VK shape and native | The body must parse under the committed operation grammar. `ReleaseAtRampHeight` | AIR | A release requires `height > AGG_LAG`. `BridgeTxNotLast` | AIR | The transaction grammar excludes a transaction after a lock or registration."

- [ ] #channels-bridge-release-registration {Channel claims: release and registration checks}

  > "These operations use separate error enums. [...] Release proof verification, effect binding, and state updates are separate checks. `BadProofOrVk`, `BadProof` | Proof verification and native | [...] `PiUnbound`, `CoinMismatch`, `StaleAnchor` | Fold and native | The verified statement binds the release amount, destination, nullifier, chain, anchor, and contract to the effect and registered parameters. `WeakConfig`, `UnknownVk`, register `EnvelopeViolation` | Native | The verifier profile and registration envelope must be supported. `BelowFee` | Fold and native | `net = gross − release_fee(gross, height) ≥ FLOOR`, where `release_fee = max(F_FEE, ⌊2 · r_bps · gross / 10^4⌋)`. `AmountRange`, `AboveMax` | AIR and native | [...] `AmountLimitExceeded` | AIR and native | [...] `BridgeProofsOverLimit` | AIR, fold, native | [...] `Unregistered`, `NotRegistered` | Fold and native | [...] `ReserveUnderflow` | AIR, fold, native | The running reserve (after same-block registrations and locks) covers the gross debit `a`. `ReplayedNullifier` | Fold and native | The nullifier is absent before insertion. register `Duplicate` | Fold and native | [...] register `FeeInsufficient` | AIR and native | Registration burns `REGISTRATION_FEE` in addition to transaction fees."

## Docs — Reject reasons and where they are enforced (docs/reject-reasons.md, informative)

- [ ] #rejectreasons-light-client-scope {Statement: proof-only clients get only in-proof rules}

  > "A light client that relies on the validity proof gets every rule enforced in the proof; a rule enforced only by the node is checked by full nodes alone. [...] The reasons are the variants of `RejectReason` and `BlockReject` in `prover/validity/src/state_machine.rs`. `ci/check_reject_channels.sh` fails if a variant is missing from this page."

- [ ] #rejectreasons-lock-amount-row {Channel row: BridgeLockAmountOutOfRange stated as F_FEE + FLOOR lower bound (differs from spec MIN_LOCK_AMOUNT)}

  > "`BridgeLockAmountOutOfRange` | AIR | `F_FEE + FLOOR ≤ a_lock ≤ A_MAX`."

- [ ] #rejectreasons-coinbase-row {Channel row: CoinbaseWrongEmission stated with F_FEE × release count (differs from spec release_fee)}

  > "`CoinbaseWrongEmission` | AIR and native | The coinbase has 1 to `MAXCB` outputs, summing to `emission(height) + Σ security fees + F_FEE × release count`."

- [ ] #rejectreasons-release-rows {Channel rows: BelowFee and ReserveUnderflow stated as gross = net + F_FEE (differs from spec ad-valorem release fee)}

  > "`BelowFee` | Fold and native | `net ≥ FLOOR`; the gross release is `net + F_FEE`. [...] `ReserveUnderflow` | AIR, fold and native | The prior reserve covers the gross debit, `net + F_FEE`."

- [ ] #rejectreasons-belowfloor-row {Channel row: BelowFloor omits v2 lock change output}

  > "`BelowFloor` | AIR | Each output of a transaction with two or more outputs meets `FLOOR`."

## Security docs — Security properties (docs/security/SECURITY-PROPERTIES.md, informative)

- [ ] #secprop-inv-supply {Invariant: INV-SUPPLY}

  > "Starting from empty genesis balances, at height $n$, $\sum_S a+\sum_Q a+\sum_c\operatorname{balance}[c]=\sum_{h=1}^{n}(\operatorname{emis}(h)-\operatorname{burned}(h))$, where $\operatorname{burned}(h)=\sum_{\mathit{tx}\in h}\operatorname{realized\_fee}+n_{v3}(h)\,\mathrm{REGISTRATION\_FEE}$. The left side counts live coins, unmatured coinbase value and per-chain reserves. Security fees and release fees transferred to coinbase are not burns."

- [ ] #secprop-inv-fixed-r {Invariant: INV-FIXED-R-INDEPENDENCE}

  > "Every transaction input in a block is authenticated against the same parent state root. An output created in a block cannot be spent in that block, and no input slot is consumed more than once in the block."

- [ ] #secprop-inv-state-capacity {Invariant: INV-STATE-CAPACITY and real-segment margin}

  > "Spent slots become reusable in the following block. `CAPACITY` therefore bounds simultaneous state occupancy, not cumulative insertions. [...] Hence the current parameter budget at `HIST_MAX_HEIGHT` is $\lfloor U/\mathrm{FLOOR}\rfloor+\mathrm{MAXCB}\cdot\mathrm{HIST\_MAX\_HEIGHT}=1{,}033{,}551{,}927<2^{30}$, leaving 40,189,897 slots. The artifact generator also requires this margin to exceed the real-segment budget of one maximum-class block, covering P3's one-block reuse delay."

- [ ] #secprop-inv-exactness {Invariant: INV-EXACTNESS (payloadRoot binding is native-only)}

  > "For a node-validated block, the header's `payloadRoot` commits to the canonical payload items. The proof binds `executionRoot` and the state, ring, registry and nullifier transitions to the header, covering maturation, transactions, releases and ring replacement. Registered anchors remain unchanged. Native validation must check `payloadRoot` against the executed body's payload; the aggregate proof alone does not establish that binding. A proof-trusting client that verifies only the chain aggregate therefore relies on native validators, or its own payload check, to bind `payloadRoot` to the executed body."

- [ ] #secprop-inv-continuity {Invariant: INV-CONTINUITY}

  > "Each block enters with its parent’s state, ring, registry and nullifier roots. The aggregate threads those roots, header identifiers, heights and cumulative work from the configured genesis values."

- [ ] #secprop-inv-peg-loss-cap {Invariant: INV-PEG-LOSS-CAP}

  > "A release from chain $c$ debits only $\operatorname{balance}[c]$, which cannot become negative. Starting from a zero reserve, cumulative gross releases, including the release fees paid to coinbase, cannot exceed cumulative locks into that chain on the same branch. The per-release gross cap is `MAX_RELEASE_AMOUNT = 1,000` coins, including the producer release fee. With at most `MAX_BRIDGE_PROOFS = 32` bridge operations per block (across up to `MAX_RELEASE_BATCHES = 4` batch release proofs), any contiguous interval of `N` blocks on one branch releases at most `N * 32,000` coins gross across all pools."

- [ ] #secprop-inv-no-replay {Invariant: INV-NO-REPLAY}

  > "A chain-separated nullifier key is inserted at most once along a forward branch. Each accepted insertion proves absence against the carried nullifier state. Only disconnect can undo an insertion. The registered foreign verifier binds each admissible burn to its prescribed nullifier."

- [ ] #secprop-signing-domains {Property: transaction signing domains}

  > "Under signature unforgeability and the transaction-hash binding assumptions, a signature for one configured `(network_id, fork_id)` pair does not authorize the transaction under a different pair. This does not prevent replay by a chain that deliberately adopts the same pair. Domain changes do not select the canonical chain or establish finality."

- [ ] #secprop-registration-immutability-permanence {Invariants: INV-REGISTRATION-IMMUTABILITY and INV-REGISTRY-PERMANENCE}

  > "Balance changes and sorted-pointer splices preserve a registered chain’s parameters and static anchor. [...] Forward transitions never delete registry entries. Disconnect reverses the mutations of the disconnected block."

## Docs — Design trade-offs (docs/design-tradeoffs.md, informative)

- [ ] #tradeoffs-full-node-reexecution {Rationale: full nodes re-execute; proofs are an accelerator, §14}

  > "Full-node native re-execution provides defense in depth so the proof system is a succinctness accelerator rather than a single point of failure. [...] Because full nodes never trust a proof over native re-execution, a proof forgery cannot steal native coins on full nodes; it only degrades instant proof-trusting light clients back to waiting for finalized re-execution."

## Docs — Making a change (docs/changes.md, informative)

- [ ] #changes-circuit-change-rotates-keys {Procedure: circuit change rotates fold keys; AIR-change classification is author's call}

  > "`ci/change.sh` refuses changes to `prover/fold` outside its tests. Whether an AIR edit in `prover/validity` changes a circuit is the author's call; if it does, use `ci/circuit.sh`. [...] A circuit change rotates the fold keys, so it needs a production bake of both networks. Several circuit changes can share one bake."

## Spec companion — design rationale (docs/spec/SPEC-COMPANION.md, informative): fees, commitments and amount encoding (§2-§4)

- [ ] #companion-precedence {Statement: companion is non-normative; spec governs}

  > "**Non-normative.** Consensus rules live in `specie-data-structures-spec.tex`. Wallet obligations live in `specie-wallet-spec.tex`. If this document and either specification disagree, the specification governs."

- [ ] #companion-floor-exemptions {Rationale passage: FLOOR application and exemptions, §2}

  > "`FLOOR = 21,000` units (`0.021` coin) is enforced on every output of transactions with two or more outputs, on the single floating change output of every version-2 bridge lock (`def:bridgelock`, `rule:validtx`), and on every bridge release's net minted coin (`def:release`). [...] `FLOOR` does not by itself bound all occupied state slots: coinbase outputs (at most two per block) and single-output version-1 consolidations or version-3 registrations are exempt from `FLOOR`."

- [ ] #companion-ffee-min-burn {Rationale passage: F_FEE and minimum burn, §2}

  > "The base fee is normalized to the 1-input, 2-output reference transaction (`VSIZE_REF = 7,527` bytes), giving realized burned fee `⌊b · vsize / VSIZE_REF⌋` for `b ≥ F_FEE` (`rule:validtx`, `rule:basefee`). Because the smallest valid transaction (1-input, 1-output consolidation) is `7,423 < 7,527` bytes, `F_FEE = 2` is the smallest integer floor at which every valid transaction burns at least 1 unit."

- [ ] #companion-release-fee-role {Rationale passage: release fee instead of base-fee burn, §2}

  > "Bridge releases do not pay dynamic `baseFee` burn; instead they pay `2 × r_bps[k]` (`8–40 bps`, floor `F_FEE = 2`) directly to the coinbase (`def:release`). That compensates miners for extra batch-witness propagation and proving work without exposing already-confirmed remote burns to sudden L1 congestion spikes."

- [ ] #companion-blake3-in-circuit {Rationale statement: outer BLAKE3 verified in-circuit, §3}

  > "**BLAKE3** computes `hashPow` and block identifiers over the serialized header and its Poseidon2 PoW digest (`def:powdigest`, `def:pow`). Proof-of-work grinding stays a standard byte hash, while the block circuit verifies the outer BLAKE3 call in-circuit."

- [ ] #companion-dual-commitments {Rationale passage: payloadRoot vs executionRoot roles, §3}

  > "A block commits to both `payloadRoot` and `executionRoot` because they serve different layers. `payloadRoot` commits to the full relayed wire payload—coinbase, transactions, releases, and batch-witness SHA-256 digests—allowing full nodes to authenticate exact wire downloads using standard SHA-256 and later prune large `Π_meta` witness bytes [...]. `executionRoot` is a Poseidon2 Word fold over the block's state-transition leaves (ops `0..5`), allowing the block proof and bridge-block proof to weld their shared operations without evaluating SHA-256 inside the transition circuit."

- [ ] #companion-h2-restrictions {Rationale passage: bare h2 collisions and restriction, §3}

  > "Domain tags separate distinct consensus roles. The live state tree `S` and the coinbase maturity ring `Q` are exceptions whose leaves and internal nodes use bare `h₂` outputs; both trees are fixed-depth and position-addressed, so leaves and internal nodes cannot be confused. Because `h₂` truncates an invertible 24-lane permutation to twelve lanes, freely chosen inputs admit collisions by choosing distinct omitted output halves and inverting the permutation. The consensus specification therefore restricts every `h₂` call to a domain-tagged preimage, a fixed Merkle depth and position, or a fixed structured preimage."

- [ ] #companion-two-limb-amounts {Rationale passage: two-limb amounts, native encoders must reject, §4}

  > "An amount is encoded as two 16-bit limbs inside a Word because a 32-bit unsigned value does not fit a single 31-bit KoalaBear field element. Range-checking each limb to `[0, 2¹⁶)` enforces `a ≤ A_max = 2³² − 1` and prevents field wrap in arithmetic sums. `amount_word(a)` is defined only for `a ≤ A_max`. Native encoders must reject out-of-range amounts rather than masking upper bits."

## Spec companion — design rationale (docs/spec/SPEC-COMPANION.md, informative): state, ordering, capacity, coverage and bridge (§6-§12, Part II)

- [ ] #companion-allocator-state {Rationale passage: S has no allocator state; IMTs i_next checked in-circuit, §6}

  > "Explicit placement applies to `S` only. Producer slot-allocation policy on `S` [...] is local policy; consensus accepts any placement satisfying P1–P9, so `S` carries no consensus allocator state. By contrast, the bridge registry and nullifier indexed Merkle trees allocate leaves strictly append-only at their off-root next indices `i_next`, which are checked in-circuit (`def:bridgeimt`, `def:bridgeallocation`)."

- [ ] #companion-ring-maturity {Rationale passage: ring pop and first-spendable height, §6}

  > "A coinbase created at height `h` pops from slot `h mod 128` into `S` during block `h + 128`; because transactions validate against the parent state root (`rule:indep`), it is first spendable at height `h + 129`. Coinbase salts are fixed deterministically from `(height, output_index)` (`rule:cbsalt`) so miners cannot grind coinbase commitments and matured insertions remain verifiable from height and output order alone."

- [ ] #companion-no-intra-block-chaining {Rationale passage: intra-block spend chaining prohibited; digest omits last amount, §7}

  > "Block proving cost scales with real signatures and real state segments rather than per-transaction caps (`def:capclass`), while intra-block spend chaining is prohibited (`rule:indep`), so deeper consolidation proceeds across blocks. The signed digest folds only the real inputs and outputs (`def:digest`), omitting the last output's amount so floating change absorbs base-fee changes up to `fee_max` without re-signing."

- [ ] #companion-bridge-suffix-rationale {Rationale passage: bridge suffix and same-block visibility, §7}

  > "Bridge operations are capped at `MAX_BRIDGE_PROOFS = 32` per block and proven by a dedicated sequential bridge-block circuit (`def:chainagg`, `rule:transition`). Requiring version-2 locks and version-3 registrations to form a contiguous suffix of the block's transaction list (`rule:bridgeposition`) lets the block circuit slice out the bridge operations cleanly and lets registrations and locks apply in transaction order before releases—so a same-block registration or lock is immediately visible to later bridge operations in the same block."

- [ ] #companion-capclass-rationale {Rationale passage: L_cap vs L and matured inserts, §8}

  > "Because the recursive fold verifies fixed block-wrapper verifying keys, blocks cannot take arbitrary trace heights. [...] Class selection (`L_cap`): A class-`c` block wrapper admits at most `c` signatures and `8c − 1` real segments (`S_real = S_fee + n_matured`). Using `L_cap = max(N_sig, ⌊S_real / 8⌋ + 1)` ensures that `S_real = 8c` maps above class `c` rather than accepting a block with one segment too many to prove. Automatic matured-coinbase inserts (`n_matured`) are included in `S_real` so every natively accepted block fits its proving class. Base-fee steering (`L`): [...] `L = max(N_sig, ⌈S_fee / 8⌉)`, deliberately excluding `n_matured` (`rule:basefee`)."

- [ ] #companion-agg-lag-rationale {Rationale passage: AGG_LAG and no native-only fallback, §9}

  > "A block at height `N > 6` cannot activate until the node holds a verified chain aggregate covering height at least `N − 6` on the same branch (`rule:aggproof`). [...] Missing coverage defers activation without marking the block permanently invalid, so transient prover delays do not condemn honest chains; at the same time, there is no native-only fallback, keeping full nodes and proof-trusting clients on the same provable chain. [...] Releases are invalid at heights `h ≤ 6` (`rule:releaseheight`) because coverage begins once `h − AGG_LAG ≥ 1`."

- [ ] #companion-bridge-bypass-rationale {Rationale passage: conditional bridge bypass, §9}

  > "Most blocks carry no bridge operations (`bridgeOpDigest = 0¹²`). Rather than proving an empty bridge transition on every block, the chain aggregate derives a binary selector `bridge_sel = (bridgeOpDigest ≠ 0¹²)` deterministically in-circuit. When `bridge_sel = 0`, the bridge-block proof is bypassed and registry/nullifier roots pass through unchanged; when `bridge_sel = 1`, the bridge-block proof and any `Π_meta` release proofs must verify. Because the prover cannot choose `bridge_sel`, soundness rests on zero-preimage resistance of the 12-limb (~372-bit) Poseidon2-w24 `bridgeOpDigest` fold."

- [ ] #companion-hist-occupancy {Rationale passage: history peak occupancy from count bits, §9}

  > "Peak occupancy is determined strictly from the bits of the leaf count `n` rather than testing peaks for zero, preventing a zero-valued hash from corrupting carry propagation."

- [ ] #companion-release-checks-and-order {Rationale passage: per-batch release checks and sequential order, §11}

  > "Per release batch [...] Specie checks: Registration of `chain_id` and parameter binding against the five committed registration Words; Verification of the batch release proof under the chain's committed wrap-VK and the frozen release envelope, binding `chain_id`, `anchored_head`, `burn_contract`, `batch_digest`, and `b_cnt`; Batch atomicity [...]; Sequential no-replay against the chain-separated nullifier tree [...]; Sequential reserve sufficiency (`balance[chain_id] ≥ a`), per-release gross cap `a ≤ MAX_RELEASE_AMOUNT` (`1,000` coins), and net dust bound `net = a − release_fee(a, h) ≥ FLOOR`. Each release derives `s = h₂(nf, [DOM_BRIDGE_SALT, 0¹¹])` and materializes an ordinary spendable coin `commit(net, dest_owner, s)`. Replay protection comes from the nullifier tree, not from salt uniqueness."

- [ ] #companion-destination-lock-leaf {Informative guide: destination verifies lock leaf via bridgeOpDigest, Part II}

  > "Opens `bridgeRoot`. Recomputes `bridgeOpDigest = fold(0¹²; leaf_0, ..., leaf_{k-1})` over the supplied `1 ≤ k ≤ 32` bridge execution leaves in canonical block order, and verifies `bridgeRoot = h₂(bridgeStateRoot, bridgeOpDigest)`. [...] Recomputes `mint_commitment`, `lock_word`, `pair = h₂(lock_word, mint_commitment)`, and `leaf = h₂([3, tx_index, 0¹⁰], pair)`, and checks that `leaf` matches one of the revealed leaves folded into `bridgeOpDigest`. That single match binds `a_lock`, `chain_id`, `mint_selector`, `dest`, and `nonce` to the attested block."

- [ ] #companion-reserved-wire-fields {Rationale passage: reserved registration/registry fields are inactive, §11}

  > "**Reserved wire fields.** The registration record encodes `recovery_rule`, `staleness_window`, and `envelope_version = 1`, and registry leaves carry `mono` and `last_advance_height` initialized to zero (`def:registry`, `def:register`). These fields are reserved and inactive: `anchor_state` stays fixed at `anchor_genesis` (`rule:staticanchor`), `envelope_version` must equal `1`, and `RELEASE_EPOCH_CAP` is disabled (`UNLIMITED`)."

- [ ] #companion-release-salt-and-replay {Rationale passage: released-coin salt derivation; replay protection from nullifier tree, §11}

  > "Each release derives `s = h₂(nf, [DOM_BRIDGE_SALT, 0¹¹])` and materializes an ordinary spendable coin `commit(net, dest_owner, s)`. Replay protection comes from the nullifier tree, not from salt uniqueness. Bridge operations in a block apply sequentially in canonical order (`rule:transition`): locks and registrations execute in transaction order before releases, so a same-block registration or lock is visible to later bridge operations in the same block."

- [ ] #companion-futuretime-bodysize {Rationale passage: future-time is an activation gate; transport framing cap in addition to MAX_PAYLOAD, §12}

  > "`rule:futuretime` makes the local-clock bound (`MAX_FUTURE_BLOCK_TIME = 7,200` seconds) a temporary activation gate rather than permanent invalidity. Full nodes may also apply a transport framing cap in addition to the consensus `MAX_PAYLOAD` body limit (`rule:bodysize`)."

## Paper — A verified algebraic model of block execution (docs/papers/specie-block-validity.tex, informative): soundness, completeness and body sections

- [ ] #bvpaper-intro-correspondence {Introduction: proof has ledger meaning only insofar as constraints capture rules, §Introduction}

  > "Its block circuit encodes a single transition as polynomial constraints on a table of field elements, the execution trace. A proof that such a table exists has a ledger interpretation only to the extent that the constraints capture the consensus rules. [...] Section~\ref{sec:sound} proves that a satisfying trace yields a valid transition under explicit hypotheses on the parent state, cryptography and witness. The node's checks enter here because identifying the transactions in the trace with those in the block requires decoding the serialized body and checking its commitment against the header. Section~\ref{sec:complete} proves the converse under its own hypotheses by constructing a trace for a valid block, with public inputs fixed by the header, body and parent state."

- [ ] #bvpaper-soundness-theorem {Theorem statement: soundness C ∧ N ∧ A ⇒ ValidBlock, §sec:sound}

  > "Write \(C(t,b)\) for the ComponentProofs premise, which comprises the modeled block constraints, signature layouts and links to public header data and state roots on trace \(t\). Write \(N(b)\) for the 21 fields of NativeChecks. All remaining hypotheses of the theorem form \(A(t,b)\) [...]. These include authentication of the parent, the bridge transition, cryptographic and trace conditions, and several facts the node checks directly. For example, the theorem takes nonzero output commitments as a separate hypothesis in \(A\). The Lean theorem validBlock_native_from_field_events gives \(\forall t,\ C(t,b)\land N(b)\land A(t,b)\Longrightarrow \mathrm{ValidBlock}(b)\)."

- [ ] #bvpaper-execution-digest-identification {Passage: execution digest identifies body ops; collision exclusion, §sec:sound}

  > "A Merkle path authenticates the spent coin's slot against the parent root. The header's \emph{execution digest} hashes the ordered block operations, including their slot numbers. Because the theorem excludes hash collisions between different operation lists, a matching digest identifies the deletions and insertions recorded in the body."

- [ ] #bvpaper-authorization-digest {Passage: circuit-side signed digest and expiry/ceiling checks, §sec:sound}

  > "For spends, locks and registrations, the Rust circuit hashes the fee ceiling, expiry, network and active fork with the signed input, output and bridge data. The signature component verifies each input signature against the message expanded from that digest [...]. At the start of each transaction, the Rust block circuit checks that the block height is at most the signed expiry height. At the end, it checks that the sum of the realized and security fees is at most the signed fee ceiling."

- [ ] #bvpaper-proof-alone-insufficient {Passage: proof alone does not bind body transaction at index to trace limits, §sec:sound}

  > "Changing only the fee ceiling or expiry leaves the list of executed operations unchanged. Both limits enter the signed message. The header identifier commits to the execution digest and to a separate hash of the block contents, the payload root. The composed circuit takes that root from the header. Under the specification, the node parses the body and checks its payload root against the header. [...] Identifying a particular body transaction requires matching its index. The proof alone does not establish that the transaction at that index in the committed body carries the trace's signed limits. For the serialized transaction, the block validity theorem uses the node's checks on its signature (wire_sig), expiry and combined fees."

- [ ] #bvpaper-completeness-theorem {Theorem statement and hypotheses: completeness ValidBlock ⇒ ∃ trace, §sec:complete}

  > "For block \(b\), let \(u(b)\) be its prescribed public inputs, including both state roots. Write \(M_{c(b)}\) for the Lean model of the constraints in the smallest capacity class that fits \(b\). The single-block theorem applies at 32-bit heights where the active fork identifier is zero (hfork). It assumes that the payload length assigned to the block's serialized words equals the protocol's virtual size computed from the decoded body (hpay). Under these and the stated conditions on slots, decoding, signatures and protocol parameters, Lean proves \(\mathrm{ValidBlock}(b)\Longrightarrow \exists\,t\;M_{c(b)}(t,u(b))\). [...] Its conclusion concerns the modeled constraints."

- [ ] #bvpaper-parent-measurements-bound {Passage: parent fee measurements must be < p, §Extending a valid history}

  > "These two parent measurements appear as public field elements. To represent their integer values exactly, the history theorem requires the particular parent body \(b_p\) to satisfy \(\mathrm{payloadVBytes}(b_p)<p,\ \mathrm{feeLoad}(b_p)<p\). When \(b_p\) is the preceding validated body, its validity and the protocol formulas give both bounds."

- [ ] #bvpaper-empty-leaf-segments {Passage: non-S segments authenticate an empty leaf; free-slot premise, §Paths to empty leaves}

  > "New coinbase outputs, the bridge operation of a lock or registration, and padding leave the spendable tree unchanged. In each case the Rust circuit authenticates an empty leaf against the current root before and after the step. Lean selects the leaf by classical choice. Consecutive padding segments can share it. The history theorem assumes \(L+4096<2^{30}\), where \(L\) counts occupied parent slots. Each of the block's at most 4,095 operations can fill at most one slot, so a free leaf exists after every step."

- [ ] #bvpaper-class-segments {Passage: per-class real-segment capacities, §sec:equations}

  > "We ran the Rust extractor again at the production tree depth of 30. Each class uses 32 rows per segment. Classes 128, 256 and 512 have room for 1,023, 2,047 and 4,095 real segments, respectively. The fee and issuance rules were enabled in all three tests."

- [ ] #bvpaper-extraction-gaps {Passage: equations not covered by trace comparison; out-of-scope mechanisms, §sec:equations}

  > "Another 4,300 define the 215 cells in each of twenty Poseidon2 permutations. The remaining 29 concern coinbase commitments, fee accounting and the output count of a lock. The four-trace comparison covers neither of these last two groups. To reduce trace width in production, the deployed block circuit shares eight physical Poseidon2 lanes across these twenty logical hash invocations on mutually exclusive rows (and omits one unconsumed hash window). We prove in Lean that a trace satisfies the packed production constraints if and only if it expands to a satisfying trace of the unpacked model [...]. Separate proof-system mechanisms, such as table lookups, arguments that two columns contain the same entries in a different order, and proofs of values of committed polynomials, lie outside this comparison."

- [ ] #bvpaper-decoder-aeneas {Passage: Aeneas-translated decoder correspondence and remaining premise, §Decoding the block body}

  > "We used Aeneas to translate the Rust code that reads the coinbase total and individual reward outputs into Lean. The serialized field named emission carries the total, including transaction security fees and the ad valorem fee for each bridge release. [...] The theorem takes agreement on parsing the rest of the body as a separate premise."

- [ ] #bvpaper-release-sole-premise {Passage: release acceptance premise in reference history, §Which bridge operations the examples cover}

  > "The height-132 application derives release acceptance for the decoded withdrawal. It establishes that the reserve funded by the lock covers the gross amount and that the nullifier is unused. The state transition debits the reserve and records the nullifier to prevent a second withdrawal. The sole premise for release acceptance is that the foreign burn proof verifies under the identified key for the stated burn."

## Paper — A verified algebraic model of block execution (docs/papers/specie-block-validity.tex, informative): findings

- [ ] #bvpaper-findings-bridge-rules {Findings: lock outputs, bridge suffix, minimum lock (rules amended to match circuit), §Findings}

  > "The completeness proof exposed three omissions in the formal ledger rules. First, the rules allowed a lock with no ordinary outputs. The circuit requires exactly one. [...] Second, the circuit requires lock and registration transactions to form a contiguous suffix of the block's transaction list (with at most 32 combined bridge operations per block, including releases). Third, a lock must fund both the terminal ad valorem release fee and a released coin worth at least 21,000 units, giving a minimum lock of 21,084 units (with its change output also meeting the 21,000-unit floor). We amended the formal validity rules in all three cases. The C++ node enforces all three rules."

- [ ] #bvpaper-limbwise-sums {Finding: public amount totals are limb-wise; consumer must recombine in 64-bit, §Signatures and amount totals}

  > "For inputs and outputs separately, the circuit publishes \(L_a=\sum_i\ell_i\) and \(H_a=\sum_i h_i\). The witness builder had summed the amounts first and then split the total. For amounts 65,535 and 1, both high parts are zero, so the circuit expects \((65{,}536,0)\). Splitting the total instead gives \((0,1)\). Both pairs represent the same integer, but the circuit checks the two entries individually. A consumer recovers the total as \(L_a+2^{16}H_a\) using 64-bit integer arithmetic. In particular, \(L_a\) can exceed 65,535. It must be used in full. [...] The largest class has 4,095 segments, so either sum is at most \(4{,}095\cdot65{,}535=268{,}365{,}825<p\)."

- [ ] #bvpaper-realized-fee-bound {Finding: in-circuit realized-fee division and 32-bit quotient bound, §Signatures and amount totals}

  > "Let \(B\) be the base fee rate, \(v\) the transaction's virtual size and \(f\) its realized fee. At the end of the transaction the circuit checks \(Bv=7{,}527f+r\) with \(0\le r<7{,}527\) using byte arithmetic with carries. It reconstructs each of the two limbs of \(f\) from 16 Boolean bits. Thus the product \(Bv\) may exceed \(2^{32}-1\), but a transaction whose fee quotient exceeds that bound cannot satisfy the equations."

- [ ] #bvpaper-conservation-carry {Finding: in-circuit conservation via limb residuals and bounded carry, §Signatures and amount totals}

  > "Let \(d_0,d_1\) be the low and high input sums after subtracting the corresponding output and fee limbs, including any bridge term. The balance equations are \(d_0=2^{16}q,\ d_1=-q\). The circuit represents \(q+64\) by 16 Boolean bits and sets the upper nine to zero on the transaction's final row. Hence \(-64\le q\le63\). There are at most 32 input terms and at most 35 terms to subtract (32 outputs, two fees and one bridge term). Thus \(\lvert d_i\rvert\le35(2^{16}-1)\). [...] Multiplying the high equation by \(2^{16}\) and adding the low equation gives exact conservation, even when the total input value exceeds \(p\)."

## Paper — A verified algebraic model of block execution (docs/papers/specie-block-validity.tex, informative): appendix field tables and Appendix A obligations

- [ ] #bvpaper-fields-native-only {Appendix table excerpt: fields resting only on native premise N}

  > "height, prev, version, pow, difficulty, time | N | The header extends its parent and meets the version, proof-of-work, difficulty and timestamp rules. parses, payload, size, capacity | N | The body decodes, matches the header commitment and fits the byte and operation limits. [...] ring_root | N | The header commits to the updated ring by N.ring_root. [...] releases, bridge, bridge_root | A | The bridge premise NB gives acceptance of each release, the change in bridge state and its resulting root. release_height, release_amounts, execution_root | N | Release timing and amount bounds, and the digest of the operations in the body. [...] expiry, fee_ceiling | N | Inclusion meets the signed expiry. Realized and security fees together stay within the signed ceiling. [...] authorized, lock_chain, register_chain | N | Signatures on decoded transactions, the lock's mint data and the chain identifier derived at registration."

- [ ] #bvpaper-fields-cna-rows {Appendix table excerpt: block/tx fields proved from C, N and A jointly, Table tab:fields}

  > "cb_count, cb_amounts, cb_salt, cb_emission | C,N,A | Coinbase and ring constraints give the count, amount ranges and salt. Issuance also uses the fee formulas and a native count of bridge operations. [...] txs, no_reuse, no_double_write, inserts_empty, bridge_count, bridge_position | C,N,A | Each transaction is valid. Ordered slot checks exclude repeated spends and writes and require empty insertion slots. Combined bridge operations stay within 32 per block, and bridge transactions form a contiguous suffix. [...] state_root | C,N,A | The authenticated paths and the execution digest link the computed state root to the header. next_state, ring | None | The state and ring updates hold by definition. [...] n_in, n_out, amounts, lock_amount | C,N,A | Input and output counts, amount bounds and the minimum that a lock must retain after its release fee. expiry, fee_ceiling | N | Inclusion meets the signed expiry. Realized and security fees together stay within the signed ceiling. floor, conservation | C,N,A | [...] slots_in_range, inputs_exist, inputs_distinct, outputs_empty, outputs_distinct | C,N,A | Merkle paths establish slot contents. The execution digest identifies their order and placement, subject to the slot bound and collision exclusions. authorized, lock_chain, register_chain | N | Signatures on decoded transactions, the lock's mint data and the chain identifier derived at registration."

- [ ] #bvpaper-nativechecks-table {Appendix table: the 21 NativeChecks fields and their predicates, Table tab:native}

  > "height, prev, version, pow, difficulty, time | The child names its parent, advances the height and meets the version, proof-of-work, target and median-time rules. parses, payload, size, capacity | The body decodes to the stated fields, matches its commitment and fits the byte and operation limits. ring_root, execution_root | Updating the maturity ring gives the header's ring root. The digest of the ordered block operations matches the header. release_height, release_amounts, bridge_ops | A release requires a block height above the protocol's lag threshold. Its gross amount obeys both A_MAX and the 1,000-coin cap, its net equals gross minus the height-dependent release fee and clears the output floor, and combined bridge operations stay within 32 per block. tx_nonempty, wire_sig, head_rules | Transactions have inputs and ordinary spends have outputs. Each input signature verifies on the decoded message. The node checks expiry, the ranges of the signed fields and the combined fees against the signed ceiling. lock_chain, lock_amount, register_chain | The decoded mint data have the required encoding and give the claimed commitment. Lock amounts are in range. The registration parameters give the stated chain identifier."

- [ ] #bvpaper-def82-binding-note {Appendix note: N supplies limit checks; Def 8.2 requires proof to bind them; payload validation belongs to node}

  > "For authorized, expiry and fee_ceiling, \(N\) supplies the node's signature and limit checks on the decoded transaction. Definition~8.2 requires the composed proof to bind the executed effects to the signed digest, verify the signature and enforce the limits in that digest. Validation of the serialized body's payload root belongs to the node (Section~8.1 of~\cite{specie})."

- [ ] #bvpaper-layout-key-binding {Appendix A item 1: key must bind circuit layout; public inputs identify domain}

  > "Circuit layout and private values. The class fixes the trace size and the rows for each signature and each step in its hash computations. The key must bind this layout. Public inputs identify the height, signing domain (network and active fork identifiers), state roots and execution digest. [...] The theorem requires the block and signature premises to hold on the same trace. Section~\ref{sec:trace-comparison} tests their Rust composition on one signed spend. General correspondence between the modeled signature component and its implementation lies outside that test."

- [ ] #bvpaper-signature-same-trace {Appendix A item 1: block and signature premises must hold on the same trace; signature component correspondence untested in general}

  > "The declared block theorem separately takes \fld{hS}, the WOTS+ machine and layout premises, and batch facts used to construct the signature-verification verdict. The deletion proof itself derives its signature-root relation from \(C\). The Rust comparison in Section~\ref{sec:equations} covers the block component. The theorem requires the block and signature premises to hold on the same trace. Section~\ref{sec:trace-comparison} tests their Rust composition on one signed spend. General correspondence between the modeled signature component and its implementation lies outside that test."

- [ ] #bvpaper-matured-pairing {Appendix A item 2: node pairs matured commitments with slots}

  > "Parent state and matured coins. Coin data must hash to the authenticated ring commitments, and state values must use the prescribed encodings. The node pairs maturing commitments with their destination slots in order after checking the two lists have equal length. Lean shows this gives the required matured list and count recorded in \(A\) as Mat. Coinbase salts and registered chain identifiers must follow their protocol derivations."

- [ ] #bvpaper-collisions-signing-history {Appendix A item 3: hash-collision exclusions and signing-history premise}

  > "The theorem excludes hash collisions on this execution's coin commitments, state and ring paths, signed messages, operations, bridge data and intermediate hashes of owners, messages, locks and signature data. The separate authorization result uses a signing history. [...] In Lean, \fld{signed} relates an owner root to a message and records no leaf index. The \fld{no_forgery} premise assumes that verified trace messages for an input owner belong to that owner's signing history. Lean gives neither a reduction to WOTS+ security nor a numerical forgery bound. The node checks the coinbase output count and amount bounds."

- [ ] #bvpaper-empty-marker {Appendix A item 4: nonzero commitment exclusions and who enforces them}

  > "The empty marker. Zero marks an empty leaf. The theorem requires nonzero commitments for inputs, releases, transaction outputs, coinbase outputs and bridge mints. All five exclusions belong to \(A\). The node rejects zero transaction and coinbase output commitments. It also rejects a zero release commitment when inserting the released coin at its recorded slot. For a lock, the node derives the mint commitment from its opening. The theorem separately assumes that this hash is nonzero."

## Paper — A verified algebraic model of block execution (docs/papers/specie-block-validity.tex, informative): appendix occupancy bound, Lean listings and spend rules

- [ ] #bvpaper-occupancy-weight-bound {Appendix derivation: occupied-slot weight bound, §app:occupancy}

  > "Consider a history from the empty genesis state with the main network's parameters. Let \(F=21{,}000\) be the minimum output value enforced on multi-output transactions and on the change output of every bridge lock. Assign weight \(\max(F,v)\) to each coin of value \(v\). Let \(W_h\) be the sum of these weights over spendable coins and immature rewards, plus the value held in bridge reserves after block \(h\). Every occupied slot holds one spendable coin, so the number \(L_h\) of occupied slots satisfies \(F L_h\le W_h\). [...] Realized transaction fees and registration fees (210,000 units each) are burned [...]. Because every bridge lock's change output meets \(F\), locking adds no weight premium [...]. A release pays its output (which meets \(F\)) and its ad valorem fee from the reserve, adding no weight [...]. At the maximum security-fee rate of 20 basis points, the increase in weight, including the fee, is at most \[ F+\lfloor x/500\rfloor-\max(F,x)\ \le\ 42. \] A block has at most 512 inputs, and each transaction uses at least one [...]. The per-block increase above scheduled issuance is therefore at most \(2F+512\cdot42=63{,}504\)."

- [ ] #bvpaper-occupancy-horizon {Appendix result: free-slot premise holds to parent height 16,777,214, §app:occupancy}

  > "\[ L_h\ \le\ \left\lfloor\frac{U_h+63{,}504\,h}{F}\right\rfloor . \] At parent height \(16{,}777{,}214\), cumulative issuance is \(20{,}999{,}947{,}480{,}000\) units. The bound leaves at least \(23{,}010{,}030\) slots free. In particular, \[ L_h+4{,}096\ \le\ 1{,}050{,}735{,}890 < 2^{30}. \] Both height and cumulative issuance are nondecreasing, so the same strict inequality holds at all earlier parent heights under these rules. [...] At later heights within the theorem's 32-bit range, completeness still requires the free-slot premise."

- [ ] #bvpaper-lean-assumptions-A {Appendix: definition of A(t,b) and NativeChecks fields, §app:lean ¶The assumptions in the soundness theorem}

  > "Let \fld{C} be the evidence of \fld{ComponentProofs} for this trace. It supplies the block constraints, signature layouts and links to public header data and state roots. The 21 predicates in \(N(b)\) are the fields of \fld{NativeChecks}. Node checks cited in Table~\ref{tab:fields} can also supply hypotheses in \(A\), including \fld{Mat}, \fld{no_zero_coinbase} and \fld{no_zero_output}. [...] The segment bound \fld{hsegs2} (at least two segments) already implies \fld{hsegs} (at least one). For example, \fld{NB} requires acceptance of every release, the prescribed bridge transition and agreement with the header's bridge root. The type of \fld{NI} refers to \fld{C.block}, the block constraints for this same trace." Table: "Parent, bridge, protocol formulas and ring update | NB V F RW; Trace dimensions, protocol constants and signing domain | hsegs hsegs2 hcap hamax hmaxio hfloor hdom hlast hda hregfee hmaxcb hffee; Matured coins and ring invariant | Rm inv Mat; [...] Hash, message and state-root functions | same_hash same_txMessage tree_is_merkle; Field collision exclusions and coinbase conditions | no_leaf_field no_commit_field no_out_commit_field NI RA NE; Signing-history exclusion of the field-event theorem | no_forgery; Nonzero coin and mint commitments | no_zero_commit no_zero_release no_zero_output no_zero_coinbase no_zero_mint; Coinbase salts, state encoding and registration identifier | hsalt RC hst"

- [ ] #bvpaper-lean-soundness-param-pins {Lean listing: soundness declaration pins protocol constants and signing domain, §app:lean ¶Soundness (validBlock_native_from_field_events)}

  > "(hsegs : 0 < segs) (hsegs2 : 2 ≤ segs) (hcap : Q.CAPACITY = 1073741824) (hamax : Q.A_MAX = 4294967295) (hmaxio : Q.MAX_INPUTS = 32 ∧ Q.MAX_OUTPUTS = 32) (hfloor : Q.FLOOR = 21000) (hdom : Q.DOM_DIGEST = 1397773400) (hlast : Q.DOM_LAST_OUTPUT = 1279349588) (hda : Specie.Protocol.DomainAgrees (height := hdr.height) t Q) (hregfee : Q.REGISTRATION_FEE = 210000) (hmaxcb : Q.MAXCB = 2) [...] (RW : RingWelds t PZ hdr ctx.parent.ringRoot ctx.ring (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c)))) [...] (NI : ¬ InnerFoldEvent C.block) [...] (hffee : Q.F_FEE = 2)"

- [ ] #bvpaper-lean-soundness-native-args {Lean listing: NativeChecks instantiation in soundness (ring depth 7, decodeCheckedWire), §app:lean ¶Soundness}

  > "(C : ComponentProofs t segs h n E PZ bhdr hdr ctx.parent.stateRoot) (N : NativeChecks Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId (decodeCheckedWire base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot ReleaseAccepted ctx hdr body) (NB : NativeBridge BridgeStep bridgeRoot ReleaseAccepted ctx hdr body bridge') (V : ValidParent Q H headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) (RingModel.ringRootM 7 PZ) bridgeRoot ctx st hdr) [...] (tree_is_merkle : ∀ s : State, H.treeRoot s = Specie.Machines.Merkle.merkle PZ 30 s)"

- [ ] #bvpaper-lean-soundness-conclusion {Lean listing: soundness conclusion ValidBlock ∧ RingInv, §app:lean ¶Soundness}

  > "In \fld{Specie.Block.BlockFromFieldEvents}, the conclusion gives \fld{ValidBlock} for the state obtained by execution and \fld{RingInv} for the updated reward ring. [...] ValidBlock Q H (Specie.Block.NativeBlock.NativeVerifyAtMsg PZ E) headerId (Specie.Machines.DecodeRefinement.decodeCheckedBody base) PoWValid (RingModel.ringPopM 7) (RingModel.ringStepM 7) (RingModel.ringRootM 7 PZ) BridgeStep bridgeRoot ReleaseAccepted ctx st hdr body (Specie.Protocol.ExecLink.nextState H st body) (ringNext 7 ctx.ring hdr.height (body.coinbase.map (fun c => commit H c))) bridge' ∧ RingInv H (coinsNext 7 coins hdr.height body.coinbase) (ringNext 7 [...])"

- [ ] #bvpaper-spend-authorization-attested {Appendix theorem: ordinary-spend authorization from proof, §app:spend-attestation}

  > "Fix an ordinary spend \(x\) at index \(k\) in the decoded body and an input \(i\) of \(x\). Write \(x[f,e]\) for \(x\) with fee ceiling \(f\) and expiry \(e\), and \(m(f,e)\) for its signing message at block height \(h_b\). Let \(r\) be the realized fee at the header's base fee and \(s\) the security fee on the sum of the inputs at \(h_b\). The ordinary-spend case of \fld{authorized_attested} gives \[ \exists f,e,\sigma,\ \mathrm{SigVerify}(i.\mathrm{owner},m(f,e),\sigma) \land \mathrm{signed}(i.\mathrm{owner},m(f,e)) \land r+s\le f \land h_b\le e \land 0\le f\le Q.\mathrm{A\_MAX} \land e\le Q.\mathrm{A\_MAX}. \] [...] Of the native checks the spend proof reads only \fld{tx_nonempty} and \fld{execution_root}. [...] The block validity proof takes authorization of the serialized spend directly from \fld{wire_sig}."

- [ ] #bvpaper-lean-completeness-premises {Lean listing: completeness corollary premises (fork id 0, parent base fee ≥ 2, payload length formula, u32 ranges), §app:lean ¶Completeness for one block}

  > "(F : CapacityFormula H) (hmax : Q.MAX_BLOCK_LOAD = 512) (hmaxcb : Q.MAXCB ≤ 2) [...] (hfree : ∀ j, ∃ i, i < 2 ^ 30 ∧ Specie.Machines.WitnessFold.liveBefore H body st j i = Specie.Machines.LockAuth.ZERO) [...] (hu32 : ∀ (k : Nat) (tx : Specie.Protocol.Tx Sig), body.txs[k]? = some tx → tx.expiry ≤ 4294967295) (hhpos : 0 ≤ hdr.height) (hhmax : hdr.height ≤ 4294967295) (hbf0 : 0 ≤ hdr.baseFee) (hbf1 : hdr.baseFee ≤ 4294967295) (hpbf : 2 ≤ ctx.parent.baseFee) (hmat2 : body.matured.length ≤ 2) (hpay : H.payloadLen body.words = 13 + (1 + (if 2 ≤ body.coinbase.length then 1 else 0)) * 56 + (body.txs.map (fun tx => 19 + 156 * (if tx.kind.version = 2 then 1 else 0) + 200 * (if tx.kind.version = 3 then 1 else 0) + 7300 * (tx.inputs.length : Int) + 104 * (tx.outputs.length : Int))).sum + 152 * (body.releases.length : Int)) (hpr : PubRangePremises H ctx.parent ctx.parentBody body A0) (hnetid : 0 ≤ Q.netId ∧ Q.netId ≤ 4294967295) [...] (hleaf : ∀ r, 0 ≤ (...sigAt ...).leafIndex ∧ (...).leafIndex < 2 ^ 16) (hdom : Q.DOM_DIGEST = 1397773400) (hfork : Q.forkIdAt hdr.height = 0) [...] (hsw : ∀ owner m sig, SigVerify owner m sig → Specie.Protocol.SigVerifyInst.VerifyReconstructed Specie.Poseidon2.PZ owner m (sw sig))"

- [ ] #bvpaper-lean-completeness-conclusion {Lean listing: completeness conclusion — class of capLoad and ModPremises, §app:lean ¶Completeness for one block}

  > "The following corollary of \src{formal/Specie/Block/ClassComplete.lean}{\fld{modPremises_of_valid}} gives the constraints directly for the selected class \fld{C} and permutation inputs \fld{wired}. For those same witnesses, the source theorem gives an implication whose premise is the fieldless structure \fld{ClassCarried}. Applying it to the empty constructor proves the conclusion below. [...] ∃ C, classOf (capLoad H body) = some C ∧ ∃ wired : Nat → Nat → Specie.Poseidon2.St, ModPremises (tB (classT C) (classSegs C) classH C H ctx.parent hdr body (auxOf Q hdr.height H body ctx.parentBody A0) pl ld sel [...])"

- [ ] #bvpaper-spend-rules-lean {Definition: inputs_exist and authorized spend rules, §app:rules}

  > "In the two spend rules from Section~\ref{sec:model}, \fld{st} is the parent slot map, \(Q\) supplies the protocol parameters and \(H\) supplies the cryptographic operations. inputs\_exist : \(\forall\) i \(\in\) tx.inputs, st i.slot = commit H i.coin; authorized : \(\forall\) i \(\in\) tx.inputs, SigVerify i.coin.owner (message Q height H tx) i.sig"

## Paper — Security of the reserve ledger (docs/papers/specie-security.tex, informative)

- [ ] #secpaper-payloadroot-native {Passage: aggregate does not re-hash wire body; payloadRoot native}

  > "Each block header commits to payloadRoot (RFC-6962 SHA-256 over coinbase, transaction, matured-slot and release leaves), executionRoot (Poseidon2 MD-fold over canonical executed operations), and the post-block roots of \(S\), \(Q\), \(R\) and \(N\). The block circuit welds executionRoot and all four state transitions to the header. Because the aggregate proof does not re-hash the raw wire body into payloadRoot, validating nodes enforce payloadRoot equality natively; light clients that do not fetch bodies do not obtain body-to-execution equality from the aggregate alone."

- [ ] #secpaper-boundary-obligations {Passage: boundary obligations (proof soundness, key provenance, acceptance path, native checks, wire decoding)}

  > "Proof-system soundness. That an accepted recursive proof implies a satisfying AIR trace for the committed circuit. Key provenance. That deployed verification keys commit to the exact circuit whose constraints were extracted into Lean (currently established by reproducible build provenance, not a mechanized proof). Acceptance path. That a node accepts a block only when a proof verified over public inputs matching that block's header, body and authenticated parent. Native checks. The composed Lean theorem takes 21 native predicates (NativeChecks) from the node, including proof of work, ASERT difficulty, median-time-past, payload root, capacity class and hot-path XMSS verification. These C++ checks are extensively tested, not formally verified. Wire decoding. That the model's header and body match the canonical decoding of accepted wire bytes. [...] full-domain decoder equivalence is not formally proved."

- [ ] #secpaper-opdigest-omits-feemax-expiry {Passage: operation digest omits fee_max and expiry; authorization from native check}

  > "One authorization subtlety deserves explicit notice. While BadSignature is enforced both natively and in-circuit, the operation digest committed by the block circuit omits the transaction header's fee_max and expiry height. The Lean authorization theorems therefore derive spend, lock and registration authorization of the full serialized message from the node's native signature check rather than from the circuit alone."

- [ ] #secpaper-reject-counts {Passage: reject reason counts and channel mapping}

  > "Core ledger validation defines 31 transaction reject reasons and 14 block reject reasons. An automated channel check confirms that all 45 variants are mapped to an enforcement channel, and the Rust coverage registry classifies every variant by exhaustive match with zero unassigned gaps and zero light-client obligations [...]. Bridge release and registration checks use separate error enums tracked alongside the core table."

## Paper — Classical and post-quantum soundness of the proof system (docs/papers/specie-soundness-analysis.tex, informative)

- [ ] #soundpaper-aggregate-height-canonical {Passage: aggregate constrains output height to canonical integer below 2^24; predecessor verifier data equated, §sec:two}

  > "Let \(s(Q)\) bound the probability of producing a proof that passes proof verification under \(v\), with cyclic verifier data matching the client's key (the verifier data carried forward by each recursive proof) and public height \(p-1\). This particular input is outside the fold language: the aggregate circuit constrains its output height to a canonical integer below \(2^{24}\). [...] The reduction uses the agreement of the in-circuit predecessor verifier with proof verification under \(v\), including its public-input encoding and verifier data. The external verifier checks the cyclic verifier data against \(v\). The circuit equates the predecessor's circuit digest and Merkle cap for the constant and permutation columns with those of the current verifier."
