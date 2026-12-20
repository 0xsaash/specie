# Spec Statements

## Consensus spec (docs/spec/specie-data-structures-spec.tex) — Abstract, Preliminaries and primitives

- [ ] #abstract-proving-stack-soundness {Abstract, spec.tex l.89}

  > "Consensus predicates are enforced two ways: natively by a full node and, in zero knowledge, by a STARK proving the same value-relevant predicates. The proving stack combines Plonky3 components with vendored Plonky2 recursion over the 31-bit KoalaBear field with Poseidon2; its classical soundness is bounded above by approximately 124 bits through the commitment hash, under the stated cryptographic assumptions."

- [ ] #prelim-verifier-profile-normative {Preliminaries, spec.tex l.106}

  > "Implementations MUST reproduce the specified results and byte encodings. Invalid inputs MUST be rejected; diagnostic codes are described in \S\ref{sec:reasons}. The Lean formalization and general reference implementation are informative. Proof verification uses the network-designated verifier profile in \S\ref{sec:verifierprofile}, which fixes normative acceptance behavior."

- [ ] #field-def {Definition "Field" (def:field), spec.tex l.148}

  > "$\F = \mathrm{GF}(p)$, where $p = 2^{31}-2^{24}+1 = \texttt{0x7F000001}$ (KoalaBear). Poseidon2 and field-valued tree arithmetic use $\F$."

- [ ] #word-canonical-def {Definition "Word" (def:word), spec.tex l.153}

  > "A Word is an ordered vector of $12$ elements of $\F$. Serialize each element as a four-byte unsigned little-endian integer, in index order, producing $48$ bytes. $\EMPTY=[0]^{12}$. Every serialized field element MUST be a canonical residue $<p$; otherwise parsing MUST reject it. This rule applies to Word limbs and standalone field elements, including signature fields. [...] The header's \texttt{hashPrevBlock} and \texttt{payloadRoot} are byte-digests; its state, ring, execution and bridge roots are Words."

- [ ] #hash-instances-def {Definition "Hash" (def:hash), spec.tex l.167}

  > "The consensus permutation $\Hsh:\F^{24}\to\F^{24}$ is the KoalaBear width-$24$ Poseidon2 instance fixed by the normative artifact \path{docs/spec/poseidon2-w24-profile.json}. [...] For $12$-limb Words $x,y$, $\htwo(x,y):=\Hsh(x\Vert y)[0:12]$, with no feed-forward. Each use site specifies its exact preimage. The proof system uses a separate Poseidon2 instance at width $16$ for STARK commitments, FRI, and Fiat--Shamir. SHA-256 computes the payload commitment (Def.~\ref{def:payload}). BLAKE3 is the proof-of-work hash and block identifier (Def.~\ref{def:powdigest}, Def.~\ref{def:pow})."

- [ ] #word-fold-def {Definition "Word fold" (def:wordfold), spec.tex l.183}

  > "For an initial Word $a_0$ and ordered Words $w_0,\ldots,w_{m-1}$, define $a_{i+1}=\htwo(a_i,w_i)$ for $i\in[0,m)$ and $\mathrm{fold}(a_0;w_0,\ldots,w_{m-1})=a_m$. An empty sequence returns $a_0$. Each use site specifies its initial Word, item encoding and order."

- [ ] #stateroot-empty-tree-ladder {Definition "Root" (def:stateroot), spec.tex l.398}

  > "$R=\mathrm{root}(S)$, computed by Def.~\ref{def:depth}. The empty-tree root is $z_{d_{\rm state}}$, where $z_0=\EMPTY$ and $z_{k+1}=\htwo(z_k,z_k)$. Header and proof bindings are specified in Def.~\ref{def:header} and \S\ref{sec:proofs}."

## Consensus spec — §Registration / release-proof envelope (release verification soundness)

- [ ] #release-vk-commit-def {Definition of $\mathit{release\_vk\_commit}$, Def. register, spec.tex l.672}

  > "Compute $\mathit{release\_vk\_commit}$ from the parsed verifier-only data: concatenate all constants/sigmas cap hashes in cap-index order (eight field elements each), then the eight-element circuit digest. Let $m$ be the cap-hash count and start with $A_0=[\mathrm{DOM\_VK\_COMMIT},m,0^{10}]$. Split the concatenation into consecutive $12$-element chunks $W_0,\ldots,W_{r-1}$, crossing hash boundaries; zero-pad only the final chunk. The commitment is $\mathrm{fold}(A_0;W_0,\ldots,W_{r-1})$."

- [ ] #envelope-profile-selection {Definition "Canonical proof envelope" (def:envelope), spec.tex l.681}

  > "Each supported $\mathit{envelope\_version}$ selects one exact release verifier profile (\S\ref{sec:verifierprofile}): batch release-proof and VK encodings, common circuit data, transcript, FRI parameters and the batch release public-input (PI) layout (Def.~\ref{def:release}). At launch, $\mathit{envelope\_version}$ MUST equal $\valEnvelopeVersion$. Supplied proof or VK bytes MUST NOT replace the profile's common data or verifier parameters. VK bytes contain only the verifier-only data committed by $\mathit{release\_vk\_commit}$ (Def.~\ref{def:register})."

- [ ] #envelope-canonical-encoding {Normative rule on canonical proof/VK bytes, def:envelope, spec.tex l.688}

  > "Proof and VK bytes MUST be in canonical encoding: decoding them and re-encoding the result MUST reproduce the input exactly. Bytes with trailing data, or with a field element or hash limb outside its canonical range, are invalid even where a permissive decoder would accept them."

- [ ] #envelope-d-release-pin {Normative rule on $D_{\rm release}$, def:envelope, spec.tex l.692}

  > "Launch release verifier profiles use only an all-zero column of the inner trace's height (the dummy preprocessed table), retaining the proof format for AIRs without preprocessed data. The eight-element commitment $D_{\rm release}\in\F^8$ for envelope version $\valEnvelopeVersion$ is [...] These are canonical field elements in public-input order, computed from the dummy table under the production profile and exported in \path{node/test/fixtures/release_accept.json}. Release verification MUST pin the suffix to this value under Def.~\ref{def:release}."

- [ ] #release-batch-pi-statement {Def. "Release statement and batch release proof" (def:release), public-input statement, spec.tex l.886}

  > "A batch release proof exposes $49$ statement field elements (four Words and one scalar) in this order: $\mathrm{PI}=(\mathit{chain\_id},\;\mathit{anchored\_head},\;\mathit{burn\_contract},\;\mathit{batch\_digest},\;b_{\mathrm{cnt}})$. These $49$ statement elements are embedded in the batch witness's $\pi$ bytes using \texttt{ProofWithPublicInputs}, the verifier profile's proof-and-public-input encoding. The verifier authenticates them using the supplied release wrapper VK checked against the registered commitment and the frozen common data under Rule~\ref{rule:bridgein}(1)."

- [ ] #release-pi-count-57-and-encoding {Normative rule on release PI encoding/count, def:release, spec.tex l.895}

  > "Flatten each Word in limb order $0,\ldots,11$ in the four-Word order above, followed by the canonical scalar $b_{\mathrm{cnt}}$. Under the release-wrapper interface (\S\ref{sec:verifierprofile}), the serialized proof body is followed by an eight-byte little-endian public-input count, then that many field elements, each encoded as four little-endian bytes. The batch release wrapper has $49$ statement elements followed by $8$ preprocessed-commitment elements. Verification MUST reject a count other than $57$; the PI data occupies $228$ bytes."

- [ ] #release-pi-suffix-d-release {Normative rule, def:release, spec.tex l.901}

  > "The proof authenticates all $57$ elements. Native release verification and the chain aggregate MUST also require $\mathrm{PI}[49{:}57]=D_{\rm release}$ for the registered envelope version (Def.~\ref{def:envelope}). A verified proof failing this equality is invalid (\texttt{BridgeReleaseUnboundPI})."

- [ ] #release-proof-obligation {Normative rule on what the batch proof establishes, def:release, spec.tex l.906}

  > "For each $j\in[0,b_{\mathrm{cnt}})$, the batch release proof MUST establish that a valid remote burn of gross amount $a_j$ for recipient $\mathit{dest\_owner}_j$ occurred on that spend layer and contract under $\mathit{anchored\_head}$ with some remote identifier $\mathit{burn\_id}_j$ satisfying $\mathit{nf}_j=\htwo(\mathit{chain\_id},\mathit{burn\_id}_j)$, and that $\mathit{batch\_digest}$ equals the Word fold above over all $b_{\mathrm{cnt}}$ tuples. [...] Word and field-element encodings MUST be canonical (Def.~\ref{def:word}). [...] The verifier profile fixes the proof-body boundary and parser behavior."

- [ ] #release-batch-atomicity {§Release proof (sec:bridgeinwire), spec.tex l.933}

  > "A block's releases are partitioned in order across $0\le m\le\texttt{MAX\_RELEASE\_BATCHES}$ batch release proofs, each exposing the $57$ public inputs of Def.~\ref{def:release}. Each batch proof $\Pi_{\mathrm{meta}}$ is \emph{atomic within a single block}: all $b_{\mathrm{cnt}}$ burns committed in $\mathit{batch\_digest}$ MUST appear together, contiguously and in their committed order in that block's release section. Partial consumption of a batch, dropping or reordering items, or splitting one batch across multiple blocks is invalid because it violates the $b_{\mathrm{cnt}}$ and $\mathit{batch\_digest}$ bindings of Rule~\ref{rule:bridgein}(1)."

- [ ] #release-producer-no-zk-aggregate-verifies {§Relayer submission, spec.tex l.966}

  > "Block production performs no zero-knowledge proving to include a batch release proof; the chain aggregate verifies up to $\texttt{MAX\_RELEASE\_BATCHES}$ included batch proofs in-circuit (Def.~\ref{def:chainagg})."

- [ ] #release-exec-leaf-gross-binding {§Execution leaf (sec:bridgeinexec), spec.tex l.973}

  > "$\mathit{idx}=\mathit{idx}_{\mathrm{lo}}+2^{16}\,\mathit{idx}_{\mathrm{hi}}$ is the recorded $S$ slot (Def.~\ref{def:placement}; each limb MUST lie in $[0,2^{16})$, Def.~\ref{def:amounts}), and $(a_{\mathrm{lo}},a_{\mathrm{hi}})=(a\bmod 2^{16},\lfloor a/2^{16}\rfloor)$ binds the wire gross amount $a$ so the block AIR's coinbase release-fee calculation and the batched bridge-block proof's reserve debit and $\mathit{batch\_digest}$ agree on the exact gross value even where floor rounding maps two gross values to the same $\mathit{net}$."

- [ ] #release-height-eligibility {Consensus rule "Release height eligibility" (rule:releaseheight), spec.tex l.985}

  > "A block at height $h\le\mathrm{AGG\_LAG}=\valAGGLAG$ containing any release is invalid (\texttt{ReleaseAtRampHeight}). At $h>\valAGGLAG$, every included release is subject to Rule~\ref{rule:bridgein}."

- [ ] #release-validity-proof-vk-binding {Rule "Release validity" (rule:bridgein)(1), proof/VK verification, spec.tex l.1006}

  > "The values $\mathit{burn\_contract}=P_0$, $\mathit{anchor\_genesis}=P_1$ and $\mathit{release\_vk\_commit}=P_3$ are read from this bound opening and from nowhere else [...]. The supplied batch proof verifies under the supplied release wrapper VK and frozen envelope (Def.~\ref{def:envelope}), and the parsed VK's commitment equals $P_3$. Proof/VK decoding or verification failure, or a commitment mismatch, makes the batch invalid (\texttt{BridgeReleaseBadProof})."

- [ ] #release-validity-pi-equalities {rule:bridgein(1), PI equalities enforced natively and in the aggregate, spec.tex l.1016}

  > "The proof's $\mathit{chain\_id}$ equals the batch's $\mathit{chain\_id}$; its $\mathit{burn\_contract}$ equals $P_0$; its $\mathit{anchored\_head}$ equals the entry's fixed $\mathit{anchor\_state}$; its $b_{\mathrm{cnt}}$ equals the batch's release count in this single block [...]; and its $\mathit{batch\_digest}$ equals the Word fold of Def.~\ref{def:release} computed directly from the release section's wire gross amounts and fields $(a_j,\mathit{dest\_owner}_j,\mathit{nf}_j)$ [...]. A verified proof failing any of these equalities is invalid (\texttt{BridgeReleaseUnboundPI}). Native validation of the body's release-witness section and the chain aggregate MUST both enforce these checks. The block algebraic intermediate representation (AIR) binds release effects but does not verify the spend-layer batch proof."

## Consensus spec — §The block header

- [ ] #header-fields-and-versions {Definition "Header" (def:header), spec.tex l.1055}

  > "The header is exactly $\valHEADERBYTES$ bytes. From genesis onward, $\texttt{formatVersion}$ MUST equal $\specFormatVersion$ and $\texttt{rulesVersion}$ MUST equal $\valRulesVersion$; other values are invalid. $\texttt{hashPow}$ is derived, not stored (Def.~\ref{def:hdrid}). Fields in byte-offset order: formatVersion (4, uint32, byte-layout version); hashPrevBlock (32, digest, identifier of the parent header); payloadRoot (32, digest, binds the block payload); nTime (4); nBits (4, difficulty target, compact encoding); nNonce (4); stateRoot (48, word, the new state root $R'$; the prior root is the parent's stateRoot); rulesVersion (4); extraNonce (8); ringRoot (48, word, the new coinbase-ring root $Q'$); executionRoot (48, word, bound by the composed block proof); bridgeRoot (48, word, bridge trees and this block's bridge-op digest); baseFee (8, uint64, $b(h)$, from the parent)."

- [ ] #header-word-roots-canonical {Normative rule, def:header, spec.tex l.1083}

  > "The four Word roots MUST satisfy Def.~\ref{def:word}'s canonical encoding. The two digest fields are opaque $32$-byte strings. The parent header supplies $R_{\mathrm{prev}}$ and $Q_{\mathrm{prev}}$; genesis roots are specified in Chapter~\ref{sec:params}. Registry and nullifier roots are committed together with the bridge-op digest by $\texttt{bridgeRoot}$ (Def.~\ref{def:bridgeroot})."

- [ ] #bridge-root-commitment-def {Definition "Bridge header commitment" (def:bridgeroot), spec.tex l.1090}

  > "$\mathit{bridgeStateRoot} = \htwo(\htwo(\mathit{registryRoot},\ \mathit{nullifierRoot}),\ [\mathrm{DOM\_BRIDGE\_ROOT},0^{11}])$, $\mathit{bridgeRoot} = \htwo(\mathit{bridgeStateRoot},\ \mathit{bridgeOpDigest})$, $\mathit{bridgeOpDigest}$ is $\mathrm{fold}(0^{12};\cdot)$ over this block's lock, release and registration execution leaves in Def.~\ref{def:placement}~P5 order; it is $0^{12}$ if none."

- [ ] #header-identifier-def {Definition "Header identifier" (def:hdrid), spec.tex l.1101}

  > "The header identifier is \texttt{hashPow} (Def.~\ref{def:pow}). \texttt{hashPrevBlock} of a child is the parent's \texttt{hashPow}."

- [ ] #payload-commitment-def {Definition "Payload commitment" (def:payload), spec.tex l.1108}

  > "\texttt{payloadRoot} is the RFC~6962 Merkle Tree Hash (MTH) over the items' canonical serializations $d_0,\ldots,d_{m-1}$, using SHA-256 with the RFC~6962 leaf and internal-node tags [...] For a non-genesis block, the items are, in order: (1) Coinbase, when present: \texttt{u8} output count, then each amount (\texttt{u64}) and owner (Word), in output order. No salt or placement slot is included. (2) Matured slots: the \texttt{u32} count $n_{\mathrm{mat}}$, followed by the $n_{\mathrm{mat}}$ \texttt{u32} slots in ring-pop order (Def.~\ref{def:bodygrammar}). This leaf is present even when $n_{\mathrm{mat}}=0$. (3) Transactions in body order, each encoded by \S\ref{sec:txwire}. (4) Releases in body order, each encoded by Def.~\ref{def:releaseleaf}. Genesis is specified by the network-designated header in Chapter~\ref{sec:params}. The listed encodings define the leaf bytes; no separate framing leaf is added. $\texttt{payloadRoot}$ hashes this item projection, not the whole serialized body."

## Consensus spec — §Payloads / §Coinbase ring (class and ring definitions bound by the aggregate)

- [ ] #capclass-selection-pinned {Definition "Block capacity classes" (def:capclass), spec.tex l.1221}

  > "$L=\max(N_{\mathrm{sig}},\lceil S_{\mathrm{fee}}/\valSEGPERSIG\rceil)$, $L_{\mathrm{cap}}=\max(N_{\mathrm{sig}},\lfloor S_{\mathrm{real}}/\valSEGPERSIG\rfloor+1)$. The base-fee update uses $L$. Class selection MUST use $L_{\mathrm{cap}}$. The selected class MUST be the smallest $c\in\{\valSIGCLASSES\}$ satisfying $c\ge L_{\mathrm{cap}}$. If no class fits, the block is invalid (\texttt{BlockClassInvalid}). A class-$c$ block wrapper verifies the block AIR proof for capacity class $c$, admitting at most $\valSEGPERSIG c-1$ real segments and $c$ signatures. A real segment is one non-padding operation counted by $S_{\mathrm{real}}$. The class set is pinned by the aggregate verifier artifacts (Def.~\ref{def:aggwire})."

- [ ] #ring-depth-per-network {Definition "Coinbase maturity ring" (def:ring), depth and leaf, spec.tex l.1330}

  > "The ring $G$ is a depth-$d_{\rm ring}$ binary Merkle tree with $2^{d_{\rm ring}}$ slots and root $Q$. Depth is a per-network consensus parameter satisfying $1\le d_{\rm ring}\le32$; mainnet uses $d_{\rm ring}=\valRINGDEPTH$ [...]. The ring-leaf and composed block proof PI layouts fix $\mathrm{MAXCB}=2$. [...] Its leaf is $\mathrm{ring\_leaf}(c_0,\ldots,c_{m-1})=\htwo(x_0,x_1)$, where $x_j=c_j$ for $j<m$ and $x_j=\EMPTY$ otherwise ($j=0,1$). Every present commitment MUST differ from $\EMPTY$. Genesis has all slots empty, so $Q_{\mathrm{genesis}}=z_{d_{\rm ring}+1}$ [...]."

- [ ] #ring-pop-replace-rule {def:ring, per-height update, spec.tex l.1344}

  > "At height $h\ge1$, pop slot $h\bmod2^{d_{\rm ring}}$, then replace its contents with block $h$'s coinbase commitments in output order. For $h\le2^{d_{\rm ring}}$ the popped list is empty; otherwise it is block $h-2^{d_{\rm ring}}$'s coinbase. Insert the popped coins into $S$ in that order, using the body's matured slots (Def.~\ref{def:bodygrammar}). The updated ring root $Q'$ MUST equal the header's $\texttt{ringRoot}$."

- [ ] #ring-leaf-and-genesis-empty {Ring leaf definition and genesis ring root, §Coinbase ring, spec.tex l.1335–1343}

  > "The ring-leaf and composed block proof PI layouts fix $\mathrm{MAXCB}=2$. A slot holds an ordered list $c_0,\ldots,c_{m-1}$ with $0\le m\le\mathrm{MAXCB}$. Its leaf is $\mathrm{ring\_leaf}(c_0,\ldots,c_{m-1})=\htwo(x_0,x_1)$, where $x_j=c_j$ for $j<m$ and $x_j=\EMPTY$ otherwise ($j=0,1$). Every present commitment MUST differ from $\EMPTY$. Genesis has all slots empty, so $Q_{\mathrm{genesis}}=z_{d_{\rm ring}+1}$ under Def.~\ref{def:stateroot}'s zero ladder (\S\ref{app:kat})."

## Consensus spec — §Proof of work and difficulty

- [ ] #nbits-decode-def {Definition "Difficulty target (nBits)" (def:nbits), spec.tex l.1247}

  > "For the unsigned $32$-bit compact encoding $n=\texttt{nBits}$, set $e=n\gg24$ and $m=n\mathbin{\&}\mathtt{0x007fffff}$. Reject if the sign bit $\mathtt{0x00800000}$ is set or $e>32$. Decode using integer arithmetic: $\mathrm{CompactDecode}(n)= m\gg8(3-e)$ if $e\le3$, $m\ll8(e-3)$ if $e>3$. [...] A header MUST have $\texttt{nBits}=\mathrm{CompactEncode}(T(h))$ (Def.~\ref{def:asert}) and a decoded target $T_{\rm dec}$ satisfying $0<T_{\rm dec}\le\texttt{MAX\_TARGET}$. PoW uses $T_{\rm dec}$, not the pre-encoding target $T(h)$."

- [ ] #pow-digest-def {Definition "PoW digest" (def:powdigest), spec.tex l.1270}

  > "Construct a limb sequence from the complete header of Def.~\ref{def:header}: (1) Start with $\mathrm{DOM\_POW}$. (2) Append every header field in wire order. Scalars contribute their $16$-bit limbs, least-significant first: two per $32$-bit field and four per $64$-bit field. A $32$-byte digest $u$ contributes $u[2i]+2^8u[2i+1]$ for $i=0,\ldots,15$. Each Word root contributes its twelve native field limbs; reject non-canonical root limbs before evaluating PoW (Def.~\ref{def:word}). (3) The sequence has $\valPOWLIMBS$ meaningful limbs. Append zeros to $\valPOWWORDS\times12$ limbs and split into $\valPOWWORDS$ consecutive Words $W_k$. Set $\mathit{pow\_digest}=\mathrm{fold}(W_0;W_1,\ldots,W_{\valPOWWORDS-1})$. [...] No extra seed or length Word is folded."

- [ ] #pow-hashpow-def {Definition "Proof of work" (def:pow), spec.tex l.1288}

  > "Let $B$ be the complete $\valHEADERBYTES$-byte header, and $P$ its serialized PoW digest. Compute the ordinary, unkeyed $32$-byte BLAKE3 hash: $\texttt{hashPow}=\mathrm{BLAKE3}(\mathrm{BE32}(\mathrm{DOM\_POW\_OUTER})\Vert\mathrm{LE32}(\valHEADERBYTES)\Vert B\Vert P)$. [...] A header satisfies PoW if and only if its Word roots have canonical encodings and $\sum_{i=0}^{31}\texttt{hashPow}[i]\,2^{8i}\le\mathrm{CompactDecode}(\texttt{nBits})$, with a valid target under Def.~\ref{def:nbits}. Genesis uses the same hash and PoW predicate."

- [ ] #asert-difficulty-def {Definition "Difficulty adjustment" (def:asert), spec.tex l.1305}

  > "The absolutely scheduled exponentially rising targets (ASERT) rule uses $T(h)=\texttt{MAX\_TARGET}$ at heights $0$ and $1$. For $h\ge2$, use the parent timestamp $t_{\rm parent}$ and anchor $(h_a,t_a,T_a)=(1,t_1,\texttt{MAX\_TARGET})$, where $t_1$ is block~1's own timestamp. [...] (4) $X:=T_aF$ using at least $512$-bit arithmetic; set $q_{\rm shift}=q-16$. If $q_{\rm shift}\le0$, set $X:=\lfloor X/2^{-q_{\rm shift}}\rfloor$ (zero when $-q_{\rm shift}\ge512$). Otherwise, if $q_{\rm shift}\ge512$ or $X>\lfloor\texttt{MAX\_TARGET}/2^{q_{\rm shift}}\rfloor$, set $X:=\texttt{MAX\_TARGET}$; in all other cases set $X:=X2^{q_{\rm shift}}$. Compare before shifting; implementation-width overflow MUST NOT affect the result. (5) Return $T(h):=\max(1,\min(X,\texttt{MAX\_TARGET}))$. Set the header's $\texttt{nBits}=\mathrm{CompactEncode}(T(h))$. Implementations MUST reproduce \path{conformance/difficulty_kats.json}."
  >
  > (Per #proof-coverage-remark, aggregate verification does not establish ASERT validity; it is a native-only rule.)

- [ ] #header-validity-rule {Consensus rule "Header validity" (rule:headervalid), spec.tex l.1408}

  > "A header MUST satisfy PoW (Def.~\ref{def:pow}) and the difficulty-target requirements of Def.~\ref{def:nbits}. At $h>0$, \texttt{hashPrevBlock} MUST identify a valid parent header, and the timestamp MUST exceed the median of the nearest $\min(h,11)$ ancestor timestamps. Sort ascending and select zero-based index $\lfloor n/2\rfloor$ for $n$ timestamps. Genesis has no MTP lower bound. Activation additionally requires time eligibility under Rule~\ref{rule:futuretime}."

## Consensus spec — §Block validity and the state transition

- [ ] #coinbase-salt-rule {Consensus rule "Coinbase salt derivation" (rule:cbsalt), spec.tex l.1398}

  > "For coinbase output index $0\le i<n_{\rm cb}\le\mathrm{MAXCB}$ at height $h$, the salt MUST be $\htwo\bigl([\,(h\bmod 2^{32})\bmod p,0^{11}\,],\ [\,i,0^{11}\,]\bigr)$. A different salt is invalid (\texttt{CoinbaseBadSalt})."

- [ ] #basefee-update-rule {Consensus rule "Base-fee update" (rule:basefee), validity, genesis and base step, spec.tex l.1438}

  > "The header field \texttt{baseFee} is $b(h)$. A header whose \texttt{baseFee} $\ne$ the prescribed value is invalid (\texttt{BaseFeeWrong}). Genesis: $b(0)=\FFEE$. [...] $L(h)$ is the congestion load of Def.~\ref{def:capclass}; $\tau_L = \texttt{TARGET\_LOAD} = \texttt{TOP\_SIG\_CLASS}/2$. $(U,\tau)$ is whichever of $(B(h),\tau_B)$ and $(L(h),\tau_L)$ has the larger occupancy ratio $U/\tau$ (cross-multiplication over integers; ties resolve to bytes). [...] $b(h+1)=\min(\mathrm{BASE\_FEE\_MAX},\max(\FFEE,c))$. The ceiling is $\mathrm{BASE\_FEE\_MAX}=\valBASEFEEMAX$; clamp the full sum before narrowing it. Full nodes MUST independently recompute the prescribed update and reject a mismatch. The base step uses $(b(0),B(0),L(0))=(\FFEE,0,0)$; $B(0)=L(0)=0$ are sentinels, not metrics of the genesis body. Proof bindings are specified in Def.~\ref{def:blockproof}. Pinned by \path{conformance/fee_model_kats.json}."

- [ ] #block-transition-rule {Consensus rule "Block transition" (rule:transition), spec.tex l.1485}

  > "Starting from the parent's state, ring, registry and nullifier roots: (1) Apply the state updates in P5's order: matured coinbase insertion, transactions in body order, then released-coin insertion. Enforce P1--P9 (Def.~\ref{def:placement}). (2) Pop the maturity slot and replace it with this block's coinbase commitments (Def.~\ref{def:ring}); the popped list is empty for $h\le 2^{d_{\rm ring}}$. (3) Apply all bridge operations sequentially in canonical block order [...] Each operation reads the registry and nullifier roots exiting the preceding operation. [...] The resulting state and ring roots MUST equal \texttt{stateRoot} and \texttt{ringRoot}, respectively. The resulting registry and nullifier roots, together with this block's $\mathit{bridgeOpDigest}$, MUST give \texttt{bridgeRoot} under its header-commitment formula (Def.~\ref{def:bridgeroot})."

- [ ] #reorg-exact-inversion {Consensus rule "Reorganization" (rule:reorg), exact inversion, spec.tex l.1552}

  > "Implementations MUST support exact inversion: $\mathrm{disconnect}(\mathit{block})$ restores the precise prior state --- all committed roots ($R$, $Q$, $\mathit{registryRoot}$, $\mathit{nullifierRoot}$) and the separate off-root append-only next indices $i_{\rm next}$ of the registry and the nullifier set ($S$ carries no allocator state: its placement is block data, Def.~\ref{def:placement} P8). [...] A disconnected block's nullifier appends are deleted, its predecessors' successor pointers restored, and $i_{\rm next}$ rewound (Def.~\ref{def:bridgeimt})."

- [ ] #reorg-recompute-aggregate {Consensus rule "Reorganization" (rule:reorg), final sentence, spec.tex l.1560}

  > "$\mathrm{connect}(B);\mathrm{disconnect}(B)$ is a root-exact round trip. [...] On a reorg the chain aggregate is recomputed for the new tip (\S\ref{sec:proofs})."

## Consensus spec — §Activation and fork choice (sec:join)

- [ ] #activation-connectable-prefix-def {Definition of activation and connectable prefix, spec.tex l.1566}

  > "To activate a block is to connect it to the node's selected active chain and apply its state transition; merely storing a header, body or proof is not activation. A connectable prefix is a chain prefix without gaps in parent linkage whose blocks are available, natively valid, time-eligible under Rule~\ref{rule:futuretime} and covered as required by Rule~\ref{rule:aggproof}."

- [ ] #header-transition-consistency-rule {Consensus rule "Header--transition consistency" (rule:join), spec.tex l.1572}

  > "The prior state root is the parent's \texttt{stateRoot} ($R_{\mathrm{genesis}}$ for genesis). The transition MUST produce the roots committed by the header (Rule~\ref{rule:transition}). Full nodes MUST re-execute the transition, compare the committed roots and enforce all native validity rules. Connecting it to the active chain additionally requires the activation precondition in Rule~\ref{rule:aggproof}."

- [ ] #forkchoice-work-height-rule {Consensus rule "Chain height, work and fork choice" (rule:forkchoice), spec.tex l.1581}

  > "The greatest valid non-genesis height is $\texttt{HIST\_MAX\_HEIGHT}=\valHISTMAXHEIGHT$; a higher block cannot activate under this rules version. For a non-genesis block $B$ with decoded target $T_B$, define $\mathrm{work}(B)=\lfloor 2^{256}/(T_B+1)\rfloor$, $\mathrm{cumWork}(B)=\mathrm{cumWork}(\mathrm{parent}(B))+\mathrm{work}(B)$, with genesis cumulative work zero. Arithmetic is exact and MUST NOT wrap. Fork choice compares cumulative work only across connectable prefixes whose activation respects Rule~\ref{rule:btcfinality}. A node changes its active chain only to a prefix with strictly greater cumulative work."

- [ ] #aggproof-coverage-same-branch {Consensus rule "Aggregate availability" (rule:aggproof), coverage requirement, spec.tex l.1650}

  > "A block $B$ at height $N>\valAGGLAG$ MUST NOT activate until the node holds a verified aggregate for a block $A$ on the same branch with $\mathrm{height}(A)\ge N-\valAGGLAG$. Here ``same branch'' means $A=B$, $A$ is an ancestor of $B$, or $B$ is an ancestor of $A$; sharing only a common ancestor is insufficient. Heights $N\le\valAGGLAG$ are exempt from this coverage requirement."

- [ ] #aggproof-connectable-prefix {rule:aggproof, connectable-prefix paragraph, spec.tex l.1656}

  > "Activation requires a connectable prefix. Headers beyond a connectable prefix may be retained, but their work does not make the prefix eligible to displace the active chain. An unactivated block may be stored as the parent of a candidate descendant; it cannot be skipped when connecting that descendant."

- [ ] #aggproof-external-verifier-checks {rule:aggproof, external verifier obligations, spec.tex l.1662}

  > "Aggregate production is permissionless and has no designated producer. Consensus does not separately compensate an aggregate producer. The external aggregate verifier MUST: (1) check the framing, size and proof under Def.~\ref{def:aggwire}; (2) bind its public inputs to independently derived chain values: the genesis state root and header identifier; $A$'s \texttt{stateRoot}, \texttt{hashPow} and height; native cumulative work at $A$; the \texttt{network\_id} of the bound genesis identifier; and $\mathrm{root}(F_1)$ recomputed from the bound genesis identifier (\S\ref{sec:hist}). The aggregate circuit's additional internal transition and header bindings are specified by Def.~\ref{def:chainagg}; they are enforced by the profile-designated verifying key rather than supplied again as external verifier arguments."

- [ ] #aggproof-deferral-no-fallback {rule:aggproof ¶"Deferral and fork choice", spec.tex l.1677}

  > "Nodes MUST defer activation for missing coverage without marking the block or its descendants permanently invalid. There is no native-validation fallback. Nodes MUST re-evaluate coverage when a suitable aggregate arrives and for the branch considered during fork choice or reorganization. Coverage from an abandoned branch counts only where the same-branch condition still holds."

- [ ] #aggproof-reject-bad-aggregate {rule:aggproof, rejection of bad aggregate objects, spec.tex l.1683}

  > "Nodes MUST reject malformed, oversized, invalid or incorrectly bound aggregate objects using the aggregate diagnostics in \S\ref{sec:reasons}; such an object alone does not invalidate the block it names. A local verifier failure establishes neither proof nor block invalidity."

## Consensus spec — §Reject reasons (aggregate diagnostics)

- [ ] #reasons-outside-enums-native-header {§Reject reasons, "Failures outside the numbered enums" table, spec.tex l.1712}

  > "Bad PoW, prescribed \texttt{nBits} mismatch, MTP violation & Reject under Rule~\ref{rule:headervalid}; no additional enum ordinal is assigned here. \\ Unsupported header version or rules version & Reject under Def.~\ref{def:header} and Rule~\ref{rule:join}; no additional enum ordinal is assigned here. \\ Parent unavailable & Do not accept until the parent and required ancestry are available and validated. Deferral or parent retrieval is node policy; absence alone does not prove invalidity. \\ State, ring, bridge or payload root mismatch & Reject under Rule~\ref{rule:join} and Def.~\ref{def:payload}."

- [ ] #aggregate-diagnostics {Aggregate and block-admission diagnostics list, §Reject reasons, spec.tex l.1843}

  > "\texttt{MissingAggregate}: no verified same-branch aggregate meeting the coverage floor; defer activation (Rule~\ref{rule:aggproof}; heights $\le \valAGGLAG$ exempt). \texttt{AggregateTooLarge}: exceeds $\texttt{MAX\_AGG\_SIZE}$ (Def.~\ref{def:aggwire}); a short or malformed object is invalid (\texttt{AggregateInvalid}). \texttt{AggregateInvalid}: framing, version or decode failure, or verification under the pinned key fails. \texttt{AggregatePiMismatch}: public inputs do not equal the verifier-derived values of Rule~\ref{rule:aggproof}(2)."

## Consensus spec — §Proof-system objects (sec:proofs): composed block proof and block AIR public inputs

- [ ] #proof-coverage-remark {Remark "Proof coverage", §Proof-system objects, spec.tex l.1863}

  > "Together, the composed block proof and chain aggregate attest recorded-slot state transitions, conservation, emission, XMSS authorization, execution and bridge effects (reserves, nullifiers and foreign proofs), PoW against the declared target and cumulative work.
  >
  > Native validation remains required by Rule~\ref{rule:join}; aggregate verification does not establish ASERT, MTP-11 or $\mathit{payloadRoot}$ validity (Def.~\ref{def:asert}, Rule~\ref{rule:headervalid}, Def.~\ref{def:payload})."

- [ ] #execution-root-def {Definition "Execution root" (def:execroot), spec.tex l.1876}

  > "There is one leaf per operation, in P5 order (Def.~\ref{def:placement}). For each operation, set $\mathrm{leaf}_i=\htwo(A_i,W_i)$ with $A_i = [4,tx\_index,idx_lo,idx_hi,a_lo,a_hi,0^6]$ (op_type=4, release) or $[op\_type,tx\_index,idx_lo,idx_hi,0^8]$ (op_type in {0,1,2,3,5}). [...] Tag 0 Input delete / Input commitment; 1 Output insert / Output commitment; 2 Matured coinbase insert / Coin commitment; 3 Lock / $\htwo(lock\_word, mint\_commitment)$; 4 Release / $\htwo(C_{rel}, nf)$; 5 Registration / $\htwo(chain\_id, chain\_id)$. Set $\mathit{executionRoot}=\mathrm{fold}(0^{12};\mathrm{leaf}_0,\ldots,\mathrm{leaf}_{|\mathrm{ops}|-1})$ (Def.~\ref{def:wordfold}). There is no padding. The same witnessed $(\mathit{op\_type},\mathit{tx\_index},\mathit{idx},C)$ operation records determine both $R\to R^\prime$ and $\mathit{executionRoot}$."

- [ ] #blockproof-obligations {Definition "Composed block proof" (def:blockproof), opening, spec.tex l.1909}

  > "The composed block proof denotes the one-block obligations below, realized by component proofs and aggregate-circuit bindings. Together they attest the state transition, coinbase accounting and ring transition. It MUST enforce Rule~\ref{rule:bridgeposition}'s count and position limits."

- [ ] #blockproof-tx-authorization-binding {Normative rule, Def. Composed block proof ¶"Transaction authorization and effects", spec.tex l.1915}

  > "Transaction authorization MUST bind the prior state root $R$, the signed digest of Def.~\ref{def:digest} and the transaction's realized effects. [...] The proof MUST connect $\eff$ to Def.~\ref{def:digest}'s version-specific signed data, including expiry and bridge suffixes. [...] Signature verification MUST use the message expanded from that digest."

- [ ] #blockproof-authenticated-height-expiry-fee {Normative rule, Def. Composed block proof, spec.tex l.1932}

  > "For each transaction, the composed block proof MUST establish $h\le\mathit{expiry\_height}$ and $\mathit{realized\_fee}+\mathit{sec\_fee}\le\mathit{fee\_max}$ using the authenticated block height $h$ and the limits in the signed digest (Def.~\ref{def:txexpiry} and Rule~\ref{rule:validtx}). The verifier profile (\S\ref{sec:verifierprofile}) specifies the concrete wrapped-proof interfaces."

- [ ] #blockproof-padding-real-prefix {Normative rule on padded circuit representations, Def. Composed block proof, spec.tex l.1939}

  > "In padded circuit representations, real flags MUST form a prefix ($\mathit{real}_{k+1}\Rightarrow\mathit{real}_k$). Padding has zero amount limbs, contributes nothing to conservation and carries no signature. Wire encodings contain only real records."

- [ ] #block-air-public-inputs-layout {Definition of the block AIR public-input layout, Def. Composed block proof ¶"Block AIR public inputs", spec.tex l.1944}

  > "The block AIR has $166$ public inputs in this order. Offsets count field elements; intervals are half-open. Words have $12$ limbs; scalar pairs are low/high $16$-bit limbs except the componentwise amount sums specified below.
  > [0,12), [12,24) Entering and exiting state roots; [24,26) Block emission $\emis(h)$; [26,38) First coinbase commitment; [38,40), [40,42) Input and output amount sums; [42,54) Execution root; [54,66) Input-owner digest; [66,78) First real input commitment, or zero if none; [78,90) Input-message digest; [90,94) Base fee: four LE 16-bit limbs, upper two zero; [94,106) Realized-fee digest; [106,118) First matured commitment, or zero if none; [118,120) Block height; [120,132) Bridge-op digest; [132,144), 144 Second coinbase commitment and presence bit; [145,157), 157 Second matured commitment and presence bit; 158, 159 Current fee occupancy $B(h)$, $L(h)$; [160,162), 162, 163 Parent base fee, $B(h-1)$, $L(h-1)$; [164,166) network_id: low/high 16-bit limbs"

- [ ] #block-air-commitment-presence-inputs {Normative rule on commitment/presence public inputs, spec.tex l.1974}

  > "Commitment and presence inputs MUST describe the actual coinbase and maturation lists. Absent commitments are zero; present commitments are nonzero. Presence bits are boolean, and a second commitment is present only if the first is present."

- [ ] #block-air-amount-sums-no-wrap {Normative rule on amount-sum public inputs, spec.tex l.1978}

  > "The amount sums add each amount's low and high limbs separately in the field, without carrying: input deletes contribute to the input sum; transaction outputs and lock amounts contribute to the output sum. These sums do not wrap in the field under the capacity-class bound: $N_{\rm inputs}\le\texttt{TOP\_SIG\_CLASS}=\valSIGCLASSTOP$, and the number of output/lock terms is at most $S_{\rm real}\le\valSEGPERSIG\cdot\valSIGCLASSTOP-1$. Each term's limb is at most $2^{16}-1$. The constants MUST satisfy $\valSIGCLASSTOP(2^{16}-1)<p$, $(\valSEGPERSIG\cdot\valSIGCLASSTOP-1)(2^{16}-1)<p$."

- [ ] #block-air-digest-folds {Definition of the owner/message/fee digest public inputs, spec.tex l.1993}

  > "All folds in this paragraph use initial Word $0^{12}$. In real-input order, the owner digest folds the owners and the message digest folds each input's message Word. That Word folds $[M_j,0^{11}]$ for the sixteen expanded message groups $M_j$ in Def.~\ref{def:digest}, in group order. The fee digest folds $\mathrm{amount\_word}(\mathit{realized\_fee})$ once per transaction in body order. The bridge-op digest is defined in Def.~\ref{def:bridgeroot}."

- [ ] #verifiers-enforce-wrapped-interface {Normative rule on the wrapped proof interface, spec.tex l.2000}

  > "The network key designated by the verifier profile (\S\ref{sec:verifierprofile}) fixes this layout and the wrapped proof interface. Verifiers MUST enforce the count, encodings and bindings of that interface."

- [ ] #aggregate-binds-header-data {Normative rule on aggregate-circuit header binding, spec.tex l.2003}

  > "The chain aggregate binds $Q\to Q^\prime$ and $\mathit{bridgeRoot}$ (Def.~\ref{def:chainagg}); they are not block AIR public inputs. Within the aggregate circuit, $R'$, $Q'$, $\mathit{executionRoot}$, $\mathit{bridgeRoot}$, $\mathit{baseFee}$, the authenticated block height and parent linkage are bound to the header data from which $\mathit{id}_{\mathrm{latest}}$ is derived. The external verifier checks the smaller independently supplied list in Rule~\ref{rule:aggproof}. The proof MUST bind $\texttt{formatVersion}$ and $\texttt{rulesVersion}$ to the profile-designated key."

- [ ] #state-path-index-equals-slot {Normative rule, spec.tex l.2011}

  > "For every state-tree operation, the authenticated path's index bits MUST equal its recorded slot in the \texttt{executionRoot} computation (Def.~\ref{def:placement}~P7)."

- [ ] #basefee-chaining-through-aggregate {Normative rule on base-fee/occupancy chaining, spec.tex l.2014}

  > "The composed block proof MUST enforce Rule~\ref{rule:basefee}'s update from authenticated parent fee and occupancy values. The chain aggregate MUST bind them to the preceding aggregate's values, or to Rule~\ref{rule:basefee}'s prescribed genesis fee and occupancy at the base step. The derived fee MUST equal the current header's \texttt{baseFee} and the value used for every transaction's realized fee and burn. The composed block proof MUST enforce this block's occupancy metrics; the aggregate MUST carry them and the current base fee forward."

## Consensus spec — §Proof-system objects (sec:proofs): aggregate public-input equalities and lock bindings

- [ ] #agg-eq-matured-coinbase {Aggregate public-input equality 1 "Matured coinbase", spec.tex l.2023}

  > "The aggregate MUST enforce these public-input equalities: [...] \textbf{Matured coinbase.} The leaf popped from the ring opens to $c_0,\ldots,c_{m-1}$; the proof recomputes $\mathrm{ring\_leaf}$ (Def.~\ref{def:ring}) and \textsc{insert}s exactly those $c_j$ into $R$."

- [ ] #agg-eq-ring-push {Aggregate public-input equality 2 "Ring push", spec.tex l.2026}

  > "\textbf{Ring push.} The pushed leaf equals $\mathrm{ring\_leaf}$ of $\cb_h$'s output commitments."

- [ ] #agg-eq-fee-split {Aggregate public-input equality 3 "Fee split", spec.tex l.2027}

  > "\textbf{Fee split.} The composed block proof MUST enforce each transaction's realized fee and conservation equation (Rule~\ref{rule:validtx}), including lock amounts and registration burns. The sum of the $\le\mathrm{MAXCB}$ coinbase outputs (each in $[0,A_{\max}]$, committed by $[26,38)$ and $[132,145)$) is enforced internally over un-normalized $16$-bit limb sums with signed carry to equal $\emis(h)+\sum_{\mathit{tx}}\mathit{sec\_fee}(\mathit{tx})+\sum_{\mathit{rel}}\mathit{release\_fee}(a_{\mathit{rel}},h)$ (Rule~\ref{rule:coinbase}), supporting totals up to $\mathrm{MAXCB}\cdot A_{\max}$ (including $A_{\max}+1$) while public input $[24,26)$ carries only $\emis(h)$. Each release's gross amount $a$ is bound to both this coinbase release-fee sum and the batched bridge-block proof via the release execution leaf (\S\ref{sec:bridgeinexec}), with emission and fee schedules evaluated at the authenticated block height $h$."

- [ ] #agg-eq-ring-slot {Aggregate public-input equality 4 "Ring slot", spec.tex l.2037}

  > "\textbf{Ring slot.} The ring path's slot $i_{\rm ring}$ satisfies $i_{\rm ring} \equiv h\pmod{2^{d_{\rm ring}}}$ at authenticated block height $h$ ($d_{\rm ring}$ in Def.~\ref{def:ring})."

- [ ] #agg-eq-coinbase-salt {Aggregate public-input equality 5 "Coinbase salt", spec.tex l.2039}

  > "\textbf{Coinbase salt.} The commitment salt equals the value prescribed by Rule~\ref{rule:cbsalt} at that height."

- [ ] #agg-eq-component-boundaries {Aggregate public-input equality 6 "Component boundaries", spec.tex l.2041}

  > "\textbf{Component boundaries.} If the prover splits a block transition into consecutive proved segments, each segment's exiting state and ring roots MUST equal the next segment's entering roots. These segments introduce no separate consensus object; mismatched boundaries MUST be unsatisfiable."

- [ ] #agg-eq-effect-op-equality {Aggregate public-input equality 7 "Effect--op equality", spec.tex l.2044}

  > "\textbf{Effect--op equality.} Each transaction's input deletes and output inserts MUST match its full commitments in $\eff$, including multiplicity. Its lock or registration operation MUST match the version-specific signed fields. Placement and order MUST follow Def.~\ref{def:placement}~P5--P7. No transaction effect may be omitted and no extra transaction operation added."

- [ ] #lock-b3-bridge-root-chaining {Lock proof binding B3(3), §Lock proof bindings (sec:bridgebind), spec.tex l.2088}

  > "Each lock update connects its entering registry root to its exiting registry root and includes the lock leaf in $\mathit{executionRoot}$ and $\mathit{bridgeOpDigest}$ (Defs.~\ref{def:execroot} and~\ref{def:bridgeroot}). Across the block's ordered bridge operations (Rule~\ref{rule:transition}), each operation's exiting registry and nullifier roots equal the next operation's entering roots; the first operation's entering roots equal the parent block's roots and the last operation's exiting roots equal the block's final roots committed in \texttt{bridgeRoot}."

## Consensus spec — §Chain aggregate and history accumulator (sec:integrated): chain aggregate, wire object and verifying key

- [ ] #chainagg-public-input-layout {Definition "Chain aggregate" (def:chainagg), public-input table, spec.tex l.2100}

  > "The chain aggregate over the capacity-class wrappers uses the following ordered public inputs. Offsets are zero-based field-element offsets; intervals are half-open. A root is a $12$-limb Word; an identifier is sixteen little-endian $16$-bit groups of its $32$ bytes.
  > [0,12) $R_{genesis}$; [12,24) $R_{latest}$; [24,40) $id_{genesis}$; [40,56) $id_{latest}$; [56,72) Cumulative work, sixteen little-endian 16-bit limbs; 72 Height (number of non-genesis blocks aggregated); [73,85), [85,97) $Q_{genesis}$, $Q_{latest}$; [97,109), [109,121) Initial and latest registry roots; [121,133), [133,145) Initial and latest nullifier roots; 145, 146 Latest base fee: low and high 16-bit limbs; 147, 148 Latest fee occupancy $B(h)$ and $L(h)$; [149,151) network_id: low/high 16-bit limbs; [151,163) $\mathrm{root}(F_1)$, derived from $id_{genesis}$ and checked by the verifier; [163,451) History frontier $hist\_peaks_{latest}$: 24 Words in increasing peak-index order; [451,459) Cyclic circuit digest (8 field elements); [459,587) Constants/sigmas Merkle cap (16 hashes of 8 elements)"

- [ ] #chainagg-pi-count-and-vk-pin {Normative rule on PI count and pinned digest/cap, def:chainagg, spec.tex l.2126}

  > "The pinned production key has $587$ public inputs (\path{conformance/mainnet/fold_vk.json}); verifiers MUST enforce that count. The final digest and cap, in cap-index order, MUST equal those of the pinned verifying key, in addition to successful proof verification."

- [ ] #chainagg-network-binding {Normative statement on network-pair binding, def:chainagg, spec.tex l.2129}

  > "The aggregate circuit binds the network pair to the network identified by $\mathit{id}_{\mathrm{genesis}}$ and to each wrapped block AIR's network pair. $\mathit{id}=\texttt{hashPow}$ (Def.~\ref{def:hdrid}); history values follow \S\ref{sec:hist}. The fee and occupancy fields are carried under Rule~\ref{rule:basefee}."

- [ ] #chainagg-step-chaining {Normative rule on per-block chaining in the aggregate, def:chainagg, spec.tex l.2135}

  > "Each block's entering $(R, Q, \mathit{registryRoot}, \mathit{nullifierRoot})$ MUST equal the previous aggregate's latest values; each block's $\texttt{hashPrevBlock}$ MUST equal the previous $\mathit{id}_{\mathrm{latest}}$; $\mathit{cum\_work}$ MUST advance by that block's work."

- [ ] #chainagg-base-case-pins {Normative rule on base case, def:chainagg, spec.tex l.2138}

  > "The base case pins $R_{\mathrm{genesis}}$, $Q_{\mathrm{genesis}}$, the sentinel-initialized registry and nullifier roots (Defs.~\ref{def:registry}, \ref{def:nullifierset}), and $\mathit{id}_{\mathrm{genesis}}$. $\mathit{bridgeRoot}_{\mathrm{latest}}$ is derived from the latest bridge state and the tip's bridge-op-digest."

- [ ] #chainagg-bridge-branch-selector {Normative rule and soundness argument for the bridge branch, def:chainagg, spec.tex l.2145}

  > "When $\mathit{bridgeOpDigest}=0^{12}$ (a block with no bridge operations), the chain aggregate constrains $\mathit{registryRoot}_{\mathrm{next}}=\mathit{registryRoot}_{\mathrm{prev}}$ and $\mathit{nullifierRoot}_{\mathrm{next}}=\mathit{nullifierRoot}_{\mathrm{prev}}$ directly without requiring an identity bridge-aggregate proof. When $\mathit{bridgeOpDigest}\ne 0^{12}$, the chain aggregate verifies one batched bridge-block proof that establishes the sequential registry and nullifier transitions over all $1\le k\le\texttt{MAX\_BRIDGE\_PROOFS}$ bridge operations (Rule~\ref{rule:transition}), binds their leaves to $\mathit{bridgeOpDigest}$ (Def.~\ref{def:bridgeroot}) and verifies up to $\texttt{MAX\_RELEASE\_BATCHES}$ batch release proofs ($\Pi_{\mathrm{meta}}$) covering all releases in the block under Rule~\ref{rule:bridgein}(1). The branch selector $\mathit{bridge\_sel}=(\mathit{bridgeOpDigest}\ne 0^{12})$ is derived deterministically inside the aggregate circuit rather than chosen by the prover; soundness of this conditional bypass relies on zero-preimage resistance of the Poseidon2-$w24$ fold (Def.~\ref{def:bridgeroot}): no computationally bounded adversary can exhibit a non-empty sequence of $k\ge 1$ valid bridge execution leaves whose $12$-limb ($\approx 372$-bit) $\mathit{bridgeOpDigest}$ equals $0^{12}$."

- [ ] #chainagg-pow-cumwork {Normative statement on per-block PoW in the aggregate, def:chainagg, spec.tex l.2163}

  > "Per block the aggregate decodes that header's $\texttt{nBits}$, checks $\texttt{hashPow}\le$ target and advances cumulative work under Rule~\ref{rule:forkchoice}.
  >
  > The aggregate circuit binds the tip header limbs as specified by Def.~\ref{def:blockproof}; Rule~\ref{rule:aggproof} specifies the external verifier inputs."

- [ ] #aggwire-format-and-limits {Definition "Aggregate wire object" (def:aggwire), spec.tex l.2172}

  > "The relay object is the chain-aggregate proof (Def.~\ref{def:chainagg}), encoded as four ASCII bytes \texttt{SAGG}, one version byte \texttt{0x01}, then the proof bytes.
  >
  > The complete object MUST be at most $\texttt{MAX\_AGG\_SIZE}=\valMAXAGGSIZE$ bytes. Verifiers MUST reject oversized objects before parsing and reject a different magic or version."

- [ ] #aggwire-vk-pin-sha256 {Normative rule, def:aggwire, spec.tex l.2178}

  > "They MUST verify under \path{conformance/mainnet/fold_vk.bin} and check that key's bytes against the SHA-256 in \path{conformance/mainnet/fold_vk.json}."

- [ ] #aggwire-canonical-proof-bytes {Normative rule on canonical encoding, def:aggwire, spec.tex l.2180}

  > "The proof bytes MUST be in canonical encoding as in Def.~\ref{def:envelope}: decoding and re-encoding them MUST reproduce them exactly. The aggregate is a separate object, excluded from header preimages and block identifiers; it need not accompany each block or be included in block serialization."

- [ ] #verifying-key-designation {Definition "Verifying key", spec.tex l.2255}

  > "The network definition MUST designate the exact block-proof and chain-aggregate verifying-key bytes and their digests under \S\ref{sec:verifierprofile}."

## Consensus spec — §Chain aggregate and history accumulator (sec:integrated): history accumulator and receipts

- [ ] #hist-leaf-node-bag-def {Definition "History leaf, node, bagging" (def:histleaf), spec.tex l.2183}

  > "The aggregate carries a Poseidon2 Merkle Mountain Range over header identifiers. Constants: $\texttt{HIST\_PEAKS} = \valHISTPEAKS$ frontier entries, $\texttt{HIST\_MAX\_HEIGHT} = \valHISTMAXHEIGHT$ ($= 2^{24}-2$), and the domain tags DOM_HIST_LEAF, DOM_HIST_NODE, DOM_HIST_BAG. [...] For a block identifier $\mathit{id}$ let $g_{\mathit{id}}$ be its sixteen little-endian $16$-bit groups (bytes $2g, 2g{+}1$ for $g\in[0,16)$). Then $\mathrm{leaf}(\mathit{id}) = \Hsh([\mathrm{DOM\_HIST\_LEAF}, g_{\mathit{id}}, 0^{7}])[0:12]$, $\mathrm{node}(l, r) = \htwo(\htwo(l,r),[\mathrm{DOM\_HIST\_NODE},0^{11}])$, $\mathrm{bag}(p, a) = \htwo(\htwo(p,a),[\mathrm{DOM\_HIST\_BAG},0^{11}])$."

- [ ] #hist-frontier-append-def {Definition "Frontier and append" (def:histappend), spec.tex l.2203}

  > "$F_n$ has $\texttt{HIST\_PEAKS}$ entries and count $0\le n\le2^{24}-1$. Entry $i$ holds a height-$i$ peak iff bit $i$ of $n$ is set; otherwise it is zero. Determine occupancy from $n$, never from an entry's value. Leaf $h$ is $\mathrm{leaf}(\mathit{id}_h)$, including genesis at $h=0$; thus $F_1$ has only entry~0 occupied. To append leaf Word $x$: (1) Reject $n>\texttt{HIST\_MAX\_HEIGHT}$; set $c=x$. (2) Visit entries $i=0,\ldots,\texttt{HIST\_PEAKS}-1$ using bits of the entering count $n$. If bit $i$ is set, set $c=\mathrm{node}(F_n[i],c)$ and clear that entry. Otherwise store $c$ in entry $i$ and stop; higher entries remain unchanged. (3) Reject carry beyond the last entry; increment the count to $n+1$. For $\mathrm{root}(F_n)$, start with $a=[\mathrm{DOM\_HIST\_BAG},n,0^{10}]$. Visit occupied entries in descending order, setting $a=\mathrm{bag}(F_n[i],a)$; return $a$."

- [ ] #hist-append-rule {Consensus rule "History accumulator step" (rule:histappend), spec.tex l.2221}

  > "For block $h$, the aggregate MUST enforce $1\le h\le\texttt{HIST\_MAX\_HEIGHT}$ and append $\mathrm{leaf}(\mathit{id}_h)$ to $F_h$ using the aggregate-verified identifier. The base step ($h=1$) derives $F_1$ from the genesis identifier; later steps use the preceding aggregate's frontier. The aggregate MUST expose $F_{h+1}$ as the latest frontier and re-derive $\mathit{hist\_anchor}=\mathrm{root}(F_1)$ from the genesis identifier at every step under Rule~\ref{rule:aggproof}.
  >
  > The merge schedule uses height bits $0$ through $23$; bits $24$ through $31$ MUST be zero. The height limit is specified in Rule~\ref{rule:forkchoice}."

- [ ] #hist-receipt-verification {Definition "History inclusion receipt" (def:histproof), spec.tex l.2233}

  > "Receipts are not consensus objects. A receipt contains the claimed height $h$, the full header at $h$ and a sibling-Word list from leaf level upward. A verifier that accepts receipts MUST apply the following checks against a verified aggregate at height $h_{\rm tip}$: (1) Set $n=h_{\rm tip}+1$ and require $0\le h<n$. (2) In descending order of occupied entries, assign contiguous leaf intervals of length $2^k$ to each entry $k$, starting at zero. Select the interval containing $h$; call its start $i_{\rm start}$. (3) Require exactly $k$ siblings, each a canonical Word. Recompute the identifier from the supplied header (Def.~\ref{def:hdrid}) and set $c=\mathrm{leaf}(\mathit{id}_h)$. (4) At level $\ell=0,\ldots,k-1$, set $c=\mathrm{node}(c,\mathit{path}[\ell])$ if bit $\ell$ of $h-i_{\rm start}$ is zero, otherwise $c=\mathrm{node}(\mathit{path}[\ell],c)$. (5) Require $c=\mathit{hist\_peaks}_{\mathrm{latest}}[k]$ of that verified aggregate. The claimed header is authenticated only if all checks pass. The verifier derives the peak, interval and orientation; it MUST NOT accept prover-selected positions. Verification uses the authenticated frontier, not a bagged root alone. A receipt is checked against its specific tip."

## Consensus spec — §Verifier profile (sec:verifierprofile)

- [ ] #verifier-profile-scope {Adoption of verifier-profile.json, spec.tex l.2260}

  > "This specification adopts the profile in \path{docs/spec/verifier-profile.json} to define proof encodings and verification behavior not specified algorithmically here. The profile covers aggregate and registered release proofs: parsers, verifier-key formats, Fiat--Shamir transcripts, extension fields, width-$16$ Poseidon2, FRI, recursion and public-input bindings. It does not replace native block validation or the registry, reserve and nullifier rules."

- [ ] #verifier-profile-fri-params {Designation of production FRI parameters, ¶"Designation", spec.tex l.2267}

  > "Profile version $1$ fixes the source and dependency digests, Rust \texttt{nightly-2026-08-16} and the Linux x86-64 reference verifier. Release envelope version $\valEnvelopeVersion$ uses the serialized common data in \path{docs/spec/verifier-profile/release-common.bin}. The production inner FRI parameters are blowup $16$, $57$ queries and $16$ grinding bits; outer recursion uses blowup $16$, $54$ queries and $22$ grinding bits with reduction arity $4$. Both extension degrees are $8$. The verifier initializes FRI mode $0$ before constructing common data or verifying a proof and keeps that mode fixed for its lifetime."

- [ ] #verifier-profile-designation-requirements {Normative rule on what the profile designates, spec.tex l.2276}

  > "The designated profile MUST identify the immutable source revision including vendored changes, locked dependencies, exact build settings and toolchain, verification entry points, network VK artifacts and release-envelope common-data artifact. Each release verifier profile MUST also designate $D_{\rm release}$ (Def.~\ref{def:envelope}). Each artifact MUST have an exact byte format and cryptographic digest."

- [ ] #verifier-profile-no-test-modes {Normative rule on runtime options and test modes, spec.tex l.2280}

  > "The profile MUST fix runtime options that change acceptance; developer or test modes MUST NOT substitute for the designated mode. Independent implementations MUST reproduce the designated acceptance behavior under the same trusted inputs, including parsing behavior. Changes affecting acceptance require an explicit consensus-version decision."

- [ ] #verifier-profile-vk-trust {Normative rule on VK trust and library defaults, spec.tex l.2286}

  > "Aggregate VK bytes are trusted network configuration. Release VK bytes are untrusted verifier-only data checked against the registered commitment and trusted envelope common data; they MUST NOT supply the common data themselves. Verifiers MUST use the designated profile and key rather than library defaults."

## Consensus spec — §Security and formal verification, §Constants (sec:security, sec:params)

- [ ] #spec-soundness-target-124 {Cryptographic security paragraph, §Security and formal verification, spec.tex l.2296}

  > "The designated recursive proof system targets classical soundness bounded above by approximately 124 bits through its commitment hash; the concrete bound and its cryptographic assumptions are given in the accompanying soundness analysis [11]."

- [ ] #spec-artifact-bundle-normative {Normative artifact bundle paragraph, §Constants, spec.tex l.2311}

  > "Bundle version $5$ has manifest SHA-256 815c7793f73db779532b907494de391c958c0b7099b81a5b1e6bbb41ad3ae25f and is enumerated in \path{docs/spec/spec-artifacts.json}, which records the specification, rules and export versions and the exact SHA-256 and byte length of each file. The listed files and stated scopes are normative; unlisted files are not. The bundle includes \path{conformance/consensus_constants.json}, the generated TeX values, the width-$24$ hash and Bitcoin-anchor profiles, envelope pins and selected conformance suites. Generated TeX MUST reproduce those source values. Vector inputs and expected results constrain only their stated cases."

- [ ] #agg-constants {Constants table entries relevant to the aggregate, spec.tex l.2370}

  > "\texttt{AGG\_LAG} & $\valAGGLAG$ blocks \\ \texttt{MAX\_AGG\_SIZE} & $\valMAXAGGSIZE$ bytes, including framing \\ \texttt{HIST\_PEAKS}; \texttt{HIST\_MAX\_HEIGHT} & $\valHISTPEAKS$; $\valHISTMAXHEIGHT$ \\ [...] \texttt{MAX\_BRIDGE\_PROOFS} & $\valMAXBRIDGEPROOFS$ lock, register and release operations per block \\ \texttt{MAX\_RELEASE\_BATCHES} & $\valMAXRELEASEBATCHES$ batch release proofs ($\Pi_{\mathrm{meta}}$) per block"

- [ ] #genesis-network-pins {Normative rule, ¶"Genesis and network pins", spec.tex l.2387}

  > "The operational genesis header and identifier are not disclosed here. The dummy value is illustrative and does not designate a network. A network definition MUST fix the exact genesis header and identifier, the exact \texttt{MAX\_TARGET} and its compact encoding, ring depth and profile-designated verifier-key bytes and digests. [...] Different ring depths require their corresponding network keys."

- [ ] #genesis-definition {Definition of genesis, ¶"Genesis and network pins", spec.tex l.2397}

  > "Genesis has height zero, no coinbase, transactions or releases, and no registered spend layers. It has no serialized producer body. Its parent identifier is $0^{32}$ and its base fee is $\FFEE$. Its payload root is the value fixed in the network-designated genesis header. Its state and ring are empty. Genesis roots for ring depth $7$ are listed in \S\ref{app:kat}. The configured genesis header MUST satisfy the header rules, including PoW. Conformance fixture headers do not select a network's genesis."

- [ ] #signing-domain-binding-in-proof {Normative rule, ¶"Transaction signing domain", spec.tex l.2405}

  > "Each network definition MUST fix an unsigned $32$-bit \texttt{network\_id} and a schedule of unsigned $32$-bit \texttt{fork\_id} values. Activation heights MUST strictly increase, starting at zero; identifiers MUST NOT repeat within the schedule. At inclusion height $h$, the entry with greatest activation height $\le h$ applies, including during historical validation and reorgs. Networks requiring replay isolation MUST use distinct \texttt{network\_id} values. [...] Native signature validation and the composed block proof MUST bind the digest to the configured pair at the authenticated block height. Transactions MUST NOT select either value; neither is a transaction wire field."

- [ ] #bridgeimt-genesis-sentinel {Definition "Bridge indexed Merkle trees (IMTs)" (def:bridgeimt), genesis and key rules, spec.tex l.549}

  > "The registry and nullifier trees use the depth, capacity and node hash of Def.~\ref{def:depth}. Each occupied leaf stores a Word key and a successor $(\mathit{next\_index},\mathit{next\_value})$. Keys are ordered lexicographically by unsigned limbs, limb~$11$ first; successor value zero denotes $+\infty$. Zero is reserved for the sentinel and MUST NOT be inserted as a real key. The key is not a slot index. At genesis, slot~$0$ holds the tree-specific hashed sentinel with key zero and successor $(0,0)$; all other slots are $\EMPTY$. The next index $i_{\rm next}$ is initially $1$. Each tree admits at most $\mathrm{CAPACITY}-1$ real entries."

- [ ] #nullifier-sentinel-genesis-kat {Definition "Nullifier set" (def:nullifierset), leaf and sentinel, spec.tex l.571}

  > "A leaf and its sorted-successor pointer hash as $\mathrm{leaf}=\htwo(v,\htwo(\mathit{next\_value},[\mathit{next\_index},0^{11}]))$. The sentinel uses this leaf formula with $(v,\mathit{next\_value},\mathit{next\_index})=(0,0,0)$. Only insertion and predecessor-pointer updates are permitted. Implementations MUST reproduce \path{conformance/nullifier_kats.json}, including the genesis root."

- [ ] #registry-genesis-sentinel {Definition "Bridge registry" (def:registry), ¶Genesis, spec.tex l.631}

  > "\paragraph{Genesis.} The sentinel's $\mathit{anchor\_state}$, counter, balance and last-advance height are zero. It uses the leaf hash above. The resulting genesis root is pinned in \S\ref{app:kat}."
  >
  > (Leaf hash, from the same definition: "$\mathit{mutable} := \htwo(\mathit{anchor\_state},\ \mathit{aux})$, $\mathrm{leaf} := \htwo(\htwo(\mathit{chain\_id},\ \mathit{mutable}),\ \htwo(\mathit{next\_value},\ [\,\mathit{next\_index},0^{11}\,]))$" with $\mathit{aux} := [\,\mathrm{DOM\_REGISTRY},\ \mathit{mono}_{\mathrm{lo}},\ \mathit{mono}_{\mathrm{hi}},\ \mathit{bal}_0,\ldots,\mathit{bal}_3,\ \mathit{lah}_{\mathrm{lo}},\mathit{lah}_{\mathrm{hi}},\ 0^3\,]$.)

- [ ] #kat-genesis-roots-table {Appendix "Known-answer vectors" (app:kat), genesis root table and display convention, spec.tex l.2454–2475}

  > "Root Words below use display hex: concatenate each canonical limb as eight hex digits in limb-index order. This differs from wire encoding, which emits each limb as four little-endian bytes (Def.~\ref{def:word}). [...] $R_{\mathrm{genesis}} = z_{30}$ (empty depth-$30$ state tree) & 0b0d385d…b2270d \\ $Q_{\mathrm{genesis}} = z_8$ (empty depth-$7$ ring) & 7d4c31d1…e0d65c \\ $\mathit{registryRoot}_{\mathrm{genesis}}$ & 7a975ed4…7ba0ef \\ $\mathit{nullifierRoot}_{\mathrm{genesis}}$ & 606ef4ca…31ef1d \\ $\mathit{bridgeRoot}_{\mathrm{genesis}}$ & 57a58162…b51f0b"

## Verifier profile (docs/spec/verifier-profile.json, docs/spec/verifier-profile/README.md) — normative

- [ ] #vp-entry-points {verifier-profile.json "entry_points"}

  > "\"entry_points\": { \"aggregate\": \"specie_verify_aggregate\", \"release\": \"specie_accept_batch_release_stateless\", \"receipt\": \"specie_verify_history_receipt\", \"mode_setter\": \"specie_fold_set_fri_mode\", \"mode_getter\": \"specie_fold_active_fri_mode\" }"

- [ ] #vp-runtime-fri-mode-and-inner-fri {verifier-profile.json "runtime"}

  > "\"runtime\": { \"fri_mode\": 0, \"initialization\": \"Call specie_fold_set_fri_mode(0) before verification or common-data construction; require specie_fold_active_fri_mode() == 0 and prohibit subsequent mode changes.\", \"inner_fri\": { \"log_blowup\": 4, \"num_queries\": 57, \"proof_of_work_bits\": 16 }, \"extension_degree\": 8, \"hash_output_elements\": 8, \"inner_extension_degree\": 8 }"

- [ ] #vp-aggregate-key-and-outer-fri {verifier-profile.json "aggregate" (format, PI count, outer FRI, keys)}

  > "\"format\": \"VerifierCircuitData<KoalaBear, Poseidon2KoalaBearConfig, 8, 8>, SpecieGateSerializer; verifier-only data followed by common data\", \"public_inputs\": 587, \"degree_bits\": 17, \"outer_fri\": { \"rate_bits\": 4, \"cap_height\": 4, \"proof_of_work_bits\": 22, \"num_query_rounds\": 54 }, \"keys\": [ { \"ring_depth\": 7, \"path\": \"conformance/mainnet/fold_vk.bin\", \"bytes\": 1525, \"sha256\": \"e1582045e24bfd72a414ce0948d380df28c267569a03d452fb0df5c2c771830f\" }, { \"ring_depth\": 3, \"path\": \"conformance/regtest/fold_vk.bin\", \"bytes\": 1525, \"sha256\": \"060db0266c21b2bc11541edb35824ac6e33112934b27bb5d7140ac9e4d7eb67e\" } ], \"baked_genesis_network_bindings\": { \"2\": \"b6d0...deac\", \"3\": \"6ce4...6877\" }, \"reduction_strategy\": { \"kind\": \"constant_arity_bits\", \"arity_bits\": 2, \"final_poly_bits\": 5 }"
  >
  > (Known, pending per operator: these checked-in keys and profile predate the recursion-profile raise in source, 23/59/62.)

- [ ] #vp-release-profile {verifier-profile.json "release"}

  > "\"envelope_version\": 1, \"common_data\": { \"path\": \"docs/spec/verifier-profile/release-common.bin\", \"bytes\": 765, \"sha256\": \"2606d318...7d073\", \"format\": \"CommonCircuitData<KoalaBear, 8, 8>, SpecieGateSerializer\" }, \"proof_format\": \"ProofWithPublicInputs<KoalaBear, Poseidon2KoalaBearConfig, 8, 8>::from_bytes with designated common data\", \"vk_format\": \"VerifierOnlyCircuitData<Poseidon2KoalaBearConfig, 8, 8>::from_bytes\", \"statement_public_inputs\": 49, \"wrapper_public_inputs\": 57, \"degree_bits\": 15, \"dummy_table\": { \"rows\": 2, \"columns\": 1, \"entries\": \"all zero\" }, \"d_release\": [815330850, 581819694, 1895071877, 952957672, 1011016085, 558267970, 559611622, 1927623686]"

- [ ] #vp-acceptance-scope {verifier-profile.json "acceptance_scope"}

  > "\"acceptance_scope\": \"Proof decoding, cryptographic verification and public-input checks at the named entry points. Native block validity, registered trust inputs and network selection are independently required. Local process failure is not an acceptance verdict.\""

- [ ] #vp-source-and-build-pins {verifier-profile.json "source_tree_objects", "dependency_lock", "build.toolchain"}

  > "\"source_tree_objects\": { \"prover/fold\": \"072f22f4a81781dfc5422ef43fdd779851251000\", \"prover/validity\": \"f5ae6516c92c12af29a93678414a45aae42be4a0\", \"conformance/mainnet/fold_vk.json\": \"d5d1ce5c...\", \"conformance/regtest/fold_vk.json\": \"c447ebd0...\" }, \"source_overlay\": [], \"dependency_lock\": { \"path\": \"prover/fold/Cargo.lock\", ... }, \"build\": { \"toolchain\": \"nightly-2026-10-08-x86_64-unknown-linux-gnu\", ... \"command\": \"cargo +nightly-2026-10-08 build --locked --release -p specie-fold --lib --bin export_verifier_profile\" }"
  >
  > (Note: the spec's ¶Designation says Rust \texttt{nightly-2026-08-16}.)

- [ ] #vp-readme-production-mode {verifier-profile/README.md, opening and final line}

  > "[`../verifier-profile.json`] designates the verifier: the prover source trees it was built from, the production runtime mode, the release common data, the aggregate keys for capacity classes 128, 256 and 512, and a Linux x86-64 reference binary. The maximum proving load is 512 and the derived fee target is 256. [...] The aggregate keys bind the testnet and regtest genesis blocks. [...] A verifier initializes production mode before its first verification and does not change it afterwards."

- [ ] #vp-readme-release-common-roundtrip {verifier-profile/README.md, Files table}

  > "`release-common.bin` | The `CommonCircuitData<KoalaBear, 8, 8>` encoding, serialized with `SpecieGateSerializer`. The exporter builds it twice at production FRI, compares the bytes and checks a deserialize/serialize round trip. [...] `acceptance.json` | 23 C-ABI cases run against the reference binary: six aggregate cases and a live-genesis case for each ring depth, and nine release cases."

## Spec artifact bundle and conformance pins (docs/spec/spec-artifacts.json, conformance/mainnet/fold_vk.json, conformance/rebake_provenance.json) — normative per bundle

- [ ] #artifacts-network-and-profile {spec-artifacts.json, network section}

  > "\"publication_genesis\": { \"identifier_hex\": \"0000000000000000000000000000000000000000000000000000000000000000\", \"role\": \"dummy publication value; not an operational network pin\" }, \"verifier_profile\": \"docs/spec/verifier-profile.json\", \"genesis_rule\": \"the selected network definition fixes the exact header and identifier subject to the specification genesis-validity requirements\""

- [ ] #artifacts-fold-vk-scope {spec-artifacts.json, files entry for conformance/mainnet/fold_vk.bin}

  > "\"path\": \"conformance/mainnet/fold_vk.bin\", \"sha256\": \"e1582045e24bfd72a414ce0948d380df28c267569a03d452fb0df5c2c771830f\", \"bytes\": 1525, \"normative_scope\": \"depth-7 chain-aggregate verifier data; network bindings as recorded in the verifier profile\""
  >
  > (Other KAT families carry "normative_scope": "conformance cases only; not network genesis or verifier designation".)

- [ ] #conf-mainnet-fold-vk-pin {conformance/mainnet/fold_vk.json, full content}

  > "{ \"status\": \"production\", \"fold_vk_sha256\": \"e1582045e24bfd72a414ce0948d380df28c267569a03d452fb0df5c2c771830f\", \"classes\": [128, 256, 512], \"fri\": { \"log_blowup\": 4, \"num_queries\": 57, \"pow_bits\": 16 }, \"outer_fri\": { \"rate_bits\": 4, \"num_query_rounds\": 54, \"pow_bits\": 22, \"cap_height\": 4 }, \"degree_bits\": 17, \"num_public_inputs\": 587, \"recursion_config\": \"standard_recursion_config_kb (174w/64rw/21ch/sec100)\", \"generator\": \"specie-fold gen_fold_vk\" }"

- [ ] #conf-rebake-provenance-gates {conformance/rebake_provenance.json}

  > "\"_comment\": \"AUTO-GENERATED by ci/rebake_stamp.sh. Records WHICH snapshot the vendored artifacts came from and the state of each downstream gate. A gate that did not run says not_run, never green.\", \"snapshot_commit\": \"ce44a448dec0264b1ead18e091e622d08ad7373d\", \"snapshot_dirty_files\": 26, [...] \"fold_vk_sha256\": { \"mainnet\": \"e158...830f\", \"regtest\": \"060d...7e67e\" }, \"gates\": { \"artifacts\": \"green\", \"extract\": \"green\", \"census\": \"green\", \"release_kats\": \"green\", \"span_pin\": \"not_run\", \"lean_proofs\": \"not_run\", \"acceptance\": \"not_run\" }"

## Node spec: Aggregate Proof Handling (node/specs/PROOF-HANDLING-SPEC.md) — normative for the node: §1 model, gate, fork choice and persistence

- [ ] #phs-scope-policy-layer {Preamble}

  > "Scope: how Rule-aggproof aggregates move between nodes and gate block connection. The proof system itself — fold circuit, capacity classes, VK pinning — is out of scope. Proof handling stays at the policy layer rather than being consensus-committed (see §D6)."

- [ ] #phs-ivc-model {§1 Model}

  > "The fold is IVC: `agg(k)` attests the genesis-anchored chain `0..k`, so a newer aggregate on a branch subsumes every older one on it. A node retains exactly one aggregate: `agg_active`, the newest verified aggregate on its active chain. `cursor` is its height, or `none` if none is held. `none` compares below any height."

- [ ] #phs-coverage-def {§1 Model, `coverage(X)` definition}

  > "`coverage(X)` | derived: the maximum height among held aggregates — `agg_active` and any `ACQUIRING` object — that lie on branch X; `none` if neither does. At most two objects are ever consulted. Not stored state"

- [ ] #phs-gate-and-ramp {§1 Gate and base case, base-case short-circuit}

  > "**Gate.** A block `B` at height `N` on branch `X` connects iff `coverage(X) ≥ N − AGG_LAG`. (Floor rule; §D1.) Base case (genesis ramp). The gate passes unconditionally when `N ≤ AGG_LAG`: the required height is clamped at `0`, and genesis needs no proof because it is the anchor every aggregate binds to. [...] D2's IBD exemption does not cover this case. Implementations MUST short-circuit before computing the floor, so the floor is `≥ 1` wherever the coverage comparison runs and `none` never satisfies the gate against a non-positive bound."
  >
  > "The gate is stated via `coverage(X)` because an `agg_active` at or below the fork point is on the shared prefix and therefore on the target branch too, so it can cover target blocks with no `ACQUIRING` object at all."

- [ ] #phs-connectable-prefix {§1 Fork choice, connectable-prefix formula}

  > "A branch `X` is an activation candidate only if its connectable prefix outworks the active tip. The connectable prefix is the blocks whose bodies are present and which the gate would pass: `connectable_prefix(X) = min( highest CONTIGUOUS body height on X , coverage(X) + AGG_LAG )` [...] The gate and this formula MUST read the same `coverage(X)`. Consulting only the `ACQUIRING` object here yields an empty prefix whenever `ACQUIRING` is unset. [...] The gate is a second availability predicate alongside body-availability, evaluated fresh every pass."

- [ ] #phs-persisted-cursor-reverify {§1 Persistence}

  > "`agg_active` MUST survive a restart — both the bytes and the cursor that names them. [...] A cursor restored from disk MUST be verified before it is trusted, because the gate consults the cursor without re-checking. Restart is a re-adoption: one verify of the newest aggregate on the active chain, or, if the newest files are corrupt, failed verifies up to the startup walk bound."

- [ ] #phs-cursor-monotonic-branch-current {§1 Cursor monotonicity and Branch-currency}

  > "`agg_active` is replaced only by a verified aggregate of strictly greater height on the active chain, or by a successful `ACQUIRING` aggregate at a switch. It never regresses otherwise. [...] Any read of coverage — for the gate, for serving, or for the pull trigger — MUST reflect the current active chain. A reorg can move `agg_active`'s block off the active chain without any adoption event. [...] The cursor is a valid fast path only where it is separately branch-checked, as in the gate's `coverage(X)`."

## Node spec: Aggregate Proof Handling (node/specs/PROOF-HANDLING-SPEC.md) — normative for the node: §2–§5 requirements, wire, adoption, serving, reorg and bounds

- [ ] #phs-r4-verify-own-header-tree {§2 Requirement R4}

  > "A node MUST verify against its own view of the header tree before adopting or re-announcing. Bad proof for a block we hold (`rc > 0`) → penalise. Ancestor unknown, nothing checkable (`rc < 0`), or not on the active chain / current acquisition target → discard silently, no penalty."

- [ ] #phs-r9-retain-not-invalidate {§2 Requirement R9}

  > "A block that cannot connect for want of coverage MUST be retained, not invalidated — never marked invalid, never marking descendants invalid, never penalising the sender. Gate outcomes MUST NOT be memoized per block."

- [ ] #phs-wire-coverage-branch-comparison {§3 Wire, INV handling and general height-comparison rule}

  > "Announcements carry no height and need none — the hash is a block hash, so the receiver resolves the height locally: on INV(MSG_AGGPROOF, A): idx = LookupBlockIndex(A); if !idx -> skip # no block A: nothing to verify against; if idx->nHeight <= coverage(branch(A)) -> skip # not newer ON ITS OWN BRANCH; else -> GETAGGTIP. [...] General rule: anywhere a height is compared to \"what we already have\", the right-hand side MUST be `coverage(X)` for the branch in question — `cursor` only when the branch is the active chain."

- [ ] #phs-adopt-table {§4.1 Adopt, ordered checks and decision table}

  > "On `AGGPROOF(A, bytes)`, in this order (each check runs before the more expensive work that follows it; a verify is ~7 ms of CPU, §11): 1. Solicitation check. Accept only from the peer holding the current outstanding request (§4.3). Otherwise discard without verifying. [...] 2. Size ceiling. Discard, without verifying, anything larger than the cap (§5). Do not penalise (see below). 3. Verify against our own view of the header tree (R4). | verifies; on the active chain; `height(A) > cursor` | adopt: replace `agg_active`, re-announce, trigger §4.4's activation re-run | verifies; on the current acquisition target (§4.6); newer than that target's held aggregate | store into `ACQUIRING` [...] | verifies; on neither, or not newer | discard | bytes are bad — the verifier rejected a proof for a block we hold and can check | penalise | we could not judge — ancestor unknown, or no VK pinned for this ruleset, or oversize | discard, no penalty"

- [ ] #phs-no-vk-pinned-rc {§4.1 Adopt, return-code note}

  > "The penalise decision is not a sign test on the return code. The verifier's \"no VK pinned for this (ruleset, ring_depth)\" shares the positive range with its genuine reject codes, so `rc > 0 ⇒ penalise` would ban honest, upgraded peers at a rules activation. Every input we cannot evaluate (an unknown ancestor, a missing VK, an oversize proof) is logged for the operator and never treated as peer misbehaviour. There is no proof store and no orphan-proof cache. Anything not adopted is dropped."

- [ ] #phs-acquiring-not-served {§4.3 Serving (R2)}

  > "Serve `agg_active` if we retain one; else `NOTFOUND`. A node holding only an `ACQUIRING` aggregate therefore answers `NOTFOUND` [...]. The `ACQUIRING` aggregate is never served, even to a request hinting at that branch; it exists for our own switch decision. [...] Any other transport that serves the same object (e.g. an HTTP/REST light-client surface) must carry the same per-identity limit."

- [ ] #phs-miss-handling-no-memo {§4.4 Miss handling: retain, do not invalidate}

  > "A block failing the gate is retained and left unconnected: 1. MUST NOT mark the block or its descendants invalid. 2. MUST NOT loop within an activation pass: abort cleanly, retry when a cursor advances, on any new best header, or on any block-body arrival. [...] 3. Any adoption raising a cursor (§4.1) MUST trigger one activation re-run. That is the entire reconsideration mechanism — fork choice recomputes what is connectable. 4. Gate outcomes MUST NOT be memoized: they are recomputed every pass, never stored per block."

- [ ] #phs-reorg-target-full-work {§4.6 Reorg, acquisition target}

  > "Fork choice (§1) already forbids activating a branch whose connectable prefix does not outwork the active tip, so no disconnect-ordering rule is needed: a branch we cannot connect is not a candidate. When fork choice identifies a branch that outworks the active tip on full work but not on connectable work, the node sets `ACQUIRING(target)` and pulls with the target's tip as hint (§4.3). One target at a time. On a successful switch the acquired aggregate becomes `agg_active`. The target is the full-work leader, never the connectable-work leader."

## Node spec: Aggregate Proof Handling (node/specs/PROOF-HANDLING-SPEC.md) — normative for the node: §6–§11 invariants, rationale, decisions and reference figures

- [ ] #phs-invariant-i18-i20 {§6 Invariants I18, I20, I8}

  > "I8 | Forged and unsolicited both rejected | (a) garbage in response to a request → reject + `Misbehaving`. (b) valid but unsolicited → discarded without verification [...] I18 | Unavailable ≠ invalid, for every input | a proof we cannot judge — unknown ancestor, no VK for its ruleset, oversize — is discarded with no penalty; only a proof the verifier rejects is `Misbehaving` [...] I20 | Coverage/serving is branch-current | after a reorg deeper than the cursor's lag, serving MUST NOT offer the abandoned branch's aggregate and coverage MUST NOT report its height"

- [ ] #phs-invariants-i5-i12-i16 {§6 Invariants I5, I12, I16}

  > "I5 | A late proof does not invalidate a block | gate-fail a block, supply a newer aggregate — it MUST connect, MUST NOT have been marked invalid. [...] I12 | Reorg never strands, never loses work | (a) no aggregate obtainable → MUST NOT disconnect. (b) obtainable but covering only a lower-work prefix → MUST NOT switch [...] I16 | Coverage survives a restart | adopt an aggregate, restart the node, then ask for coverage of a block below it on the same branch: MUST be unchanged"

- [ ] #phs-replayed-old-aggregates {§7 Rationale, Solicitation check}

  > "Replayed valid, old aggregates verify, so R4 never penalises them, and each costs ~447 KB plus a verification; they are therefore discarded before verification. The predicate is \"a request is outstanding to this peer\", not \"it matches what we asked\", because a peer may legitimately answer from a different branch than the hint."

- [ ] #phs-rationale-rc-wrong-vs-cannot-tell {§7 Rationale, `rc > 0` vs `rc < 0` (R4)}

  > "Verification MUST distinguish *wrong* from *cannot tell*. Collapsing them bans honest peers during sync — a node still fetching blocks legitimately receives proofs for ancestors it does not have."

- [ ] #phs-rationale-single-retained-shared-prefix {§7 Rationale, Single retained aggregate}

  > "A more-work branch forking below the cursor can be neither activated (gate fails) nor have its aggregate adopted (not on the active chain). The fetch into `ACQUIRING` breaks that livelock [...] No rule is needed for which of two held aggregates covers a block on the shared prefix: a reorg disconnects only above the fork point, so shared-prefix blocks are never re-gated."

- [ ] #phs-d2-ibd-exemption {§9 Decision D2 "IBD scope: tip-only"}

  > "A syncing node needs exactly one proof, the newest. Switch criterion: the gate is enforced once out of initial sync (`IsInitialBlockDownload`), and always for any block at a height above the best-known header, regardless of that signal. D2 does not replace §1's base case: on a fresh chain every block is above the best-known header, so this exemption does not apply during bootstrap. An inexact criterion is safe because the fold is IVC: a node that re-executed history ungated still cannot extend without coverage, and the first aggregate it adopts attests `0..k`, covering everything it validated without a proof (comparable to `assumevalid`, with a proof as the anchor)."

- [ ] #phs-d3-d4-no-backfill-source-agnostic {§9 Decisions D3 and D4}

  > "D3 — backfill: none. No ordinary node retains historical aggregates `agg(H)`, and re-folding is O(chain): a node can audit itself but cannot attest a past height to a third party. Point-in-time attestation, if needed, is an optional archival or retention service, not a consensus matter. [...] Proof production is done by operators running provers. The proof is a gossiped side-artifact and the connect gate is source-agnostic: nothing in the block or header depends on who produced it. [...] Retention beyond `agg_active` is policy, not consensus; pruning older aggregates is consensus-safe by IVC subsumption."

- [ ] #phs-verify-reference-params {§11 Reference figures, verify time}

  > "verify time | 26.5 ms p50 / 27.6 ms p99 (production FRI 108q/pow16, the 446,615 B aggregate above, n=200) | `node/test/bench/verify_bench.cpp`"

## Node spec: Aggregate Producer (node/specs/FOLD-PRODUCER-STATE-MACHINE.md) — normative for the node

- [ ] #fpsm-cov-derivation {§1a Derived: cov(B)}

  > "`cov(B)` for the active branch `B` is the highest height `H` such that the aggregate store holds a verified aggregate for `B`'s block at `H`, contiguously covered from `B`'s base. It is computed by walking `B`'s blocks and probing the store by block hash, the same branch-aware predicate the coverage gate applies (`OnSameBranch` / `CoverageForBranch`). The node MUST re-derive `cov(B)` whenever `B` changes (tip advance or reorg) [...]"

- [ ] #fpsm-verified-only {§1b Verified-ness of an aggregate}

  > "An aggregate is verified if it was checked by the fold verifier before being stored, either by the peer-relay path (`VerifyAndStoreAggregate`) or by the producer's own produce-time verify. The node MUST treat only stored, verified aggregates as coverage or as a fold input, and MUST NOT store or fold on an unverified aggregate. The verifier is stateless and runs on the daemon's `.verify` socket or in process (`MakeFoldVerifier`); its internals are out of scope."

- [ ] #fpsm-permanent-rc {§3 Disposition polarity, Permanent}

  > "Permanent (rc > 0). The daemon reports a produce/verify disagreement: the supplied inputs do not authenticate against `prev_agg`'s committed roots, or the produced aggregate fails its own verify. [...] The node MUST halt production visibly (HALTED, §5) [...]"

- [ ] #fpsm-fold-inputs {§4 The node's side of the FOLD call}

  > "`prev_agg` — `agg(H-1)`, taken only from the aggregate store (§1b); empty for the base step. Specie genesis is height 0; the first fold is height `H==1`, whose `prev_agg` is empty (it folds onto the daemon's internal genesis), so there is no `agg(0)` and the node MUST NOT expect or store one. The node MUST NOT supply un-vetted bytes from any other source. `block_wire` — the 292-B header ‖ producer body for block `H`. `witness_bundle` — the Merkle multiproofs the fold consumes, extracted against `R_{H-1}` per §7. The node MUST ensure the bundle was extracted against the CoinState whose root equals block `H-1`'s committed `stateRoot` (§7b) before issuing the call."

- [ ] #fpsm-daemon-guarantees {§4 Daemon guarantees}

  > "(a) `FOLD` is a pure function of its arguments given the VK, so re-issue is safe and there is no cursor to manage; (b) the daemon verifies the supplied witness in-circuit and fails closed (`rc>0`) on a bundle that does not authenticate; (c) the daemon returns a typed reason identifying the failed weld, whose sign obeys §3 (decode/version/size = `rc<0`; root/π disagreement = `rc>0`), never collapsed to a single code."

- [ ] #fpsm-identity-bridge-aggregate {§4, per-call derivation}

  > "For a block without a bridge operation, the daemon builds the identity bridge aggregate from the node-supplied registry/nullifier roots and its fixed sample proofs, and may memoize it by that root pair (prover spec §4). This holds no chain state and needs no `RESET`."
  >
  > (Compare #chainagg-bridge-branch-selector: "without requiring an identity bridge-aggregate proof".)

- [ ] #fpsm-sequential-prev-agg {§5 Producer state machine, sequential proving}

  > "The node MUST prove blocks sequentially (`H = cov(B)+1`), one `FOLD` in flight at a time, because the cyclic-IVC fold requires `prev_agg = agg(H-1)`."

- [ ] #fpsm-i1-store-derived-cursor {§6 Invariant I1}

  > "I1 (store-derived, branch-relative cursor). The node MUST re-derive `cov(B)` from the durable aggregate store against the active branch — never a cached scalar, never decremented by arithmetic. A daemon restart MUST NOT move `cov`; a reorg MUST re-derive it. [...] An implementation MAY memoize per branch epoch and bound the walk to the uncovered suffix, as the `CoverageHeight` / `kServeWalkLimit` walk does."

- [ ] #fpsm-i5-durable-before-advance {§6 Invariant I5}

  > "I5 (durable-write-before-advance). `cov(B)` MUST advance past `H` only after `agg(H)` is confirmed durable in the store. A failed store write is the node's own fault (disk/IO), retried or halted as SYSTEM_ERROR; it MUST NOT mark the block failed and MUST NOT advance the cursor."

- [ ] #fpsm-i7-inflight-commits {§6 Invariant I7}

  > "I7 (an in-flight FOLD always commits). A `FOLD(H)` that completes after a reorg made `B@H` non-active MUST be committed (obeying I5), never discarded or treated as stale. The aggregate is valid for its block, the store is hash-keyed, and ADOPT recovers it on a flip-back."

- [ ] #fpsm-i8-adopt-identical {§6 Invariant I8}

  > "The node MUST treat a verified relayed aggregate and a self-produced one identically — both are coverage, both are valid `prev_agg`. It MUST NOT re-fold a height the store already covers on the active branch (ADOPT, §5)."

- [ ] #fpsm-restart-and-reorg-rederive {§8 Restart recovery and §8a Reorg}

  > "On restart the node MUST re-derive `cov(B)` from the aggregate store and resume producing from `cov(B)+1` against the durable CoinState (§1a/I1). It MUST NOT re-fold history [...] On a reorg to branch `B'` (fork at height `f`, any depth within the anchored-finality bound), the node MUST set the active branch to `B'` and re-derive `cov(B')` from the store (I1). It MUST NOT compute `min(cov, f)`: the store is hash-keyed and may already hold verified aggregates for `B'`'s blocks (relayed while `B'` was a side branch, or self-produced before an earlier bounce), so `cov(B')` MAY rise above `f`. Those aggregates MUST be adopted (ADOPT, I8) and the node folds only the uncovered suffix."

- [ ] #fpsm-design-rules-authority {§10 Design rules (node) 1–2}

  > "1. One authority per verdict. The CoinState is the sole authority for chain state (and thus for witnesses); the aggregate store is the sole authority for coverage. The node MUST NOT duplicate either in the daemon or assume the daemon holds them. 2. Coverage is availability, never a verdict. Follows CSM §3. A block is withheld for missing coverage, never condemned; coverage may go available→unavailable→available and the node MUST treat it as live state."

- [ ] #fpsm-fold-result-polarity {FOLD-PRODUCER-STATE-MACHINE, FOLD result classification (permanent / retriable / success) and "Never condemn"}

  > "The node MUST classify every `FOLD` result into exactly one of three polarities and act accordingly. [...] 1. Permanent (rc > 0). The daemon reports a produce/verify disagreement: the supplied inputs do not authenticate against `prev_agg`'s committed roots, or the produced aggregate fails its own verify. Once the node's own pre-send checks (§4/§7b) have passed, this is an inconsistency between the node's state and the proven state, which is a consensus fault. The node MUST halt production visibly (HALTED, §5) and MUST NOT retry the same block indefinitely. 2. Retriable, non-consensus (rc < 0). [...] transient (daemon unavailable, caught panic, resource failure): the node MUST re-issue `FOLD` with identical arguments. The prover spec guarantees that re-issue is safe. [...] Decode, version and size errors MUST take `rc < 0`, never `rc > 0`. [...] 3. Success (rc = 0). The node MUST durably commit the aggregate (§6/I5) before treating its height as covered. Never condemn. No producer result, including a permanent HALTED, MAY mark a block `BLOCK_FAILED_*` or condemn a branch."

- [ ] #fpsm-7b-pinned-snapshot-rh1 {FOLD-PRODUCER-STATE-MACHINE §7b Consistency — extract against a pinned snapshot, not by holding `cs_main`}

  > "The extraction MUST be atomic against a single root, and MUST NOT hold `cs_main` for the multiproof walk. [...] Under `cs_main`, O(1): the node MUST pin a consistent read view as of `R_{H-1}` and record its root, then release `cs_main`. Off `cs_main`: perform the ~60k reads against the pinned view. The pinned view MUST be `R_{H-1}`, and `H−1` is generally below the tip (coverage lags by up to `AGG_LAG`). A leveldb snapshot created now (`GetSnapshot()`) pins the KV state as of the live tip (`R_tip`); it does not reconstruct `R_{H-1}`. An as-of-`R_{H-1}` view comes from one of: a producer-trailing CoinState whose current root is `R_{H-1}` by construction (it applies `H`'s effects only after `agg(H)` commits, mirroring the FrontierFollower; the node uses this); a versioned engine that can serve a past root; or a snapshot retained from when `H−1` was connected. A view of the live tip MUST NOT be used as `R_{H-1}`."

- [ ] #fpsm-7b-stale-bundle {FOLD-PRODUCER-STATE-MACHINE §7b, closing paragraph}

  > "The `cs_main` hold for ASSEMBLE MUST be the O(1) pin, independent of block size. A block below a small reads threshold MAY extract inline under `cs_main`, but the snapshot path is the default and the one sized for the worst case. If the tip advanced such that the pinned view is no longer `R_{H-1}`, the node MUST emit `bundle_stale`, discard the set, and re-assemble against the current parent. It MUST NOT issue a `FOLD` on a stale bundle. The node's pinned-root check is the primary defense; the daemon's fail-closed weld (prover spec) is a backstop."

## Node spec: Chainstate state machine (node/specs/CSM-STATE-MACHINE.md) — normative for the node (coverage gate)

- [ ] #csm-coverage-latch {§ side-band state table, `m_coverage_latched`}

  > "`m_coverage_latched` | in-memory, session-scoped: populated on `ConnectTip` and seeded from the recovered active chain in `SeedCandidatesAfterRecovery` | a block that has already connected under the coverage gate; satisfies `PassesCoverageGate` without re-querying the live gate so a mid-reorg verifier outage never strands below the prior tip (invariant 2)"

- [ ] #csm-candidate-door-coverage {§1c Body resolution, candidate admission}

  > "The normal door (`TryAddBlockIndexCandidate`) gates three things: the own body (`Absent`/`CountedBodyless` is refused), the coverage predicate (invariant 7; §4 `ABORT_UNCOVERED`), and work ≥ the current tip. [...] Some re-add paths bypass the door by calling `AddTipCandidate` directly: the reorg old-tip re-add, recovery's leaf-scan, the parent after an `InvalidateBlock` disconnect, the parent after a FAILED-tip rollback, and genesis at `Initialize`. [...] Because of the bypass paths, the `CheckBlockIndex` completeness check MUST NOT assert that every candidate is connectable."

- [ ] #csm-not-yet-available {§ outcome classes, item 3 "Not-yet-available"}

  > "The block may be valid, but a transient prerequisite is missing (an aggregate not yet produced, a body not yet arrived, a verifier mid-operation). The CSM MUST withhold the block without condemning it, and MUST re-evaluate it when the prerequisite arrives. Coverage and body availability are live [...] state, never as a verdict on the block."

- [ ] #csm-uncovered-abort {§4 ConnectTip, Uncovered}

  > "**Uncovered** (the coverage predicate is false): `ConnectTip` MUST return `ABORT_UNCOVERED`. The block MUST be withheld and MUST NOT be condemned."

- [ ] #csm-abort-uncovered-dispositions {§4 Connect disposition table, `ABORT_UNCOVERED` rows and notes}

  > "`ABORT_UNCOVERED` (after a disconnect) | record the block coverage-stalled, then re-select within the same activation (see note) so the best covered chain wins [...] `ABORT_UNCOVERED` (linear extension) | leave the tip at the connected prefix (a *deferred halt*; see note) [...] On a linear `ABORT_UNCOVERED` the chain stops advancing at its last covered block: the tip stays valid and the node keeps running, serving and relaying that tip. The chain cannot extend past `AGG_LAG` without an aggregate. [...] It is cleared by availability alone: when the awaited aggregate lands, `ReconsiderCoverage` re-admits the withheld blocks and the next activation advances the tip."

- [ ] #csm-inv2-covered-latched {§ Invariants, 2 "Best-chain tip"}

  > "The active tip MUST be the chain of maximum cumulative work among chains that are fully bodied, not failed, covered, and above the finality floor. Here \"covered\" is latched at connect: coverage is a forward gate (invariant 7), so a block that connected while covered counts as covered for this invariant thereafter, even if the aggregate's live verdict later flaps to uncovered. Coverage withholds extending past the covered prefix (the deferred halt, §4 `ABORT_UNCOVERED`); it never retreats an already-connected tip [...]"

- [ ] #csm-inv7-availability-not-verdict {§5 Invariant 7}

  > "Availability is not a verdict. Coverage and body availability MAY transition available→unavailable and back. A transition to unavailable MUST NOT condemn a block."

- [ ] #csm-sideband-sets-empty-on-restart {§6 Restart recovery, side-band sets}

  > "All four in-memory side-band sets of §1b — `m_reconstruct_failed`, `m_coverage_stalled`, `m_blocks_unlinked`, and `m_counted_bodyless_strand` — are unserialized maps of live block-index pointers; they MUST start empty on restart and MUST NOT be assumed to survive it (nor may pending payloads or header-only blocks with no durable body)."
  >
  > (Contrast `m_coverage_latched`, §1b: "in-memory, session-scoped: populated on `ConnectTip` and seeded from the recovered active chain in `SeedCandidatesAfterRecovery`".)

- [ ] #csm-one-authority-admission-verdict {§8 Design rule: one authority per verdict}

  > "Each disposition verdict — connectability, coverage, prover result, condemn-versus-park — MUST have a single authority. An implementation MUST NOT decide the same verdict independently in more than one place [...] The admission verdict has one authority, reached through a chain. Four sites produce `AdmissionVerdict` values; only one decides it: `ChainstateManager::AdmissionVerdictFor` — memoizer: cache hit → MATCH, no sink → MATCH, else delegate. `CoinStateCommitSink::VerifyRootsForAdmission` — forwarder: calls the admission verifier; unwired → MATCH. `NodeContext::VerifyBlockRootsForAdmission` — the classifier, the only site deriving a verdict from facts. `state_commit_sink.hpp`'s virtual default — returns MATCH."

- [ ] #csm-admission-verdict-memo-match-only {CSM-STATE-MACHINE §1c "Parent-relative root admission"}

  > "the block's parent-relative consensus roots (`executionRoot`, `ringRoot`, `baseFee`) are verified there too, at selection, before the block is ever chosen: a lazy per-block verdict `{MATCH, TORN, LIE, DEFER}` (`IStateCommitSink::VerifyRootsForAdmission` → `NodeContext::VerifyBlockRootsForAdmission`), computed the first time selection considers a block and memoized in `m_admission_matched`. It re-derives those three roots from the block's body and its authenticated ancestry (`DeriveV9Transition` + `RequiredBaseFee`) and compares them to the header without committing. It does not check `stateRoot`, which needs the parent coin-state positioned at the parent, i.e. connect. Selection MUST NOT select any block whose verdict is not MATCH [...] A non-MATCH verdict is never memoized, so the next activation re-evaluates it and connects the branch once the cause clears, with no resubmission. [...] MATCH = the three roots re-derive to the header (eligible; memoized); LIE = `payloadRoot` matches and every consumed ancestor body authenticates, yet a PoW-committed root misses (a lying header, still only dropped); TORN = this block's stored body does not reproduce its own header (a wrong or torn local body); DEFER = an ancestor body the derivation needs is not usable yet."
  >
  > (Side-band table, §1b: "`m_admission_matched` | in-memory, session-scoped: dropped at restart | a block whose parent-relative roots (`execRoot`/`ringRoot`/`baseFee`) the selection-time admission verdict confirmed MATCH; a positive memo [...]")

- [ ] #csm-deep-check-memo-stale-window {CSM-STATE-MACHINE §3 "Disambiguation requirement" and "Scope of the check"}

  > "Before condemning on a value-rule or state-root failure, the CSM MUST run a deep coin-state consistency check at least once per process; if that check fails, the outcome MUST be treated as local-fault (halt), not block-invalid. [...] The deep check is `O(live coins)` [...] It is therefore memoized for the process: once the coin state verifies clean, later condemnations trust that result. This leaves a stale-pass window: if the coin state corrupts after a passing check, a subsequent value/state-root failure on an honest block is condemned on a stale result. [...] An implementation MAY tighten the bound by resetting the memo on any detected fault (so the next condemnation re-verifies), but MUST NOT make the check unconditional per condemnation, which reopens the DoS."

- [ ] #csm-inv6-assertions-on-in-production {CSM-STATE-MACHINE §9 invariant 6 "Cumulative-count integrity"}

  > "A block's cumulative transaction count MUST be either unset or exactly the sum of its own and its parent's counts. A stale value indicates upstream corruption of the count and MUST be handled as a local integrity fault (§3 local-fault): the implementation MUST halt and MUST NOT condemn the block or punish a peer. This implementation enforces it with a consistency assertion (an abort; assertions are on in production), which is a fail-fast halt, never a block verdict."

## Node spec: Node orchestration (node/specs/NODE-ORCHESTRATION.md) — normative for the node: ownership and locking, startup, block submission and connect-payload reconstruction

- [ ] #orch-o1-one-engine-single-lock {NODE-ORCHESTRATION §1 Ownership and locking invariants (normative), O1}

  > "O1 — one engine, CSM-owned. All state-engine access is serialized behind the single chain lock (`::cs_main`). No component reads the engine except through the CSM under that lock."

- [ ] #orch-o3-single-threaded-lifecycle {NODE-ORCHESTRATION §1, O3, and §2 preamble}

  > "O3 — single-threaded lifecycle. Startup and every connect run under `::cs_main`; one node per process. [...] `Startup` runs the steps below in order, under `::cs_main`. The ordering constraints noted in steps 2, 4, 6 and 10 are correctness dependencies."

- [ ] #orch-startup-pow-mode {NODE-ORCHESTRATION §2 Startup sequence, step 8}

  > "Select the proof-of-work mode (verify real PoW, or skip on a no-PoW regtest) before any block is connected or served."

- [ ] #orch-submit-single-entry-holds-lock {NODE-ORCHESTRATION §4 Block submission, preamble}

  > "`SubmitBlock` is the single entry for accepting a block, from both the P2P layer and the submit RPC. It holds `::cs_main` across the whole connect."

- [ ] #orch-submit-height-from-parent {NODE-ORCHESTRATION §4 Block submission, step 3}

  > "Derive the block's height as parent height + 1. Height MUST be taken from the block's own parent, never from the active tip: a competing-fork block arriving during a reorg does not extend the tip, and a tip-relative height would mis-derive its effects and wrongly reject the heavier chain."

- [ ] #orch-submit-recompute-bindings {NODE-ORCHESTRATION §4 Block submission, steps 4–5}

  > "Recompute the header↔body/state bindings from the block's own parent and height, before acceptance, and reject a mismatch as consensus-invalid (the sender's fault): `payloadRoot` from the body (`src/tx` body codec; conformance `producer_body_kats.json`); and the state transition — `stateRoot`, `ringRoot`, `executionRoot`, and `bridgeRoot` — from the decoded body over (parent, height). These are the node's CheckBlock-equivalent gate, recomputed at the one point where both the parsed header and the full body are in hand. 5. Register the block's `(body, effects)` as the pending payload keyed by block hash, so the commit that follows persists exactly the bytes whose roots were just verified."

- [ ] #orch-r1-reconstruct-from-durable-body {NODE-ORCHESTRATION §5 Connect-payload reconstruction, Invariant R1}

  > "On a reorg that re-connects an already-known block whose pending entry was consumed on its first connect, the cache misses. The node MUST then reconstruct the payload from the durable body, not default to an empty block [...] Invariant R1: the reconstructed effects MUST reproduce the block's committed `stateRoot` — it is the same derivation that validated the block at submission, so re-execution from the durable body is exact. A block with no durable body re-executes to the empty default (a genuinely empty block). The durable body, never the consumed cache, is the source of truth for re-execution."

## Node specs: Restart recovery, Reorg effects and Durable write ordering (node/specs/RESTART-RECOVERY.md, REORG-EFFECTS.md, DURABLE-WRITE-ORDERING.md) — normative for the node / inventories: crash recovery, reorg effects and multi-store write order

- [ ] #rr-stored-aggregates-reverify {RESTART-RECOVERY table, "Stored aggregate proofs" row and closing note}

  > "Stored aggregate proofs | `AggregateStore::Read` on demand by ancestor identifier | `Read` checks file shape and size; acceptance paths verify the proof against derived inputs. An absent or unreadable copy can be re-sourced. [...] The transaction-location index and stored aggregates are auxiliary: their absence must not change consensus validity."

- [ ] #rr-history-archive-authenticated {RESTART-RECOVERY table, "History accumulator archive" row}

  > "History accumulator archive | `HistoryStore::Load` through `HistoryAccumulator::Recover`; the history worker reconciles it after startup | Rebuilt header ancestry authenticates stored nodes, not just the stored marker; a mismatch is rebuilt before receipts are served"

- [ ] #rr-body-read-no-payload-check {RESTART-RECOVERY table, "Framed block bodies" row}

  > "Every read checks frame magic, length and trailing SHA-256. Validation and reconstruction paths separately compare the computed `payloadRoot` with the header; `ReadBody` itself does not."

- [ ] #reorg-effects-agg-cursor {REORG-EFFECTS table, `agg-cursor` row}

  > "`agg-cursor` | Observe coverage on the new branch; serving and coverage-height queries select from the active branch even if an old cursor names an abandoned block. An uncovered heavier branch does not force a disconnect. | `aggproof_retain_tests::cursor_does_not_survive_a_reorg_off_its_branch`; `::uncoverable_heavier_branch_causes_no_disconnect`"
  >
  > Preamble: "The six registered effects below are outside the state and bridge roots, so a root comparison does not by itself verify their local behavior."

- [ ] #dwo-separate-stores-tip-defines {DURABLE-WRITE-ORDERING, preamble}

  > "The node writes block bodies, coin state, block indexes and bridge state to separate stores. A batch in one store does not make writes to the others atomic. The committed tip pointer defines the visible chain; startup reconciles the other stores to it before serving."

- [ ] #dwo-genesis-fresh-store-only {DURABLE-WRITE-ORDERING table, `node_context.cpp::Startup` row}

  > "`node/src/node/node_context.cpp::Startup` | On a fresh store only: coin-state checkpoint → genesis index and tip in one BlockDB batch. | A committed store is recovered or refused; it is not reinitialized as genesis."

## Node spec: Relayed block-body format (node/specs/BLOCK-BODY-WIRE-FORMAT.md) — normative for the node

- [ ] #body-wire-producer-body-differs {BLOCK-BODY-WIRE-FORMAT, preamble}

  > "The producer body sent to the fold is a different framing: it begins with an emission value and uses self-delimiting transactions. [...] Genesis has no body. It is installed as a fixed anchor and identified by its hard-coded hash; its body is an empty byte buffer, and the rules in this document do not apply to it."

- [ ] #body-wire-release-batch-section {BLOCK-BODY-WIRE-FORMAT §Byte layout, release and batch-witness sections}

  > "if releases are present: u32 n_releases 1..=MAX_BRIDGE_PROOFS (32); n_releases × (Word chain_id | u64 gross | Word dest_owner | Word nf | u32 slot); u32 n_batches 1..=MAX_RELEASE_BATCHES (4); n_batches × (u32 b_cnt | u32 proof_len | proof | u32 vk_len | vk | 5 × Word params) with 1 <= b_cnt <= 32 and sum(b_cnt) == n_releases [...] A present zero-count release section, a missing or empty batch-witness section, `n_batches > 4`, `b_cnt == 0`, or `sum(b_cnt) != n_releases` fails decoding. The body has no trailing bytes."

- [ ] #body-wire-decode-bounds {BLOCK-BODY-WIRE-FORMAT §Decode and validity boundaries}

  > "For releases, `1 <= n_releases <= MAX_BRIDGE_PROOFS (32)`, each `gross <= MAX_RELEASE_AMOUNT (1,000,000,000)`, each slot is below `CAPACITY`, `1 <= n_batches <= MAX_RELEASE_BATCHES (4)`, each `1 <= b_cnt <= 32`, `sum(b_cnt) == n_releases`, and each batch proof (`<= 512 KiB`) and verifier key (`<= 256 KiB`) is length-bounded before allocation. Word canonicality is checked on all decoded fields. These checks are implemented in `DeserializeBlockBody`; parent-relative validity and state application happen later."

- [ ] #body-wire-release-item-binds-batch {BLOCK-BODY-WIRE-FORMAT §`payloadRoot` item projection, item 4 and closing}

  > "Each release item: its 156-byte statement (`chain_id | gross | dest_owner | nf | slot`), followed by `SHA256` of the encoding of the batch witness that covers it (`b_cnt | proof_len | proof | vk_len | vk | 5 × Word params`). Each release item is 188 bytes; the releases of one batch carry the same digest. [...] The transaction count, the release and batch-witness section counts and the outer transaction length prefixes are not items; they still affect parsing and validity. [...] The header's `payloadRoot` must equal the root recomputed from the decoded body."

## Node spec: Bridge-in relayer (node/specs/BRIDGE-IN-RELAYER.md) — release-verification paths only

- [ ] #relayer-abi-release-record-idx {§ Unplaced-to-C-ABI adapter}

  > "The frozen verifier-profile entry point `specie_accept_batch_release_stateless` (abi.rs) parses a placed-record slice of exact length `4 + 156 * b_cnt` bytes: `u32 b_cnt`; for j in 0..b_cnt: `Word chain_id | u64 gross_amount | Word dest_owner | Word nf | u32 idx`. [...] Verdict independence of `idx`: `accept_batch_release_stateless` (screen.rs) projects each record onto `BurnItem { gross_amount, dest_owner, nf }` and never reads `idx`; therefore, for any placement vector `[idx_0, …, idx_{b_cnt-1}]`, the C-ABI verdict with placeholder `idx = 0` is bit-identical to the verdict at block connect after `AssignPlacement` assigns real slots."

- [ ] #relayer-connect-release-verify-optional {§ Sequential connect pipeline, Step C, release verification and absent verifier}

  > "Release verification runs inside `ApplyBlock`: there is no separate verification pass and no pre-block snapshot. [...] If `verifier` is installed: call `specie_accept_batch_release_stateless` on the actual placed 156-byte records (`rc < 0` ⇒ `ApplyError::VerifierUnavailable` → `CommitResult::RELEASE_VERIFY_UNAVAILABLE` on required-verify net; `rc > 0` ⇒ consensus reject `BadReleaseProof`). If `!verifier && require_verify` ⇒ `VerifierUnavailable`."

- [ ] #relayer-fold-vk-generated {§ Constants}

  > "`node/src/consensus/fold/fold_vk.hpp` is generated by `cmake/gen_fold_vk.py`."

- [ ] #relayer-async-verify-tip-identity {§4 Ordered Admission Pipeline, preamble}

  > "Native FRI verification of `Π_meta` takes `~25–50 ms`. Full nodes MUST run every cheap structural and tip-state check **before** invoking the FRI verifier, and MUST guard the async verification→commit transition with tip-identity and atomic pool re-checks."

- [ ] #relayer-single-verify-worker {§4.1 Anti-DoS guardrails, item 2}

  > "Offload Phase B FRI verification to one dedicated worker thread servicing a `32`-slot P2P queue [...] and a separate `4`-slot local RPC queue [...], both deduplicated by `batch_id` via `pending_verify`. One worker thread keeps P2P I/O and block validation completely unblocked, sustains `~20–40` batch verifies/sec [...], and eliminates worker-vs-worker commit races."

- [ ] #relayer-phase-c-stale-tip-recheck {§4.2 Phase C — Atomic commit (under exclusive tip + release-mempool lock), step 7}

  > "Acquire the tip + release-mempool lock. Compare current `(cur_tip_hash, cur_tip_height)` with `(snap_tip_hash, snap_tip_height)`: If `rc < 0` (local verifier/ABI fault): discard without caching in either reject cache and without peer penalty. If `cur_tip_hash != snap_tip_hash` (stale tip — tip moved during async FRI verify): If `rc > 0`: MUST NOT add to `permanent_reject_cache` and MUST NOT penalize the sending peer. Drop cleanly. If `rc == 0`: Re-check current tip state under the lock: `cur_tip_height + 1 > AGG_LAG`, `chain_id` still registered, `RegWordsFor(chain_id) == reg_words`, `AnchorFor(chain_id) == live_anchor` (if anchor changed, re-run Phase B once against the new anchor), `release_net(cur_tip_height + 1, gross_j)` valid for all `j`, all `(chain_id, nf_j)` still unspent, `Σ gross_j <= cur_balance[chain_id]`. [...] Only after insertion succeeds, queue `INV(MSG_RELEASE_BATCH, batch_id)` to peers."

- [ ] #relayer-phase-a-regwords-fail-closed {§4.2 Phase A step 3, mandatory independent registration words}

  > "Look up `reg_words = BridgeState::RegWordsFor(chain_id)` [...] and `live_anchor = BridgeState::AnchorFor(chain_id)`. Both lookups are mandatory — if either is unexpectedly absent for a registered chain (local state corruption), fail closed as a local state/verifier fault (`rc < 0` semantics: do NOT pass `ZERO12`, do NOT fall back to witness-supplied words, do NOT penalize the peer). [...] Anchor rule: Do NOT compare `P_1` (`anchor_genesis`) against live `live_anchor`. Pass `live_anchor` directly into Phase B so `Π_meta`'s `BATCH_PI_ANCHOR` is pinned to the live anchor."

- [ ] #relayer-rc-negative-caught-panic {§4.3 C-ABI return-code polarity, `< 0` row}

  > "`< 0` (`-1`, `-2`, `-3` caught panic, `-100` `RELEASE_VERIFIER_UNAVAILABLE`) | Local verifier / ABI fault (our bug or missing/unavailable verifier) | Reject locally without peer penalty and without caching | Return `CommitResult::RELEASE_VERIFY_UNAVAILABLE` — MUST NOT condemn block as consensus-invalid"

## Prover spec: Fold prover interface (prover/fold/docs/fold-prover-interface.md): §1–§5 call, core, state, bridge aggregate and witness bundle

- [ ] #fpi-call-and-state {§1 The call}

  > "`fold(VK; prev_agg, block_wire, witness_bundle) -> agg(H) or a failure reason`. `VK`: the baked fold circuit and its constants. It does not depend on the chain and is the only state the prover keeps (§7). `prev_agg`: the aggregate at height H−1, at most `MAX_AGG_SIZE` (512 KiB). It is the same object nodes relay and store. It is absent for the first block. [...] The return code is signed: `0` means the aggregate is valid and the node commits it, `rc < 0` means retry, `rc > 0` means stop producing (§6.1)."

- [ ] #fpi-adapter-same-core {§2 Core and adapter}

  > "The core, `FoldCore` in `prover/fold/specie-fold/src/fold_core.rs`, implements the call in §1 and is the only code that touches the circuit. It holds only VK-side data. The adapter, `FoldProver` in `prover/fold/specie-fold/src/prove.rs`, holds the state trees, builds a bundle from each block and passes it to the core. Tests, benchmarks and single-machine development use it. Production does not. The adapter cannot produce a different result from the node path, because it runs the same core against the same VK, and a bundle it builds wrongly fails to prove."

- [ ] #fpi-proof-bytes-not-reproducible {§2, proof bytes}

  > "Proof bytes are not reproducible. The FRI proof-of-work search runs in parallel and returns whichever valid nonce a thread finds first. Every such nonce verifies, so two runs on identical inputs give different bytes with the same public inputs. Consensus depends on the public inputs and on verification under the shared VK, so tests that compare two paths compare `public_inputs` and verification, never bytes."

- [ ] #fpi-core-state-sample-proofs {§3 Where state lives}

  > "`cyc` | the fold circuit, whose verifier data is the consensus VK; `tgts` | per-step target handles; `class_sample_proofs` | filler proofs for the block-size classes not used by a block; `work_proofs` | proof-of-work target wraps, cached by `nBits`; `lock_sample`, `rel_sample`, `reg_sample` | sample proofs for the three bridge operation wraps; `reg_genesis`, `null_genesis` | genesis registry and nullifier roots; `burn_common` | the fixed burn-envelope circuit data. [...] The height comes from the block. The new state root and ring root are the header's claims and are not in the bundle (§6)."

- [ ] #fpi-bridge-aggregate-every-block {§4 Bridge aggregate}

  > "The fold verifies a bridge aggregate on every block. A block may contain at most one bridge operation (`MAX_BRIDGE_PROOFS = 1`). The producer refuses a block with more, and the circuit cannot prove one, because the aggregate's operation digest must equal the block's and a single-operation aggregate cannot match a digest of two operations. Block with a bridge operation: the core builds the aggregate from the bridge witness in the bundle (§5.3.1). Block without one: the core uses an identity aggregate that leaves the registry and nullifier roots unchanged. It depends on those roots, so the core caches it by the pair (`identity_agg_for`). Before proving, the core checks that the header's `bridgeRoot` equals the root derived from the aggregate's output registry and nullifier roots and the block's operation digest."

- [ ] #fpi-bundle-root-semantics {§5 The witness bundle, root semantics}

  > "The block circuit runs two folds over these segments: one proves each spent leaf is in the parent root R(H−1), the other computes the new root R′ from the parent root. [...] Only the parent-root siblings are sent; the prover rebuilds the changing ones by replaying the block's operations on a scratch tree. Registry and nullifier paths prove against the roots of the previous block, `registryRoot` and `nullifierRoot` at H−1, never against a root partway through the block. [...] For block `h` the bundle carries the coinbase preimages from ring slot `h % RING_SLOTS`, and the fold checks them against that slot's old leaf."

- [ ] #fpi-bundles-not-relayed {§5.2 Bundles are not relayed}

  > "That is fine between a node and its own prover, but bundles never go over the peer network. Peers relay only blocks and aggregates, and each producer builds its own bundles from its own state."

- [ ] #fpi-bundle-bridge-flag-count {§5.3 Wire format, bridge_flag}

  > "`bridge_flag` is 0, 1 or 2. With 0 the body ends there; with 1 an `op_tag` and a bridge witness follow (§5.3.1); with 2 a `count` from 2 to `MAX_BRIDGE_PROOFS` (32) and that many tagged witnesses follow, in block order. One operation is always flag 1, so a bundle has one encoding. [...] Decoding fails, always with `rc < 0`, on: a length over `MAX_BUNDLE_SIZE` (`TooLarge`), a wrong magic, version or depth (`StateDepthMismatch`, `RingDepthMismatch`), a flag other than 0, 1 or 2 (`BadFlag`), a flag-2 count outside 2 to 32 (`CountExceedsBound`), a tag other than 0, 1 or 2 (`BadBridgeTag`), a non-canonical `Word12`, or bytes left after the end (`TrailingBytes`)."
  >
  > (Compare #fpi-bridge-aggregate-every-block: "`MAX_BRIDGE_PROOFS = 1`".)

## Prover spec: Fold prover interface (prover/fold/docs/fold-prover-interface.md): §6–§8 trust boundary, failure codes, VK pinning and designated profile

- [ ] #fpi-trust-boundary-ties {§6 Trust boundary}

  > "A wrong bundle cannot prove a false block; at worst the block fails to prove. The bundle supplies witnesses, and the circuit ties them to consensus values: The block circuit computes the parent state root from the supplied paths as a public input, and the fold requires it to equal the root committed in `prev_agg`. The aggregate's entering registry and nullifier roots are tied to the running roots inside the circuit and so, through `prev_agg`, to the chain. The new state root and ring root are the header's claims. The circuit computes them from the parent roots and the block's operations in order, and requires them to match. The bundle does not contain them, and the core does not apply the block natively. These ties must not be removed."

- [ ] #fpi-native-prechecks-release {§6 native pre-checks}

  > "Before proving, the core also runs native checks so that a bad input fails with a reason instead of an error inside the prover: parent state root [...] `SRootMismatch`; registry and nullifier [...] `StaleRegNull`; ring [...] `StateRootUnreachable`; release (`screen::accept_release_stateless`) | release proof, its public inputs, registered parameters, balance, anchor, nullifier | `StateRootUnreachable`; header | proof-of-work, previous block and ring links, `bridgeRoot` | `HeaderCanonUnmet`; block trace [...] `BlockTraceUnsatisfiable`. The release check reads balances, anchors and nullifiers from the bundle. That is safe because the circuit separately ties those values to `prev_agg`."

- [ ] #fpi-failure-code-binding {§6.1 Failure codes, BindingFailed}

  > "14 | `BindingFailed` | the proof's cyclic verifier-data binding failed | stop [...] A decode error must never take a positive code: the node treats any positive code after its own pre-send checks as a consensus fault [...]. A root disagreement must never take a negative code, or the node would retry a real fork forever."

- [ ] #fpi-consumers-pin-fold-vk {§6.2 Consumers of fold proofs must pin the fold VK}

  > "The fold is a cyclic proof: it verifies its previous step against verifier data carried in its own public inputs, which is a witness, not a constant. That is sound because every consumer checks this data natively against the pinned fold VK before trusting the proof (`check_cyclic_proof_verifier_data`, in `specie_verify_aggregate` and in the core). A circuit that verified a fold proof without that native check would accept any cyclic circuit of the same shape. Such a circuit must connect the proof's verifier-data inputs to the fold VK as constants."

- [ ] #fpi-bake-cache-vk-pin {§7 Bake cache}

  > "The prover key (about 40 GB) [...] is loaded from the cache file and carries no digest of its own. Every proof is checked against the verifier data before it leaves the daemon and is verified again by the node, so a corrupt or substituted prover key produces proofs that fail, never a false accept. The verifier key is small. On load its SHA-256 must equal `fold_vk_sha256` in the conformance pin (`conformance/mainnet/fold_vk.json`, checked by `ci/check_vk_fresh.sh`). A hash stored in the cache would only catch corruption, since a malicious cache could ship a matching hash; the conformance pin is maintained separately. On a mismatch the prover refuses to prove. [...] Only production loads are checked against the pin; a development-mode cache has none."

- [ ] #fpi-designated-profile-table {§8 Designated verifier profile}

  > "The baked circuit implements one pinned parameter set (rung 1). Every quantity below is part of the verification key; changing any of them changes the VK and requires a rebake plus a pin update. Base field | KoalaBear, `p = 2,130,706,433`, two-adicity 24; Challenge extension degree (inner and outer) | 8; Commitment/transcript hash | Width-16 Poseidon2, 8 elements; Inner block STARK FRI | Rate 1/16 (log blowup 4), arity 2, 62 queries, 16 grinding bits; Recursion FRI (all wrappers and the aggregate) | Rate 1/16, arity 4, 59 query rounds, 22 grinding bits, cap height 4; Permutation-argument repetitions | 23 base-field pairs; Inner block circuit | 2^18 rows; Block wrapper circuits | at most 2^19 rows (enforced at build); Aggregate fold circuit | 2^17 rows, 587 public inputs; Release batch wrapper | 2^15 rows, 49 statement and 57 wrapper public inputs; Capacity classes (signatures per block) | 128, 256, 512"
  >
  > (Compare #verifier-profile-fri-params / #vp-runtime-fri-mode-and-inner-fri: 57 inner / 54 outer queries.)

- [ ] #fpi-soundness-figures {§8, closing}

  > "The soundness figures that follow from this profile (137.74-bit binding permutation term at the 2^19-row wrapper, 139.65–139.97-bit FRI terms on every layer) are computed by `docs/security/soundness-calc.py` and stated in `docs/papers/specie-soundness-analysis.tex` and `docs/papers/specie-security.tex`."

## Specification companion (docs/spec/SPEC-COMPANION.md) — informative rationale

- [ ] #comp-blake3-in-circuit {§3 Hash roles}

  > "BLAKE3 computes `hashPow` and block identifiers over the serialized header and its Poseidon2 PoW digest (`def:powdigest`, `def:pow`). Proof-of-work grinding stays a standard byte hash, while the block circuit verifies the outer BLAKE3 call in-circuit."

- [ ] #comp-h2-restriction {§3, bare h₂ restriction}

  > "Because `h₂` truncates an invertible 24-lane permutation to twelve lanes, freely chosen inputs admit collisions by choosing distinct omitted output halves and inverting the permutation. The consensus specification therefore restricts every `h₂` call to a domain-tagged preimage, a fixed Merkle depth and position, or a fixed structured preimage."

- [ ] #comp-capacity-classes-fixed-wrapper-vks {§8 Proving capacity classes}

  > "Because the recursive fold verifies fixed block-wrapper verifying keys, blocks cannot take arbitrary trace heights. Consensus defines three discrete capacity classes `SIG_CLASSES = {128, 256, 512}` in signature-equivalent units (`def:capclass`), where one WOTS+ signature occupies the same trace height as `SEG_PER_SIG_EQUIV = 8` state segments. [...] Class selection (`L_cap`): A class-`c` block wrapper admits at most `c` signatures and `8c − 1` real segments (`S_real = S_fee + n_matured`). Using `L_cap = max(N_sig, ⌊S_real / 8⌋ + 1)` ensures that `S_real = 8c` maps above class `c` rather than accepting a block with one segment too many to prove. Automatic matured-coinbase inserts (`n_matured`) are included in `S_real` so every natively accepted block fits its proving class."

- [ ] #comp-agg-lag-no-native-fallback {§9 Aggregate lag}

  > "A block at height `N > 6` cannot activate until the node holds a verified chain aggregate covering height at least `N − 6` on the same branch (`rule:aggproof`). [...] Missing coverage defers activation without marking the block permanently invalid, so transient prover delays do not condemn honest chains; at the same time, there is no native-only fallback, keeping full nodes and proof-trusting clients on the same provable chain. [...] Releases are invalid at heights `h ≤ 6` (`rule:releaseheight`) because coverage begins once `h − AGG_LAG ≥ 1`."

- [ ] #comp-conditional-bridge-bypass {§9 Conditional bridge bypass}

  > "Rather than proving an empty bridge transition on every block, the chain aggregate derives a binary selector `bridge_sel = (bridgeOpDigest ≠ 0¹²)` deterministically in-circuit (`def:chainagg`). When `bridge_sel = 0`, the bridge-block proof is bypassed and registry/nullifier roots pass through unchanged; when `bridge_sel = 1`, the bridge-block proof and any `Π_meta` release proofs must verify. Because the prover cannot choose `bridge_sel`, soundness rests on zero-preimage resistance of the 12-limb (~372-bit) Poseidon2-w24 `bridgeOpDigest` fold."

- [ ] #comp-history-occupancy-from-count {§9 Proof-attested history accumulator}

  > "Each aggregate step appends the verified block identifier to a 24-peak Poseidon2 Merkle Mountain Range [...], supporting heights up to `HIST_MAX_HEIGHT = 2²⁴ − 2` [...]. This lets light clients and external payment systems verify `O(log n)` historical block inclusion receipts (`def:histproof`) against the aggregate tip without downloading the full header chain. Peak occupancy is determined strictly from the bits of the leaf count `n` rather than testing peaks for zero, preventing a zero-valued hash from corrupting carry propagation."

- [ ] #comp-destination-receipt-aggregate {Part II, Claim contents and Destination verification step 1}

  > "A Specie settlement receipt containing: 1. A valid Specie chain-aggregate proof attesting tip height `H` and header identifier `id_latest`. 2. Authenticated ancestry linking the lock's block header at height `lock_height` to the attested tip at `H` (either the contiguous header segment checked via `hashPrevBlock`, or a history inclusion proof against the aggregate's history frontier, `def:histproof`). [...] An off-chain settlement service also fetches the tip header at `H`, checks that its `hashPow` equals `id_latest` [...]. Aggregate cumulative work alone does not authorize a mint."

## Security properties (docs/security/SECURITY-PROPERTIES.md) — informative

- [ ] #secprop-conditional-claims {Preamble}

  > "This document states invariants and security assumptions corresponding to the Specie consensus specification. It is informative and adds no acceptance rule. [...] Claims involving signatures, proofs or hash binding are conditional on the relevant cryptographic assumptions and verifier configuration."

- [ ] #secprop-inv-exactness {INV-EXACTNESS — Exact committed transition}

  > "For a node-validated block, the header's `payloadRoot` commits to the canonical payload items. The proof binds `executionRoot` and the state, ring, registry and nullifier transitions to the header, covering maturation, transactions, releases and ring replacement. Registered anchors remain unchanged. Native validation must check `payloadRoot` against the executed body's payload; the aggregate proof alone does not establish that binding. A proof-trusting client that verifies only the chain aggregate therefore relies on native validators, or its own payload check, to bind `payloadRoot` to the executed body."

- [ ] #secprop-inv-continuity {INV-CONTINUITY — Chain and aggregate continuity}

  > "Each block enters with its parent’s state, ring, registry and nullifier roots. The aggregate threads those roots, header identifiers, heights and cumulative work from the configured genesis values."

- [ ] #secprop-inv-canonicity {INV-CANONICITY — Valid greatest-work selection}

  > "Among eligible connected prefixes, fork choice ranks exact cumulative work $\operatorname{cum\_work}=\sum_{h=1}^{n}\lfloor 2^{256}/(\operatorname{target}_h+1)\rfloor$, where each target is decoded from that header’s `nBits`. Work does not excuse a failed validity rule."

## Security paper (docs/papers/specie-security.tex) — informative

- [ ] #secpaper-adversary {§2.2 Adversary and scope}

  > "The adversary may control arbitrary peer connections, transmit malformed or hostile messages and proofs, submit arbitrary transactions or release batches, register malicious external chains, publish or withhold Bitcoin anchors, choose every private witness cell in proofs it creates, and command any hash-rate fraction below the honest proof-of-work majority. It cannot break the collision or preimage resistance of Poseidon2, SHA-256 or BLAKE3, forge XMSS/WOTS+ signatures without leaf reuse, or forge proofs beyond the system's soundness error."

- [ ] #secpaper-designated-params-prose {§3.2 Recursive proof system and concrete soundness}

  > "The designated verifier profile pins all proof-system parameters (Table~\ref{tab:params}). Each block is proved with a Plonky3 STARK over the degree-8 extension of KoalaBear using FRI at rate $1/16$ (log blowup~4), 62 queries and 16 grinding bits. The recursive Plonky2 aggregate wraps block, class and release proofs at $2^{17}$ rows and 587 public inputs with rate $1/16$, 59 query rounds, 22 grinding bits, cap height~4 and 23 permutation-argument challenge repetitions. The batched release wrapper runs at $2^{15}$ rows with 49 statement public inputs and 57 wrapper public inputs."

- [ ] #secpaper-component-bounds {§3.2 component bullets and Table "Component soundness exponents"}

  > "Commitment and transcript hash. The recursive layers use 8-element width-16 Poseidon2 digests ($247.91$~bits), giving $123.95$~bits of classical collision security and $82.64$~bits quantum (BHT). FRI low-degree tests. Across all four layers (inner block, block wrapper, recursive aggregate and release wrapper), query and folding terms sit between $139.65$ and $139.97$~bits classically [...]. Recursive permutation argument. Copy-constraint challenges are drawn from the 31-bit base field, contributing roughly $m/p$ per repetition (where $m$ is routed wires times trace height). Running 23 independent repetitions lifts this term to $137.74$~bits classically and $68.87$~bits quantum at the $2^{19}$-row block wrapper, the binding layer. [Table:] 8-element commitment hash 123.95 / 82.64; Inner block FRI (arity 2, 62 queries) 139.81 / 69.91; Block wrapper FRI ($2^{19}$, arity 4) 139.65 / 69.83; Aggregate FRI (arity 4, 59 rounds) 139.90 / 69.95; Release wrapper FRI ($2^{15}$, arity 4) 139.97 / 69.98; Permutation argument (23 reps, $2^{19}$ wrapper) 137.74 / 68.87"

- [ ] #secpaper-exact-transition-payloadroot {§4.2 Exact committed transition}

  > "The block circuit welds \fld{executionRoot} and all four state transitions to the header. Because the aggregate proof does not re-hash the raw wire body into \fld{payloadRoot}, validating nodes enforce \fld{payloadRoot} equality natively; light clients that do not fetch bodies do not obtain body-to-execution equality from the aggregate alone."

- [ ] #secpaper-boundary-obligations-3-5 {§6 Verification boundary, obligations 3–5}

  > "Proof-system soundness. That an accepted recursive proof implies a satisfying AIR trace for the committed circuit. Key provenance. That deployed verification keys commit to the exact circuit whose constraints were extracted into Lean (currently established by reproducible build provenance, not a mechanized proof). Acceptance path. That a node accepts a block only when a proof verified over public inputs matching that block's header, body and authenticated parent."

- [ ] #secpaper-open-obligations {§6.2 Open security obligations, items 1, 2, 4}

  > "Composed soundness bound and external review. Complete opening-batching, multi-layer composition and QROM Fiat--Shamir constants, and commission an independent cryptographic review. Proof-to-model link. Discharge or formally bound the standing bundle obligation (`modpremises_supplied_by_production`: soundness, key provenance and acceptance path). [...] Proof-trusting light client. Specify and audit the chain-selection and body-acceptance guarantee for clients that verify aggregates without full re-execution."

- [ ] #secpaper-designated-params-table {Appendix "Designated parameters" (tab:params), proof rows}

  > "Base field | KoalaBear, $p=2{,}130{,}706{,}433$, two-adicity 24; Extension degree (inner and outer) | 8; Proof commitment/transcript hash | Width-16 Poseidon2, 8 elements ($\approx 247.9$~bits); Block STARK FRI | Log blowup 4 (rate $1/16$), 62 queries, 16 grinding bits; Aggregate FRI | Rate bits 4, 59 query rounds, 22 grinding bits, cap height 4; Aggregate circuit | $2^{17}$ rows, 587 public inputs, 23 permutation repetitions; Release batch wrapper | $2^{15}$ rows, 49 statement and 57 wrapper public inputs [...] Bridge per-block limits | $K\le 32$ combined ops, $M_{\mathrm{rel}}\le 4$ release batches, $\mathrm{AGG\_LAG}=6$"

## Block validity paper (docs/papers/specie-block-validity.tex) — informative: soundness theorem, public inputs and native premises

- [ ] #bvp-soundness-theorem-shape {§"From a satisfying trace to a valid block" (sec:sound), l.237}

  > "Write \(C(t,b)\) for the \fld{ComponentProofs} premise, which comprises the modeled block constraints, signature layouts and links to public header data and state roots on trace \(t\). Write \(N(b)\) for the 21 fields of \fld{NativeChecks} (Table~\ref{tab:native}). All remaining hypotheses of the theorem form \(A(t,b)\) [...] \[ \forall t,\quad C(t,b)\land N(b)\land A(t,b) \ \Longrightarrow\ \mathrm{ValidBlock}(b). \] [...] The theorem takes the satisfying trace as a premise. When interpreting an accepted proof, we assume the proof system is sound at the deployed parameters."

- [ ] #bvp-payload-root-from-header {sec:sound, payload root and transaction identification, l.290}

  > "The header identifier commits to the execution digest and to a separate hash of the block contents, the payload root. The composed circuit takes that root from the header. Under the specification, the node parses the body and checks its payload root against the header [...]. Under proof-system soundness, the proof attests to an execution consistent with the public inputs. [...] Identifying a particular body transaction requires matching its index. The proof alone does not establish that the transaction at that index in the committed body carries the trace's signed limits. For the serialized transaction, the block validity theorem uses the node's checks on its signature (\fld{wire_sig}), expiry and combined fees."

- [ ] #bvp-execution-digest-identifies-ops {sec:sound, execution digest, l.264}

  > "A Merkle path authenticates the spent coin's slot against the parent root. The header's \emph{execution digest} hashes the ordered block operations, including their slot numbers. Because the theorem excludes hash collisions between different operation lists, a matching digest identifies the deletions and insertions recorded in the body."

- [ ] #bvp-key-binds-layout-public-inputs {Appendix "Native checks and witness assumptions" (app:witness), item 1, l.1023}

  > "Circuit layout and private values. The class fixes the trace size and the rows for each signature and each step in its hash computations. The key must bind this layout. Public inputs identify the height, signing domain (network and active fork identifiers), state roots and execution digest."

- [ ] #bvp-native-fields-table {app:witness, Table "The 21 fields of NativeChecks", l.996}

  > "\fld{height}, \fld{prev}, \fld{version}, \fld{pow}, \fld{difficulty}, \fld{time} & The child names its parent, advances the height and meets the version, proof-of-work, target and median-time rules. \\ \fld{parses}, \fld{payload}, \fld{size}, \fld{capacity} & The body decodes to the stated fields, matches its commitment and fits the byte and operation limits. \\ \fld{ring_root}, \fld{execution_root} & Updating the maturity ring gives the header's ring root. The digest of the ordered block operations matches the header. [...]"

- [ ] #bvp-nb-requires-release-acceptance {Appendix "The assumptions in the soundness theorem", l.1162}

  > "For example, \fld{NB} requires acceptance of every release, the prescribed bridge transition and agreement with the header's bridge root. The type of \fld{NI} refers to \fld{C.block}, the block constraints for this same trace."

## Soundness analysis paper (docs/papers/specie-soundness-analysis.tex) — informative: §1–§3 aggregate structure and parameter sets

- [ ] #sa-aggregate-recursion-structure {§1 Introduction, aggregate proof structure}

  > "An \emph{aggregate proof} is a recursive proof for the chain from genesis through a given block. The prover initializes the aggregate with the first block. For each subsequent block, the aggregate circuit verifies the preceding aggregate proof and the component proofs for the new block. A client checks the resulting proof with a verification key of fixed size."

- [ ] #sa-parameter-sets-own-vk {§1 Introduction, parameter sets}

  > "We analyze three verifier parameter sets targeting 64, 96 and 128 bits of security in the quantum query model. All three use the same ledger relation, which holds when a sequence of state transitions satisfying the circuit constraints leads from genesis to the claimed state. Each set specifies the commitment digest width, the fields from which the verifier draws its challenges, the number of permutation challenge pairs and the parameters of the low-degree test. Each set requires its own verification key."

- [ ] #sa-ladder-table {Table "Implemented target parameter sets" (tab:ladder)}

  > "Rung 1/2/3; NIST category 1/3/5; Quantum target (bits) 64/96/128; FRI challenge-field degree 8/8/16; Routed wire columns 64/160/160; Permutation challenges 23 base / 44 base / 1 ext ($\mathbb F_{p^{16}}$); Recursive FRI queries 59/102/128; Inner FRI queries 62/112/131; Merkle digest (base-field elements) 8/12/12; Measured wrapper rows $2^{18}$/$2^{18}$/$2^{19}$; Ideal-hash collision (classical) 123.95/185.93/185.93; Ideal-hash collision (quantum) 82.64/123.95/123.95; Permutation (quantum) 80.37/124.67/234.75; Wrapper FRI (quantum) 69.91/103.42/134.13"

- [ ] #sa-max-wrapper-size {§1, FRI ceiling}

  > "We evaluate each rung at its measured block-wrapper row count ($2^{18}$ rows for rungs 1 and 2, and $2^{19}$ rows for rung 3) and verify that permutation bounds clear their thresholds across every observed circuit (up to $2^{19}$ rows) and that FRI clears its threshold up to the maximum wrapper size supported at rate $1/16$, namely $2^{20}$ rows. At code rate $1/16$, each trace column is encoded by evaluating its polynomial at sixteen times as many points as there are rows, so a $2^{20}$-row trace uses the full $2^{24}$-point domain supported by the base field."

- [ ] #sa-soundness-definition {§2 Proof relations and verifier configurations, soundness definition}

  > "For a verification key $v$, let $L_v$ contain the public inputs $x$ for which the encoded relation admits a witness. Soundness is defined relative to $L_v$. Applying it to the ledger's native validity rules requires a separate argument that every statement in $L_v$ satisfies those rules. An adversary $A$ with access to a random oracle $\mathcal H$ outputs a statement $x$ and a proof $\pi$. [...] The adversary's success probability is $\Pr[x\notin L_v \land V^{\mathcal H}(v,x,\pi)=1]$. [...] We say that the verifier meets an $s$-bit quantum query target if every adversary making at most $2^s$ quantum oracle queries has probability less than $1/2$ of producing an accepted proof for a false statement. We use this target to evaluate individual components. Establishing it for the aggregate verifier requires a bound on the full false-acceptance probability."

- [ ] #sa-four-layers-params {§2, Table "FRI parameters for all four proof layers" (tab:params)}

  > "Table~\ref{tab:params} distinguishes four proof layers. The inner proof checks block execution, the block wrapper verifies that proof, the aggregate circuit extends the aggregate proof by one block, and the release wrapper verifies a bridge release proof. [...] Inner block $2^{18}$, arity 2, 62 queries, grind 16, m 48814; Block wrapper $2^{18}$, 4, 59, 22, 48756; Aggregate $2^{17}$, 4, 59, 22, 55360; Release $2^{16}$, 4, 59, 22, 63223. [...] Across the three rungs the recursive FRI calculation uses rate $1/16$, arity four and 22 grinding bits."

- [ ] #sa-cmin-permutation-pairs {§3 The post-quantum security ladder, minimum pairs}

  > "For $C$ independent base-field challenge pairs, $w$ routed wires and $n$ rows, the permutation error bound has exponent $C\log_2(p/(wn))$ (Proposition~1). [...] In the quantum random-oracle comparison an interactive error exponent $b$ contributes a query exponent $b/2$. For a target quantum exponent $\kappa$, the minimum number of pairs for the permutation term in this model is therefore $C_{\min}(w,n,\kappa)= \lceil 2\kappa/\log_2(p/(wn))\rceil$, $wn<p$."

- [ ] #sa-rung1-deployed-claims {§3.1 First rung, criterion and deployed launch key}

  > "A stricter criterion comes from the error bound for extracting a witness from an accepting proof (Section~\ref{sec:history}). We choose parameters for which both the permutation and FRI error exponents exceed 137.32 bits across every layer. With 23 base-field permutation pairs, 59 recursive FRI queries and 62 inner FRI queries, the measured $2^{18}$-row block wrapper gives a permutation error exponent of 160.74 bits (80.37 quantum) and a FRI exponent of 139.82 bits (69.91 quantum); even at $2^{19}$ rows the same parameters give 137.74 and 139.65 bits. [...] For the eight-element digest, generic collision search costs about $2^{123.95}$ classical queries or $2^{82.64}$ quantum queries. The classical exponent falls 4.05 bits short of the 128-bit benchmark. The deployed launch verification key uses 23 permutation pairs, 59 outer queries and 62 inner queries. At the real row counts ($2^{19}$-row block wrapper bounded by the wrapper row-cap, $2^{18}$ inner block, $2^{17}$ aggregate, $2^{15}$ release wrapper) every FRI layer gives $139.65$--$139.97$ bits ($69.83$--$69.98$ quantum) and the binding wrapper permutation term is $137.74$ bits ($68.87$ quantum), reaching the 137.32-bit criterion at every layer."

- [ ] #sa-pow-ring-in-aggregate {§3.4 CPU proving times, closing paragraph}

  > "Maturity-ring and proof-of-work checks run directly inside the aggregate circuit, adding no separate wrapper step."

## Soundness analysis paper (docs/papers/specie-soundness-analysis.tex) — informative: §4–§5 permutation argument, gate combination and transcripts

- [ ] #sa-permutation-proposition {§4 Copy constraints in the recursive verifier, Proposition 1 and its scope}

  > "The verifier absorbs the prover's wire commitment before drawing the pairs $(\beta_i,\gamma_i)$. For the profiles in Table~\ref{tab:ladder}, the recursive verifier uses $F$ for each coordinate. Proposition 1 (product identity). Suppose the position labels are distinct and the wire assignment is fixed and violates a copy constraint. For $C$ independent uniform pairs in $E^2$ [...], the probability that the two permutation products agree for every pair is at most $\min\{1,wn/|E|\}^{C}$. [...] The verifier implements the products through a running product and partial-product columns. Proposition~1 addresses the terminal product identity. Its use in the full verifier also requires binding the wire commitment and enforcing the row identities, their boundary conditions and the claimed polynomial openings."

- [ ] #sa-perm-table {Table "Classical product-identity error exponents" (tab:perm)}

  > "64 wires, 21 base: 146.76 ($2^{18}$), 125.76 ($2^{19}$), 104.76 ($2^{20}$); 64, 23 base: 160.74, 137.74, 114.74; 160, 44 base: 249.34, 205.34, 161.34; 160, 1 ext: 470.50, 469.50, 468.50"

- [ ] #sa-gate-combination-challenge {§4, gate-constraint combination bound}

  > "The other repeated base-field draw combines gate constraints. For fixed constraint evaluations $u_0,\ldots,u_{k-1}$, at least one nonzero, $\sum_{j=0}^{k-1}u_j A^j$ vanishes on at most $k-1$ field elements. For independent draws after the evaluations are fixed, the analogous bound is $((k-1)/p)^C$ when $k-1<p$. Applying this estimate to a key requires its actual combination degree and the order in which the verifier receives commitments and draws challenges, since the coefficients must be fixed before the draw. In the inner block proof the combination challenge instead lies in $K$."

- [ ] #sa-transcript-binding-principle {§5 Transcript and opening claims, opening}

  > "The Fiat--Shamir transformation derives the verifier's challenges by hashing the protocol transcript. For a challenge to test a prover claim, the transcript must bind the prover to that claim before the verifier derives the challenge. The inner verifier checks the claimed trace dimensions and compares the preprocessed commitment with the commitment derived for its fixed selector columns."

- [ ] #sa-inner-transcript-order {Table "Transcript for an inner block proof" (tab:transcript)}

  > "Trace: Absorb the degree, trace and preprocessed commitments, and public inputs. Draw the constraint-combination challenge. Quotient: Absorb the quotient commitment and draw an extension-field point $\zeta$. Openings: Absorb evaluations in round, matrix, point and value order. Draw the opening-batch challenge. FRI folds: At each round absorb the fold commitment and draw its challenge. Absorb the final polynomial. Queries: Check the grinding witness and derive the query indices."

- [ ] #sa-opening-batch-bound {§5, opening discrepancy polynomial}

  > "Consider $k$ polynomials evaluated at a common point $z$, with claimed values $y_j$. Once these claims and the polynomials are fixed, their discrepancies define $D_z(A)=\sum_{j=0}^{k-1} A^j(p_j(z)-y_j)$. One incorrect value makes $D_z$ a nonzero polynomial. The chance that it vanishes at an independent uniform $A\in K$ is at most $(k-1)/|K|$. The opening protocol also combines quotients with distinct denominators $X-\zeta$ and $X-\zeta g$, where $g$ advances one trace row. It tests proximity to a code after the combination. The fixed-point calculation alone does not bound that test."

- [ ] #sa-recursive-transcript-order {§5, recursive verifier transcript}

  > "The recursive verifier has its own transcript. It absorbs the wire commitment before drawing the base-field permutation pairs, the grand-product and partial-product commitment before drawing the gate-combination challenges, and the quotient commitment before drawing $\zeta\in K$. It then absorbs the openings before the FRI challenges. The verifier batches evaluations at $\zeta$ and $\zeta g$ using powers of a single challenge. A concrete proximity bound must accommodate both points, the degree pattern and the list size for the relevant code."

- [ ] #sa-merkle-row-width-binding {§5, Merkle authentication and row width}

  > "Merkle authentication also depends on the interpretation of a leaf. A native verifier receives serialized rows, whereas a recursive circuit fixes its wire dimensions at construction. In the inner verifier, the opening-shape checks constrain the evaluation vector lengths. The commitment verifier compares each opened row length with the matrix width supplied by the polynomial commitment verifier. Matching the width and checking the Merkle path are separate steps in binding a row to its intended matrix."

## Soundness analysis paper (docs/papers/specie-soundness-analysis.tex) — informative: §6–§8 FRI, digest and composition

- [ ] #sa-fri-fold-error-model {§6 Reed--Solomon proximity testing, folding error}

  > "Let $\rho=1/16$, put $s=\sqrt{\rho}$, and choose an integer $m\geq3$. Set $\eta=s/(2m)$, $\theta=1-s-\eta$, and $u=m+1/2$. For a folding domain of length $N_i$, the calculator evaluates $e_i=\frac{M}{|K|}(\frac{(2u^5+3u\theta\rho)N_i}{3\rho^{3/2}}+\frac{u}{\sqrt\rho})$, $M=7$. The parenthesized expression is the linear proximity-gap error factor [proxgap25] used by soundcalc. For an arity-$a$ fold its reference implementation applies a power-batching multiplier $a-1$ at the reduced domain length. The numerical study uses $M=7$ at the pre-fold length, which upper-bounds this arithmetic for $a=2,4$ at the same multiplicity and rate. In particular, seven is not a bound on the number of nearby codewords. [...] Any use of that list estimate in the two-point opening reduction must retain its dependence on $m$."

- [ ] #sa-fri-query-grinding-term {§6, query term and grinding}

  > "Let $q$ be the number of queries, $b$ the grinding difficulty, and $N$ the initial domain length. The calculator uses the query term $e_{\mathrm{query}} =\frac{2^{31-b}}{p}((s+\eta)\,\frac{\lceil p/N\rceil N}{p})^q$. The factor involving $N$ allows for the largest probability of an index obtained from a uniform base-field element. The grinding factor is exact for the recursive verifier's leading-zero test under uniform sampling. The inner challenger tests the low bits of the canonical field representative, giving probability $\lceil p/2^b\rceil/p$. The calculator uses the larger leading-zero factor for both. Grinding occurs after the folding commitments. Its contribution belongs to the query term alone."

- [ ] #sa-fri-layer-exponents-caveat {§6, resulting exponents and caveat}

  > "The resulting error exponents are 139.81 for the inner block, 139.82 for the block wrapper, 139.90 for the aggregate and 139.95 for the release wrapper. [...] Applying these figures to the verifier requires a proximity bound for its opening batches, list bounds at the selected radii, and round-by-round soundness for its folding schedule."

- [ ] #sa-digest-collision-and-oracle-assumption {§7 Classical and quantum query estimates, digest}

  > "At the first rung the Merkle digest contains eight elements of $F$. For an ideal hash with this range, the classical birthday scale is $\tfrac12\log_2(p^8)=123.95$ in log queries. The generic quantum collision algorithm gives the corresponding one-third exponent, $82.64$. Using these numbers for the width-16 Poseidon2 instantiation assumes that its concrete parameters resist structural attacks at the relevant cost. Modelling its transcript sponge as a random oracle is a further assumption."

- [ ] #sa-extraction-threshold {§8 From component estimates to aggregate proofs, leading-term criterion}

  > "For a quantum query budget of $t=2^s$, the leading term is below one half precisely when $-\log_2\kappa > 2s+1+\log_2 320$. This gives thresholds of 137.32, 201.32 and 265.32 bits for the three rungs. We apply this criterion separately to the wrapper's permutation and FRI error exponents. [...] A bound for the full verifier must also account for the round count, the minimum round randomness and the vector-commitment errors. Neither component error bounds the full protocol's round-by-round knowledge error."

- [ ] #sa-recursion-hash-assumption {§8, recursion and in-circuit hash}

  > "Recursion introduces a separate assumption about hashing. The circuit verifying a predecessor evaluates Poseidon2 to recompute its challenges. A security proof that gives the verifier access to an ideal random oracle does not by itself justify evaluating this concrete function inside the next circuit."

- [ ] #sa-full-history-open {§8, closing}

  > "For a full history, the relevant quantity is the probability that the verifier accepts an invalid sequence of transitions. Bounding that probability requires control of extraction error and cost across the successive proofs."

## Soundness analysis paper (docs/papers/specie-soundness-analysis.tex) — informative: Appendix A conditional two-block bound

- [ ] #sa-app-genesis-and-keys {Appendix A "A conditional bound for two blocks", ¶Genesis and verification keys}

  > "The client fixes the identifier and initial state root of $G$ and compares them with the public inputs of the final proof. Each recursive fold constrains both values to equal the predecessor's corresponding public inputs. The base fold uses them as the initial identifier and state root. We require $v$ to fix the component verification keys, including the permitted block-wrapper key for each capacity class and the keys for work, ring and active bridge checks. Selection among classes is constrained by the fold."

- [ ] #sa-app-history-relation {Appendix A, ¶The history relation}

  > "Let a boundary record contain the block identifier, ledger and coinbase-ring roots, cumulative work and height, together with the network, bridge, fee and history data carried by the fold. Define a local step by taking the constraints for one block, its active component circuits and the fold's connections between their public inputs. For each active component proof, require a witness for the relation certified by that proof, expanding nested component proofs in the same way. Retain the checks on the header and the selected block class. [...] The final public inputs agree with the client's claim $x$ under the verifier's comparisons, including the tip header identifier and state root, cumulative work and height. This defines history in terms of the circuit interfaces. A claim about particular serialized block bodies would require the corresponding body bindings."

- [ ] #sa-app-hypotheses-cyclic-vd {Appendix A, ¶Cryptographic hypotheses (3) and cyclic verifier data}

  > "Let $s(Q)$ bound the probability of producing a proof that passes proof verification under $v$, with cyclic verifier data matching the client's key (the verifier data carried forward by each recursive proof) and public height $p-1$. This particular input is outside the fold language: the aggregate circuit constrains its output height to a canonical integer below $2^{24}$. The reduction uses the agreement of the in-circuit predecessor verifier with proof verification under $v$, including its public-input encoding and verifier data. The external verifier checks the cyclic verifier data against $v$. The circuit equates the predecessor's circuit digest and Merkle cap for the constant and permutation columns with those of the current verifier."

- [ ] #sa-app-local-step-obligation {Appendix A, ¶Cryptographic hypotheses (2)}

  > "Let $\ell(Q)$ bound the probability of producing an accepting set of active component proofs for one fold whose public values have no joint local-step witness. This is a one-block obligation. It includes the selected block wrapper and the work, ring and bridge checks called by the key, with their shared public values. It can be discharged by separate component bounds only after accounting for their bindings."

- [ ] #sa-app-prop2-height-branch {Appendix A, Proposition 2 and proof (height/branch selector)}

  > "The probability that the client accepts at height two for a claim $x$ with $\neg\mathcal H_2(G,x)$ is at most $\min\{1,\;3e(Q)+2\ell(Q)+s(Q)\}$. Proof. Extract a witness for the accepted aggregate proof. Its height satisfies $h=1+c h_{\rm prev}$ in $F$, $c\in\{0,1\}$. Here $c=0$ selects genesis and $c=1$ selects the predecessor proof. [...] If this witness selects genesis, the fold starts from the public genesis root and identifier checked by the client. At the next fold the previous state root equals the selected block's input root, the previous identifier equals the parent hash in its header, and the cumulative-work adder starts from the preceding total. The fold makes the corresponding connections for the rest of the boundary record. [...] If the height-one witness instead selects a predecessor, the equation forces its height to be zero. [...] At height zero the genesis branch is impossible, and the recursive branch must supply an accepting predecessor proof at height $p-1$."

- [ ] #sa-app-native-vs-recursive {Appendix A, closing remarks}

  > "The distinction between native and recursive verification matters here. The client has a tip header against which it checks the final identifier. The predecessor is private to the fold. The reduction uses the proof and public inputs recovered from that fold. Only the final proof is submitted to the client verifier. Proposition~2 isolates the hypotheses needed even at depth two. [...] For longer histories the analysis must track extraction cost and error as functions of depth."

## Soundness calculator (docs/security/soundness-calc.py) — informative

- [ ] #calc-purpose {Module docstring, soundness-calc.py l.1}

  > "Component estimates for the Specie soundness study. [...] Reproduces every FRI, permutation, digest-collision and leading-term extraction exponent reported in docs/papers/specie-soundness-analysis.tex for the launch profile and the implemented Cat-1, Cat-3 and Cat-5 target parameter sets, and the deployed verifier profile quoted in docs/papers/specie-security.tex."

- [ ] #calc-fri-model {Definition of the FRI query/fold error model, `folding_and_query`, soundness-calc.py l.18}

  > "Partial FRI model parameterised for any arity and extension degree. Returns (query_term_bits, fold_term_bits), classical. M=7 at the pre-fold domain length upper-bounds soundcalc's (arity - 1) at the reduced length for arities 2 and 4.
  > rho = 2.0 ** -rate_bits; s = sqrt(rho); eta = s / (gap_factor * m); gamma = 1.0 - s - eta; t = m + 0.5 [...] e = M * (((2 * t**5 + 3 * t * gamma * rho) * n) / (3 * rho**1.5) + t / s) / (P**extension_degree) [...] grind = 2.0 ** (31 - pow_bits) / P; bias = ceil(P / N) * N / P; query_err = grind * ((s + eta) * bias) ** num_queries"

- [ ] #calc-permutation-term {Definition of PLONK permutation soundness term, `permutation_term`, soundness-calc.py l.66}

  > "PLONK grand-product soundness, CLASSICAL bits. Base-field reps use extension_degree=1; Cat-5 Design-A uses extension_degree=16 with reps=1.
  > L = routed_wires * (2 ** log_rows); per_rep = extension_degree * log2(P) - log2(L); return reps * per_rep"

- [ ] #calc-hash-collision-and-leading-term {`hash_collision`, `leading_term`, soundness-calc.py l.78}

  > "Ideal-hash collision exponents: classical n/2, quantum BHT n/3. n = digest_elems * log2(P) [...] 320 * t^2 * kappa from Chiesa et al. (Theorems 6.10 and 11.3). return 320.0 * (2.0 ** (2 * target_q_bits - exp_bits))"

- [ ] #calc-cat1-layers {CAT1_LAYERS parameter table, soundness-calc.py l.88}

  > "Cat-1 target (D=8, 64rw, 23 reps, 62 inner / 59 outer queries): \"Inner block (2^18, arity 2)\" num_queries=62, pow_bits=16, arity_bits=1, final_poly_bits=4; \"Block wrapper (2^18, arity 4)\", \"Aggregate fold (2^17, arity 4)\", \"Release wrapper (2^16, arity 4)\": num_queries=59, pow_bits=22, arity_bits=2, final_poly_bits=5; all rate_bits=4, extension_degree=8."

- [ ] #calc-deployed-layers {DEPLOYED_LAYERS parameter table, soundness-calc.py l.104}

  > "\"Inner block (2^18, arity 2)\": rate_bits=4, num_queries=62, pow_bits=16, log_domain=18 + 4, arity_bits=1, final_poly_bits=4, M=7, extension_degree=8; \"Block wrapper (2^19, arity 4)\": rate_bits=4, num_queries=59, pow_bits=22, log_domain=19 + 4, arity_bits=2, final_poly_bits=5; \"Aggregate fold (2^17, arity 4)\": rate_bits=4, num_queries=59, pow_bits=22, log_domain=17 + 4, arity_bits=2, final_poly_bits=5; \"Release wrapper (2^15, arity 4)\": rate_bits=4, num_queries=59, pow_bits=22, log_domain=15 + 4, arity_bits=2, final_poly_bits=5"
  >
  > Main prints "Deployed verifier profile (D=8, 64rw, 23 base pairs, 62 inner / 59 outer queries)" and evaluates `permutation_term(lr, 23, 64)` for lr in (15, 17, 18, 19).

## Whitepaper (docs/whitepaper/specie-whitepaper.tex) — informative

- [ ] #wp-aggregate-attests-work {§"Succinct Recursive Validity and Bitcoin Anchoring"}

  > "Block proofs fold sequentially into a single recursive aggregate proof trailing the chain tip by a 6-block lag so proving runs asynchronously without stalling block production. Unlike proof-of-stake succinct chains such as Mina, Specie binds recursive proofs directly into a fair-launched proof-of-work consensus: the aggregate attests both rule validity and cumulative work, so an attacker cannot manufacture cheap valid-looking headers without performing real proof of work."

## Design trade-offs and reject-reason channels (docs/design-tradeoffs.md, docs/reject-reasons.md, docs/security/REJECT-REASON-CHANNELS.md) — informative

- [ ] #dt13-agg-lag-continuous-coverage {design-tradeoffs §13 Deferred aggregate proving}

  > "Trade-off: Enforcing nodes refuse to connect height $h$ until the recursive aggregate proof through $h - 6$ is available. If all provers halt or fail to publish proofs, tip advancement pauses. Why: Requiring continuous aggregate coverage guarantees that light clients and bridge consumers always have a succinct, unbroken validity proof from genesis rather than falling back to unproved history."

- [ ] #dt14-quantum-soundness-reexecution {design-tradeoffs §14 Hash-only PQ proof soundness}

  > "Fiat–Shamir FRI arguments lose half their soundness bits in the quantum random-oracle model, placing the launch proof profile at ~63 quantum bits (NIST Category 1). [...] Full-node native re-execution provides defense in depth so the proof system is a succinctness accelerator rather than a single point of failure. Because full nodes never trust a proof over native re-execution, a proof forgery cannot steal native coins on full nodes; it only degrades instant proof-trusting light clients back to waiting for finalized re-execution. Moving the proof system to NIST Category 3 or 5 is a rule-preserving verification-key roll that leaves addresses and custody untouched."

- [ ] #rr-light-client-enforcement {reject-reasons.md, intro}

  > "This table lists every reject reason in the implementation and where the rule behind it is enforced. A light client that relies on the validity proof gets every rule enforced in the proof; a rule enforced only by the node is checked by full nodes alone."

- [ ] #rrc-channel-not-soundness {REJECT-REASON-CHANNELS.md, preamble and channel definitions}

  > "A channel label identifies an enforcement point; it does not establish the soundness of the complete proof verifier. [...] The channel check checks that every variant is named here; it does not check the accuracy of the channel or explanation. Channels: `AIR` means a constraint in a proved component; `fold` means a constraint in the composed block proof; `proof verification` means checking a proof against its verifier key; `VK shape` means the audited operation shape committed by the verifier key; `native` means a node check."

- [ ] #rrc-aggregate-relevant-rows {REJECT-REASON-CHANNELS.md, rows binding carried state}

  > "`BaseFeeWrong` | AIR and fold | The AIR derives the next base fee from the parent values, which the fold binds to carried state. `MaturedCountMismatch` | AIR and fold | Matured inserts correspond to the coinbase entries popped from the ring; the body parser checks their count. `ExecRootMismatch` | AIR and fold | The operation digest uses the recorded slots, binds them to Merkle paths, and equals the header root. [...] `BadProofOrVk`, `BadProof` | Proof verification and native | The supplied proof and verifier key must verify under the registered profile. `PiUnbound`, `CoinMismatch`, `StaleAnchor` | Fold and native | The verified statement binds the release amount, destination, nullifier, chain, anchor, and contract to the effect and registered parameters. `WeakConfig`, `UnknownVk`, register `EnvelopeViolation` | Native | The verifier profile and registration envelope must be supported."

## Formal docs (formal/docs/modpremises.md) — informative; describes the production verify path

- [ ] #modp-new-aggregate-for-ancestor {§"From a verified aggregate to the bundle", opening}

  > "The implication starts when the production verifier accepts a **new aggregate for an indexed ancestor**. Native block acceptance can precede aggregate coverage for that block. Four steps connect a successful verification to the Lean theorem."

- [ ] #modp-s1-derive-verify-inputs {§S1 "Which chain statement did the node verify?", input derivation}

  > "In the node, `DeriveAggVerifyInputs` reads the ancestor's serialized header, rules version and height from the block index. It derives cumulative mined work by subtracting genesis work, reads the genesis ID from that chain and supplies the protocol genesis state root."

- [ ] #modp-s1-key-selection {§S1, key selection for verify-only and proving nodes}

  > "A verify-only node calls `FoldVerifier::Verify`, which selects the embedded key by the ancestor's rules version and the node's ring depth. A proving node uses `ProverClient::Verify`. In production FRI mode the client checks the daemon key against the node's pin for its configured rules version and ring depth. The daemon uses its initialized key for each request. The request's rules-version field does not select another key. Both paths call the same Rust aggregate verifier."

- [ ] #modp-s1-genesis-table-no-mainnet {§S1, startup checks and genesis table}

  > "When verifying or proving, startup checks the embedded key digests. The verifier profile identifies the two key files and the reference verifier. The depth-seven key lives under `conformance/mainnet`. The current baked genesis table binds testnet and regtest and has no mainnet genesis entry."

- [ ] #modp-s1-verify-aggregate-checks {§S1, `specie_verify_aggregate` checks}

  > "The Rust entry point `specie_verify_aggregate` checks the cyclic verifier data and verifies the proof under the selected key. It compares the authenticated public inputs with the expected genesis and tip state roots, genesis and tip header IDs, cumulative work, height and network. With the history feature it also checks the genesis history anchor. The acceptance vectors exercise the reference binary at both ring depths."

- [ ] #modp-s1-body-binding-open {§S1, body and parent binding}

  > "The aggregate call receives the header and chain context. The body and immediate parent state enter the argument elsewhere. On the parent-known path, `SubmitBlock` derives the execution and ring commitments from the body. The recursive step connects the prior state and block ID and binds the verified block's execution digest to the header. A formal correspondence still has to show that the native inputs, circuit commitments and Lean block denote the same transition."

- [ ] #modp-s2-soundness-external {§S2 "What follows from successful verification?"}

  > "Inferring a satisfying witness requires cryptographic soundness of the outer recursive proof and the inner STARK, including its polynomial commitments and FRI checks, at the deployed parameters. It also requires the running verifier to implement the circuit and verification algorithms under analysis. The profile pins the build inputs, parameters and reference binary. Replaying a finite set of vectors tests that binary on those inputs. These assumptions remain external to the Lean theorems."

- [ ] #modp-s3-class-selection-binding {§S3 item 1, class selection in the recursive circuit}

  > "`FoldCore::new` obtains wrapper verifier data and the preprocessed-column commitment for each signature class (128, 256 and 512). In `build_cyclic_ivc_canonicity_classed` the selectors must choose exactly one class. The circuit selects its constants cap and circuit digest, verifies the block wrapper proof, and connects its eight public commitment elements to the selected class's commitment. This binds the fixed column values as well as the wrapper key."

- [ ] #modp-s3-wrapper-nested-verifier {§S3 item 2, wrapper constraint translation}

  > "The wrapper builder `real_wots24_ai_ntx` gets ordered symbolic constraints for the depth-30 `BlockWotsAir`. Its evaluator emits the wide `BlockAir` equations first, then the signature equations. In `verify_membership_block_proof_with_pi` the wrapper translates the expressions into circuit operations, folds their values with the challenge and constrains the result against the opened quotient. The outer key authenticates this nested verifier circuit."

- [ ] #modp-s3-remaining-step {§S3, closing}

  > "The `fold_vk_pin` tests rebuild verifier data at the two ring depths and compare it with the pins. Neither a key digest nor the block-expression fingerprint proves that every accepted nested proof supplies the Lean trace. The remaining step is a checked argument for the wrapper's translation and the interpretation of its public inputs, fixed columns and witness rows as the trace on which Lean evaluates these gates."

## Formal docs (formal/docs/validblock-field-map.md, nativechecks-inventory.md, reject-coverage.md) — informative; native premises and reject-rule coverage

- [ ] #vbfm-native-parent-height-basefee-suppliers {validblock-field-map.md, Block fields table and base_fee note}

  > "`height` | `N.height` [...] `prev` | `N.prev` [...] `pow` | `N.pow` [...] `difficulty` | `N.difficulty` [...] `time` | `N.time` [...] `base_fee` | `V.base_fee` [...] `payload` | `N.payload` [...] `execution_root` | `N.execution_root` [...] `base_fee` comes from `V.base_fee`. The extracted AIR also contains the base-fee rule, but the scaffold does not use it for this field."

- [ ] #vbfm-no-theorem-relates-native {validblock-field-map.md, §Inputs of the concrete endpoint, closing}

  > "`Mat` is `MaturedMaterialized`, `HC` is the canonical historical-coin invariant, and the collision exclusions are scoped hypotheses. The model parameters `Q`, `H`, `BV` and `base`, and the inputs `ctx`, `st`, `hdr` and `body`, stand for the production objects; no theorem here relates `NativeChecks` or `ValidParent` to the node's code."

- [ ] #vbfm-foreign-proof-input {validblock-field-map.md, NativeBridge paragraph}

  > "For K=32, `BatchBridge.nativeBridge_of_wire_run` supplies all three fields of `NB` from a successful run on the placed release tail, the matching parent and body, and equality of the resulting bridge root with the header. Each batch is checked against the registry after the transactions execute, so a registration and lock can fund a withdrawal in the same block. Verification of the foreign proof remains an input."

- [ ] #nci-scope-not-proved {nativechecks-inventory.md, preamble}

  > "`NativeChecks` collects the 21 fields assumed natively by the Lean block composition (`validBlock_scaffold`) rather than derived from the proof trace. Every field is a consensus premise supplied from outside the Lean model [...] This document does not claim that the C++ node is proved by Lean. The Lean theorem is conditional on `NativeChecks` (alongside `ValidParent`, `ComponentProofs`, `CryptoAssumptions`, and `BridgeEvidence`)."

- [ ] #nci-height-structural {nativechecks-inventory.md §1 `height`}

  > "Lean premise: `hdr.height = ctx.parent.height + 1`. Production enforcement: Structural by construction. Wire headers carry no height field; `BlockManager::AddToBlockIndex` assigns `pindex->nHeight = pprev->nHeight + 1` (and `0` at genesis) when indexing a header against its parent. Evidence and limits: Every connect, relay, and aggregate-verification path derives height from the indexed `CBlockIndex` rather than untrusted header bytes. Because `Header.height` is model-only, no wire-format check exists; correspondence rests on index-height propagation across node consumers."

- [ ] #nci-version-format-min-native {nativechecks-inventory.md §3 `version`}

  > "Production enforcement: `CheckBlockHeaderFields` enforces exact equality `header.rulesVersion == consensus::RULES_VERSION` (rejecting `\"bad-rulesversion\"` before PoW on every header path), and enforces a lower bound `header.nVersion >= MIN_BLOCK_VERSION` (rejecting `\"bad-version\"`). Evidence and limits: The `rulesVersion` conjunct is natively enforced at least as tightly as Lean assumes. The `formatVersion` conjunct is natively a minimum check rather than exact equality; exact format-version equality relies on the proof's header-limb binding."
  >
  > (Compare #header-fields-and-versions: "formatVersion MUST equal $\specFormatVersion$".)

- [ ] #nci-pow-and-difficulty {nativechecks-inventory.md §4 `pow` and §5 `difficulty`}

  > "`CheckBlockHeader` and `ChainstateManager::AcceptBlockHeader` call `specie::consensus::CheckProofOfWork`, which checks compact-target validity (`nBits`), canonical field-prime limb bounds on header roots, and `hash <= target`. [...] Lean premise: `hdr.nBits = H.asertNbits a.nTime ctx.parent.nTime ctx.parent.height` for `hdr.height >= 2` (anchored at height `1`), and `hdr.nBits = Q.MAX_TARGET_NBITS` for `hdr.height < 2`. Production enforcement: `ContextualCheckBlockHeader` compares `header.nBits` against `GetNextWorkRequired` / `RequiredBitsForHeader` [...] `Prim.asertNbits` remains an abstract parameter in the generic scaffold until wired to `AsertSpec`."

- [ ] #nci-payload-and-execution-root {nativechecks-inventory.md §8 `payload` and §15 `execution_root`}

  > "`specie::ledger::ComputePayloadRoot` recomputes the RFC-6962 SHA-256 Merkle root over coinbase, transaction, matured-slot, and release leaves. `NodeContext::SubmitBlock`, `NodeContext::DeriveCheckedEffects`, and `NodeContext::VerifyBlockRootsForAdmission` verify equality against `header.payloadRoot`. [...] `NodeContext::DeriveV9Transition` builds the canonical operation list and MD-fold via `BuildBlockOps`, and `NodeContext::DeriveCheckedEffects` and `NodeContext::VerifyBlockRootsForAdmission` verify equality against `header.executionRoot`. Supplies the wire-to-trace execution link (`Specie.Protocol.ExecLink.exec_link_of_native`)."

- [ ] #nci-ring-root-wire-binding {nativechecks-inventory.md §11 `ring_root`}

  > "`NodeContext::DeriveV9Transition` / `ComputeRingTransition` pushes the wire coinbase commitments into the maturity ring and compares the resulting root against `header.ringRoot` in `NodeContext::DeriveCheckedEffects` and `NodeContext::VerifyBlockRootsForAdmission`. Evidence and limits: This check supplies the wire-to-proof binding for coinbase outputs (`RingWelds` connects `header.ringRoot` to the trace coinbase)."

- [ ] #nci-release-height-dual {nativechecks-inventory.md §12 `release_height`}

  > "Lean premise: `body.releases ≠ [] → Q.AGG_LAG < hdr.height`. Production enforcement: Enforced natively at `NodeContext::SubmitBlock`, `BlockCommit::Connect`, and `node/consensus/ledger.hpp` (`AGG_LAG = 6`), rejecting any block carrying op-4 releases at `height <= AGG_LAG`. Also enforced in-circuit by the release-height constraint."

- [ ] #nci-wire-sig-head-rules {nativechecks-inventory.md §17 `wire_sig` and §18 `head_rules`}

  > "In the composed block theorem, `SigVerify` remains an abstract parameter rather than a proved equivalence to the C++ XMSS verifier. [...] Wire-head bounds are checked natively because the execution operation table does not carry `fee_max` or `expiry`; the proof separately checks the trace head (`v1_head_attested`)."

- [ ] #nci-summary-categories {nativechecks-inventory.md, Summary across all 21 fields}

  > "Structural by construction | `height`, `prev` | Index-assigned height and parent-hash lookup; no separate wire height field [...] Decoder-refinement or abstract-predicate premise | `parses`, `pow`, `wire_sig`, `lock_chain` | Wire-parser equivalence and abstract `SigVerify` / `PoWValid` [...] Natively weaker than Lean premise | `version` | `rulesVersion` is exact natively; `formatVersion` is a minimum natively and exact in-circuit"

- [ ] #rcov-soundness-definition {reject-coverage.md, opening}

  > "Soundness of the block proof means: if a proof verifies, the block is valid by the node's rules. Equivalently, a block the node rejects has no accepted proof. (Completeness is the other direction: every valid block can be proved.) This page describes how each reject rule is tracked toward soundness. It locates where each rule is enforced and what evidence supports that; it does not by itself prove the implication."

- [ ] #rcov-loci-and-check-constraints {reject-coverage.md, §The registry}

  > "`InCircuit` | enforced by an AIR or fold constraint; `OpSequenceVk` | enforced by the operation shape the verifier key commits to; `Poseidon2` | follows from the stated hash property; `Obligation` | a check the consumer must run, because the proof does not provide it; `Gap` | neither proof enforcement nor an obligation assigned [...] `UNPROVABLE_BY_CONSTRUCTION` | the argument relies on how the witness is built; reported separately. Some negative tests run `check_constraints` rather than a full FRI proof."

- [ ] #rcov-summary-partial {reject-coverage.md, §Current summary and §Beyond this page}

  > "There are no `Gap` or `Obligation` rows. Seven in-circuit rows are `PARTIAL`. [...] `COVERED` is a result about named extracted gates and a seam, not a proof that the deployed verifier accepts only valid blocks. [...] Native checks, canonical decoding, field-to-integer ranges and fold bindings are documented with those."

## Fold weld bindings, Verus models and bridge gate outcomes (formal/docs/bridge-fold-bindings.md, formal/verus/*/README.md, prover/docs/gate-outcomes.md) — informative

- [ ] #ffb-connect-not-extracted {Preamble}

  > "The Lean extractor reads the constraints in component `eval` functions, but not the fold's `connect` and `split_le` calls. The bridge conditions those calls enforce are listed here, each with the production check and the test that covers it. `ci/check_fold_weld_faithfulness.sh` fails if one of the test markers is missing from `prover/fold/specie-fold/tests`."

- [ ] #ffb-release-vk-bound {Release table, `vk_bound` and `chain_bound` rows}

  > "`vk_bound` | witnessed verifier commitment = registered commitment | `release_vk_binding`; `chain_bound`, `chain_selfcert` | burn, debit and registered parameters share one derived `chain_id` | `release_bridged_effect_binding`; `rogue_translator_cross_chain_release.rs`; `ExtractedChainIdFoldProof`"

- [ ] #verus-fold-abi-envelope-precedence {formal/verus/fold_abi/README.md, Assurance tier and Proved properties}

  > "Tier: Verified model (NOT byte-exact bound). Production code uses `plonky2::ProofWithPublicInputs`, `std::panic::catch_unwind`, `KoalaBear`, and raw FFI pointers (`*const u8`). [...] `verify_aggregate_impl` in `abi.rs` checks both `vk.common.num_public_inputs` (which `vk.verify()` binds to `proof.public_inputs.len()`) and `pis.len()` before indexing `pis`. `verify_history_receipt_against_pis` in `abi.rs` rejects a `hist_off` whose `checked_add` overflows, and a `pis` shorter than the history block. [...] 1. `SAGG` envelope precedence: `TooLarge (> 524_288)` -> `BadMagic` -> `BadVersion (!= 1)` -> body decode. [...] 3. Disjoint 8-field aggregate PI layout & history-receipt bounds: no overlapping PI windows, `HIST_OFF_CLASSED + 12 + 12 * 24 = 451`."

- [ ] #verus-fold-screen-fail-closed {formal/verus/fold_screen/README.md, scope and Proved properties}

  > "Verified model (batch gate control flow): `accept_batch_release_{inner, self_cert, stateless}` abstract over `CommonCircuitData`, `KoalaBear`, `chain_id_12`, proof deserialization, and `verify_batch_burn_wrap` as explicit inputs [...] Cryptographic soundness of `chain_id_12` and `verify_batch_burn_wrap` is out of Verus scope (assumed as modeled oracle inputs). [...] Verdict bijection (`code` <-> `from_code`, byte-exact): exact bijection between the 10 variants and `0u8..=9u8`, rejecting `>= 10`, with `code == 0 <==> Foldable`. [...] Batch accept gate (verified model): fail-closed `Foldable` iff theorem, DoS-bound pre-crypto rejection [...] and non-emission of reserved verdicts (`Unregistered`, `StateRejected`)."

- [ ] #verus-history-mmr-no-carry {formal/verus/history_mmr/README.md, Proved properties}

  > "Exhaustive `2^24`-state `debug_assert!(!carry)` discharge: for every `count <= HIST_MAX_HEIGHT = 2^24 - 2`, `append` terminates with `carry == false`. Occupancy invariant: slot `i` is `ZERO12` whenever bit `i` of `count` is `0`. [...] `history_w24.rs` is the normative Rust MMR reference cross-checked against the fold's in-circuit history gadget and KATs."

- [ ] #verus-header-pow-nbits {formal/verus/header_pow/README.md, scope and Proved properties}

  > "`prover/validity/src/header.rs` is the Rust reference implementation used by the prover/fold and conformance KATs; consensus PoW verification also runs in the C++ node and work/canonicity circuits. Noted static boundary: `nbits_from_target` produces `exp = 33` when `target[0] >= 0x80` (above any network's `MAX_TARGET`), which `target_from_nbits` rejects as `None`. [...] `target_from_nbits` (byte-exact): panic-free for all `u32`, rejects sign-bit (`0x0080_0000`) and `exp > 32`, exact big-endian byte placement."

- [ ] #gate-outcomes-wrap-release-errors {prover/docs/gate-outcomes.md, §`vk::verify_and_apply_wrap_release`}

  > "The verifier commitment, contract and anchor come from the chain's registration record. `WrapReleaseError::BadProofOrVk` | the attacker's own verifier key, or a bad proof, against the registered commitment | reserve and nullifiers unchanged [...] `WrapReleaseError::PiUnbound` | verified proof fields differ from the release effect | unchanged"

## Plonky3 fork divergence records (prover/validity/vendor/PATCHES.md, PLONKY3-MODIFICATIONS.md) — informative

- [ ] #p3-baseline {PATCHES.md §Baseline}

  > "Upstream: Telos Plonky3 @ `cf7bd91` (itself a fork of Polygon Zero's Plonky3 adding KoalaBear and NEON; that fork's own divergence from Polygon is not documented here). Every `p3-*` dependency in the validity prover, the fold workspace, the vendored plonky2 workspace and `cuda-dft` is a `path` dependency on this directory, so the whole prover builds against this one copy. Both production provers use `prover/validity/vendor/p3-uni-stark`. The examples in the Plonky3 workspace use its upstream `uni-stark/` member and its distinct proof encoding."

- [ ] #p3-patch-fri-verifier-shape {PATCHES.md inventory row `fri/src/verifier.rs`}

  > "check query and commit-opening counts before pairing with `zip_eq`. Check descending reduced-opening order, single-height reduced openings (`reduced_openings.len() == 1 && reduced_openings[0].0 == log_max_height`, GHSA-f69f-5fx9-w9r9, PLONKY3-MODIFICATIONS.md #11), consumption of all reduced openings, and the final query index in release builds | malformed or multi-height shapes return `InvalidProofShape`"

- [ ] #p3-patch-two-adic-pcs-shape {PATCHES.md inventory row `fri/src/two_adic_pcs.rs` (shape)}

  > "derive the fold count from the largest committed domain, check the input batch and matrix counts and every claimed point width against the opened row before reduction, and propagate `verifier::verify` errors with `?` instead of panicking | binds the whole opening to the expected PCS shape and returns typed `FriError`"

- [ ] #p3-patch-test-forge {PATCHES.md inventory rows `fri/Cargo.toml`, `fri/src/prover.rs`}

  > "`fri/Cargo.toml` | `[features] test-forge = []` (PLONKY3-MODIFICATIONS.md #5) and the `rand` test features for `thread_rng` | test-only. `fri/src/prover.rs` | the `test-forge` final-polynomial seam: a thread-local delta added before `observe_ext_element` (PLONKY3-MODIFICATIONS.md #5) | soundness-neutral in production: compiled only under `test-forge`; a test forgery seam, not a change to FRI proving"

- [ ] #p3-advisory-m23j {PATCHES.md Advisory dispositions, GHSA-m23j-cj9m-ppg9}

  > "Patched in the native FRI verifier | Every query supplies one opening per commitment. Verification also requires the reduced openings to be ordered and exhausted and the terminal index to be inside the blowup domain."

- [ ] #p3-advisory-3g92 {PATCHES.md Advisory dispositions, GHSA-3g92-f9ch-qjcm (sponge input length)}

  > "Variable-length sponge input is not reachable through production STARK row verification | The production uni-STARK verifier checks trace, preprocessed and quotient widths against AIR parameters. The two-adic PCS checks every opening against those widths. The Merkle MMCS checks batch size and row widths before hashing. The padding-free sponge itself still requires fixed input length."

- [ ] #p3-advisory-hj49-lookup {PATCHES.md Advisory dispositions, GHSA-hj49-h7fq-px5h (plonky2 lookup)}

  > "Not reachable in Specie's baked circuits | The fold circuit builders do not register Plonky2 lookup tables. The gate serializer recognizes `LookupTableGate` for decoding. The vendored lookup-table implementation still uses zero padding."

- [ ] #p3-advisory-vrmm {PATCHES.md Advisory dispositions, GHSA-vrmm-4mm5-38vm (claimed evaluations before alpha)}

  > "Patched | Modification 7 in `fri/src/two_adic_pcs.rs` absorbs claimed evaluations before sampling the batching challenge on both sides. The recursive verifier replays this order in `specie-fold/src/wrap.rs`."

- [ ] #p3-advisory-f69f {PATCHES.md Advisory dispositions, GHSA-f69f-5fx9-w9r9 (mixed-height roll-in)}

  > "Patched in native FRI and fold verifiers | Production uni-STARK commits the main and preprocessed matrices on the trace domain and splits the quotient into trace-height chunks, and encodes the final polynomial as one field element (degree 0). Modification #11 additionally enforces single-height reduced openings in `fri/src/verifier.rs` (`verify_query` returns `InvalidProofShape`) and `specie-fold/src/native.rs` (`native_fri_query`)."

- [ ] #p3-advisory-vj64 {PATCHES.md Advisory dispositions, GHSA-vj64-rjf3-w3v7}

  > "Not applicable | The validity and fold STARK configurations use `DuplexChallenger` over the base field. They do not instantiate the affected `MultiField32Challenger`."

- [ ] #p3-mod1-preprocessed-pin {PLONKY3-MODIFICATIONS.md #1 "Pin the preprocessed commitment (native verify)"}

  > "automatic preprocessing dropped the preprocessed-VK commitment, so a rogue prover could ship an arbitrary preprocessed table (the op-structure selectors: sc0/sc1, SCB coinbase, SREL bridge-release, STX2/slock/sreg, the coinbase-salt column, expiry-lane selectors) with a matching commitment and openings, and this verifier, which checked only the width, would accept it (e.g. mark an ordinary output `SREL=1`, minting coins). The fix re-derives the canonical preprocessed commitment from the AIR and requires the proof's to equal it, else `VerificationError::PreprocessedMismatch`. VK impact: none (native verify only). In-circuit, the recursion pins the preprocessed commitment separately."

- [ ] #p3-mod3-degree-bits-bound {PLONKY3-MODIFICATIONS.md #3 "Bound the untrusted degree_bits"}

  > "`degree_bits` is untrusted (it comes straight from the proof) and drives `1 << degree_bits` allocations [...] `degree_bits` is bounded to a plausibility ceiling (28), far above any real consensus trace (2^15..2^20), before the first shift. Reachability: conformance tooling and native verifier tests use this implementation. The node uses the fold verifier for release acceptance."

- [ ] #p3-mod4-height1-trace {PLONKY3-MODIFICATIONS.md #4 "Refuse a height-1 trace"}

  > "a height-1 trace collapses FRI to zero commit phases, so its low-degree test is vacuous and the proof carries far less than its claimed soundness, silently in release builds. Proving such a trace is refused at the single point every STARK proof passes through. Both production callers use this guard. VK impact: none (a prover-side refusal; honest traces have at least two rows)."

- [ ] #p3-mod5-test-forge-gating {PLONKY3-MODIFICATIONS.md #5 gating}

  > "Gating: `test-forge` is enabled only by `specie-fold`'s `test-seams` feature, which only its self dev-dependency turns on, so only `cargo test` builds the seam; without it `commit_phase` is the upstream code. The validity prover workspace never enables it. `prover/fold/specie-fold/tests/wrap_r8_binding_gate.rs::the_final_polynomial_forge_seams_are_feature_gated` checks that the gate lines stay in place (it fails when one is removed)."

- [ ] #p3-shared-proof-format {PLONKY3-MODIFICATIONS.md "Shared production proof format"}

  > "Both production provers use this crate. The fold reads the commitments, opened values, opening proof and degree through public fields to build its recursive verifier. Both entry points use the same proof encoding, preprocessing check and transcript order. The fold supplies its challenger to `prove_with_challenger` and `verify_for_fold` and propagates panics from its own prover pipeline."

- [ ] #p3-mod7-bind-opened-values {PLONKY3-MODIFICATIONS.md #7 "Bind the opened values and validate opening widths"}

  > "In `fri/src/two_adic_pcs.rs`, the prover and verifier absorb every claimed evaluation before sampling alpha, in round, matrix, point and column order. This changes the FRI transcript. The verifier derives each matrix width from its claimed evaluations. In `merkle-tree/src/mmcs.rs`, the MMCS checks that the authenticated row has that width and returns `WrongWidth` on a mismatch."

- [ ] #p3-mod8-ext-degree-8 {PLONKY3-MODIFICATIONS.md #8 "Degree-eight KoalaBear extension"}

  > "`koala-bear/src/koala_bear.rs` implements `BinomialExtensionData<8>` for the production fold challenge field. It supplies the constants for the binomial x^8 - 3 and the extension's two-adic generators."

- [ ] #p3-mod10-preprocessed-columns {PLONKY3-MODIFICATIONS.md #10 "Preprocessed columns in the univariate STARK"}

  > "The shared prover commits the AIR's preprocessing, opens it at the local and next points, and includes the commitment and both openings in the serialized proof. Constraint folders expose both rows through `PairBuilder`. The verifier checks the designated commitment as described in #1. The fold reads public proof fields and supplies its challenger."

- [ ] #p3-mod11-single-height {PLONKY3-MODIFICATIONS.md #11 "Enforce single-height reduced openings"}

  > "`verify_query` now requires `reduced_openings.len() == 1 && reduced_openings[0].0 == log_max_height` and returns `FriError::InvalidProofShape` otherwise; `native_fri_query` asserts the same invariant. Because every Specie STARK proof is a single-AIR proof whose preprocessed, main trace and quotient-chunk matrices all share `1 << (degree_bits + log_blowup)` rows, `folded_eval += ro` only initializes the fold at the top layer (from zero) and can never roll lower-degree polynomials in without fresh randomness."

## plonky2 GoldiBear fork divergence records (prover/fold/vendor/PATCHES.md, PLONKY2-MODIFICATIONS.md, VENDOR-README.md) — informative

- [ ] #p2-soundness-critical-stack {PATCHES.md, Purpose}

  > "`prover/fold/vendor/plonky2_goldibear` is a vendored, committed copy of Telos Network's GoldiBear fork of Polygon Zero's plonky2, the recursion/IVC substrate the fold builds against [...]. This is the soundness-critical stack: `FoldProver`, `prove_step` and the wrap verifier (`verify_membership_block_proof_with_pi`) all run on it."

- [ ] #p2-baseline-koalabear-in-import {PATCHES.md §Baseline}

  > "Upstream: Telos `plonky2_goldibear`, a fork of `0xPolygonZero/plonky2` that adds Goldilocks and BabyBear field support (\"GoldiBear\"). It does not natively support KoalaBear. The upstream base commit is recorded in `prover/fold/vendor/FORK_COMMIT` (`3244adf73897aad38a038531fe2d00168ded50d8`). The tree was imported with the KoalaBear patches (category A below) already applied, so they cannot be separated from the import by version history; they are characterized structurally here instead."

- [ ] #p2-recursion-core-claim {PATCHES.md §A "Soundness note"}

  > "The generic recursion core (the `cyclic_recursion`/`dummy_circuit` algorithm) is upstream Telos; the import's edits there are KoalaBear type instances, not logic changes. One post-import change is a logic change in a gadget the wrap verifier depends on: the canonical-bit check in `gadgets/range_check.rs` (category B, `PLONKY2-MODIFICATIONS.md` #7). The new soundness-relevant code is the three KoalaBear Poseidon2 files (the in-circuit hash the recursion uses over KoalaBear), which are the highest-value review target. They are pinned by known-answer tests: the KoalaBear Poseidon2 permutation is validated bit-for-bit against `prover/validity/vendor/koalabear_poseidon2_v3_truth.json` (the C++, native Rust and in-circuit implementations must all reproduce it) [...]"

- [ ] #p2-vendor-readme-provenance {VENDOR-README.md, Provenance}

  > "`telosnetwork/plonky2_goldibear` at the commit recorded in `prover/fold/vendor/FORK_COMMIT`, with the KoalaBear port already applied: `RichField` for KoalaBear, `Poseidon2KoalaBearHash` and its gates, `standard_recursion_config_kb` (its current parameters are the `SPECIE_*` profile constants in `plonky2/src/plonk/circuit_data.rs`), the NHO=8 cyclic-recursion fixes in `recursion/`, and the gate serializer. The tree was also imported with an injected consensus-gate test suite (the generic in-circuit uni-stark verifier with forged-proof negatives, the cyclic canonicity folds, the in-step header-PoW gadgets and the 1000-tx production lanes). [...] The sources are committed in-tree because the aggregate proof is a consensus artifact; this tree is the single source of truth for the plonky2 fork."

- [ ] #p2-caveat-diff-upstream {PATCHES.md §Caveats}

  > "Because the KoalaBear patches were already applied in the imported tree, a byte-precise line diff against upstream cannot be obtained from this repository alone. An auditor should fetch pristine `telosnetwork/plonky2_goldibear` at the base commit in `prover/fold/vendor/FORK_COMMIT` and `diff -r` it against `prover/fold/vendor/plonky2_goldibear`; the divergence should be exactly the KoalaBear additions above plus the category-A0 and category-B changes. The Goldilocks/BabyBear recursion paths are unmodified upstream logic; only the KoalaBear path is ours."

- [ ] #p2-vk-rebake-rule {PLONKY2-MODIFICATIONS.md, preamble rule}

  > "Before landing a plonky2 change, confirm it is VK-neutral, unless a VK change is intended and the consumers' pinned verification keys (the conformance fold-VK pins and the node's baked VK) are re-pinned in lockstep. Prover-only changes (retry counts, timing, logging) do not alter the circuit, the proof or verification, and are VK-neutral."

- [ ] #p2-mod1-perm-retries {PLONKY2-MODIFICATIONS.md #1 "Raise MAX_PERM_ARG_RETRIES 3 → 10"}

  > "The constant only bounds how many times the prover re-randomizes a wire (`F::rand()`) to dodge a PLONK permutation-argument division by zero before giving up. It does not touch the circuit, the produced proof or verification. [...] VK byte-identity: regenerating the full production fold VK (`SPECIE_FOLD_PROD=1 gen_fold_vk --full`, classes [128,256,512,1024], FRI 2^2/108q/pow16, ring_depth 7) with the change gave a `fold_vk_sha256` identical to the pinned one"

- [ ] #p2-mod6-pi-weld-check {PLONKY2-MODIFICATIONS.md #6 "Read-only builder inspection for the generic public-input weld check"}

  > "expose, read-only, the registered public-input targets and the recorded copy constraints. The fold's compositions (`finish_composition` in `prover/fold/specie-fold/src/testkit.rs`) use them to assert that every public input of every verified component is welded (a copy constraint outside the verifier gadget's own span), exposed (registered as a public input) or explicitly waived. This is the structural fix for the class of defect where a component's selector public input is welded to nothing."

- [ ] #p2-mod7-canonical-bits {PLONKY2-MODIFICATIONS.md #7 "assert_canonical_bits" (soundness)}

  > "With `ORDER = 2^EXP0 - 2^EXP1 + 1`, a decomposition is non-canonical iff all `EXP0-EXP1` high bits are set and the low `EXP1` bits are not all zero. The check makes `hi_bits_sum - (EXP0-EXP1)` zero exactly in that case. The fork as vendored added the term (`hi_bits_sum + 7` for KoalaBear), which is never zero for a popcount in `[0, 7]`, so the assertion was vacuous and the alias `x + ORDER` was accepted for every alias-band `x`. Where it is live: the wrap verifier's two `low_bits(.., false, KoalaBear::EXP0)` calls in `prover/fold/specie-fold/src/wrap.rs`: the grinding sample and every FRI query index. A non-canonical decomposition there would let a prover present low bits other than the challenge's. VK impact: changes the wrap circuit, and so the fold VK. Every pinned fold VK was baked with the corrected check."

- [ ] #p2-mod10-subext-soundness-surface {PLONKY2-MODIFICATIONS.md #10 "Subextension arithmetic"}

  > "This is valid because `beta^(D/DS)` is a root of `X^DS - W` whenever `DS` divides `D` and the two degrees share `W`, both true for KoalaBear at 4 and 8 (`W = 3`). `DS | D` is a const assertion in `SubextAlgebra`, referenced from every constructor, rather than a stated precondition. VK impact: moves the fold VK. [...] `specie-fold` ships its own `SpecieGateSerializer` with the two gates appended; existing tags are unchanged. Soundness surface: a gate whose `eval_unfiltered` and `eval_unfiltered_circuit` disagree compiles, proves and verifies. `test_eval_fns` on both gates is what establishes their agreement"

- [ ] #p2-mod11-recursion-profile {PLONKY2-MODIFICATIONS.md #11 "KoalaBear recursion profile"}

  > "`plonk/circuit_data.rs` defines the production wire, challenge and FRI parameters. The test `specie_profile_pin::profile_differs_from_reference_in_exactly_four_fri_fields` compares the two configurations, and `shipped_profile_values_are_pinned` checks the production values."

## Change process and contribution rules (AGENTS.md, CONTRIBUTING.md, docs/changes.md, ci/README.md) — target documentation, informative

- [ ] #agents-circuit-change-moves-vks {§Files you must not edit by hand}

  > "**Circuit changes** move the verifier keys and the reference verifier profile; follow [formal/docs/circuit-change-runbook.md](formal/docs/circuit-change-runbook.md). [...] The consensus rules are defined by the consensus specification. When code and specification disagree, raise it; do not silently change either."

- [ ] #agents-pinned-hashes-rule {AGENTS.md §Files you must not edit by hand, "Pinned hashes" and "Generated files"}

  > "Generated files: a file whose header says `GENERATED by <generator>` is rewritten by that generator. Change the generator, rerun it, and commit both. `bash ci/check_generators_runnable.sh` fails if a committed output is stale. Pinned hashes: some checks pin a hash of a source file (for example `ci/check_refchain_export_fresh.sh` and `docs/spec/spec-artifacts.json`). When the pinned file changes, re-export the artifact it guards, or, if the change cannot affect that artifact, update the pin and say why in the commit message."

- [ ] #contributing-consensus-change-consistency {CONTRIBUTING.md §Consensus changes}

  > "A change to what makes a block or transaction valid has to stay consistent across several places, and CI checks most of them: the consensus specification, checked by `ci/spec_lint.sh`; the conformance vectors in conformance/, regenerated with `gen_conformance`; the C++ node and the Rust prover, which must agree on every vector; the Lean model in formal/, where the change touches a modelled rule. Changes to the proof circuits also change the verifier keys and the reference verifier profile; see formal/docs/circuit-change-runbook.md."

- [ ] #changes-circuit-change-rotates-keys {docs/changes.md, §`ci/change.sh` and §`ci/circuit.sh`}

  > "`ci/change.sh` refuses changes to `prover/fold` outside its tests. Whether an AIR edit in `prover/validity` changes a circuit is the author's call; if it does, use `ci/circuit.sh`. If `spec_lint` says the acceptance source differs from the pinned tree, prover source in the published verifier snapshot changed: run `bash ci/circuit.sh finish` to re-export it. [...] A circuit change rotates the fold keys, so it needs a production bake of both networks. Several circuit changes can share one bake."

- [ ] #changes-prelaunch-vk-fresh {docs/changes.md, §`ci/prelaunch.sh`}

  > "Runs `ci/check_vk_fresh.sh`, `ci/formal_audit.sh` and `ci/release.sh` once, at the release commit. These do not belong in an ordinary or circuit change."

- [ ] #ci-public-workflow-scope {ci/README.md, preamble}

  > "The public GitHub-hosted workflow (`.github/workflows/public-checks.yml`) runs workflow linting (`actionlint`), C/C++ formatting (`ci/check_format.sh`), and source, provenance and specification checks. Anything that compiles Rust runs separately, outside the public workflow: the node build with `check-fast` (the node links the fold verifier), prover tests, sanitizers, fuzzing, extended functional tests and the formal audit."
  >
  > (Table row: "Extended node | `RUSTUP_TOOLCHAIN=nightly SPECIE_EXTENDED=1 NODE_CTEST_TIER=full bash ci/node-gate.sh` (includes the block-composition mutation check) and `bash ci/lockorder.sh`")

- [ ] #ci-fold-sample-cache-keying {ci/README.md, sample cache paragraph}

  > "In test builds, `SPECIE_FOLD_SAMPLE_CACHE=1` with `SPECIE_FOLD_CACHE_DIR` set reuses circuit samples between runs. Each sample is keyed by a digest of the compiled source, dependencies, compiler and build settings, and is verified before use. Production builds do not include the sample cache."

## Release record, security scope, provenance and toolchain pin (RELEASING.md, SECURITY.md, provenance/PROVENANCE.md, rust-toolchain.toml) — target documentation, informative

- [ ] #releasing-source-binding-release-trees {RELEASING.md §What the release record contains, Source binding and Verifier keys}

  > "Source binding: the full commit SHA (`source.head`), branch, `git describe`, and `release_trees_hash`, a SHA-256 digest over the committed git object IDs of `RELEASE_TREES` (`CMakeLists.txt`, `ci`, `cmake`, `conformance`, `node`, `provenance`, `prover`, `wallet` — defined in `ci/release_scope.py`). Verifier keys and build configuration: `fold_vk_sha256` and `bytes_match_digest` for both `conformance/mainnet/fold_vk.{json,bin}` and `conformance/regtest/fold_vk.{json,bin}`, `rustc` version, `export_version` and `spec_version`, FRI parameters, spend classes, and fold crate default features."

- [ ] #releasing-verdict-complete {RELEASING.md §What the release record contains, verdict; §Required lanes vs. optional evidence}

  > "The overall `verdict` is `COMPLETE` only when every required lane and mutation matrix passes at the release commit, both fold VK binaries match their pinned digests, and validated node evidence is attached. Any skipped or failed required item yields `INCOMPLETE`. [...] Optional attachments (`formal_audit` and `verus`) are recorded with `\"required\": false` and default to `NOT_RUN` when omitted. Attaching them never changes a release's `COMPLETE` / `INCOMPLETE` verdict"

- [ ] #security-md-scope-proof-system {SECURITY.md §Scope}

  > "Reports are especially welcome for: consensus rules: anything that lets an invalid block or transaction be accepted, a valid one be rejected, or two nodes disagree; the proof system: anything that lets a proof verify for an invalid state, or breaks the soundness assumptions in the soundness analysis; [...] the bridge: anything that lets value be minted or released without a matching lock; remote denial of service against the node."

- [ ] #prov-consensus-artifact-pins-limits {provenance/PROVENANCE.md §Maintained forks and consensus source, closing}

  > "Current consensus artifacts are checked by: `ci/vendor_integrity.sh`: the consensus headers listed in `ci/consensus_pin_surface.txt`, conformance files, both networks' fold keys and aggregate fixtures against `ci/vendor_pin.manifest`. `ci/surface_closure.sh`: every vendored Bitcoin Core file has a provenance row, and every provenance row names an existing file. These checks detect changed or missing local bytes. They do not establish agreement with an external upstream revision or regenerate a circuit."

- [ ] #rust-toolchain-pin {rust-toolchain.toml, header comment}

  > "The Rust compiler for every Cargo workspace in this repository. The prover needs nightly for one unstable feature (`specialization`, in prover/fold/vendor/plonky2_goldibear); the date is pinned so every build uses the same compiler. The reference verifier in docs/spec/verifier-profile.json was built with this toolchain. [toolchain] channel = \"nightly-2026-10-08\""
