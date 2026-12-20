# Spec Statements

## Wallet spec (docs/spec/specie-wallet-spec.tex) — Abstract and Preliminaries

- [ ] #ws-abstract-one-leaf-one-message {Normative overview, Abstract}

  > "A Specie address is the root of an XMSS Merkle tree over $2^{H}$ one-time WOTS+ leaves ($H = \valXMSSHEIGHT$). Each spend consumes one leaf, allowing an address to authorize up to $\valXMSSCAPACITYNUM$ spends while no leaf key ever signs more than one distinct message. [...] Wallet conventions are not consensus rules, but conforming wallets restoring the same seed MUST reproduce identical keys, addresses and spendable sets."

- [ ] #ws-scope-bridge-replay-reemission {Normative rule, §Scope and conformance}

  > "Ordinary spends (\texttt{txVersion}~$= 1$) are mandatory for all conforming wallets. Bridge locks (\texttt{txVersion}~$= 2$) are an optional capability: a wallet MAY omit new bridge-lock construction, but any wallet that constructs version-2 locks MUST satisfy \S\ref{sec:bridgenonce} and \S\ref{sec:bridgelock}, and any wallet supporting vault recovery MUST support version-2 \texttt{replay\_blob} re-emission (\S\ref{sec:binding}) so that restoring a seed with an unconfirmed lock never strands or double-signs it."

- [ ] #ws-recovery-boundary {Explanatory/normative passage, §Scope "Recovery boundary"}

  > "Specie outputs publish their opening $(\mathit{amount}, \mathit{owner}, \mathit{salt})$ on-chain. A BIP39 mnemonic paired with a complete historical owner index therefore recovers all spendable and immature coins. The seed does not recover per-device signing history---specifically, which one-time leaves have signed unconfirmed, orphaned or expired transactions. That history is maintained in the binding map (\S\ref{sec:binding}) and replicated in the encrypted vault (\S\ref{sec:vault}); recovery safety is governed by Wallet Rule~\ref{wr:restore}."

- [ ] #ws-notation-policy-params {Definition of policy parameters D and W, §Notation table}

  > "$D$ & Wallet confirmation-depth policy parameter (recommended default $6$) \\ $W$ & Vault staleness-window policy parameter (reference value $2016$ blocks)" ; "$\ell$ & Zero-based one-time leaf index within an XMSS tree, $\ell \in [0, 2^{H})$"

- [ ] #ws-def-fieldser {Definition fieldser — field ingestion and serialization}

  > "For a $4k$-byte string $b$ with $1 \le k \le 12$, $\fld(b) = \bigl[\operatorname{LE32}(b[4i:4i+4]) \bmod p\bigr]_{i=0}^{k-1} \mathbin\Vert 0^{12-k}$, where $\operatorname{LE32}$ reads an unsigned little-endian $32$-bit integer. $\ser(w)$ writes the $12$ limbs of a canonical Word $w$ (every limb $< p$) as $48$ little-endian bytes, satisfying $\fld(\ser(w)) = w$. For $k < 12$, $\fld$ is ingest-only and does not round-trip through $\ser$."

## Wallet spec — Domain separation

- [ ] #ws-domain-tags-table {Definition of seven wallet domain tags, §Domain separation}

  > "Wallet key and auxiliary derivations use seven frozen domain tags, disjoint from every consensus tag: DOM_DRV = 0x53445256 "SDRV" Master seed to address seed; DOM_WSK = 0x57534b30 "WSK0" Address seed to WOTS+ secret seed; DOM_WKP = 0x574b5030 "WKP0" Address seed to tree randomizer; DOM_SALT = 0x57534c30 "WSL0" Legacy single-salt primitive; DOM_BNCE = 0x424e4345 "BNCE" Deterministic bridge-lock nonce; DOM_RSALT = 0x52534c30 "RSL0" Deterministic per-output salt; DOM_VLT = 0x564c5430 "VLT0" Vault encryption key"

- [ ] #ws-domain-tag-usage-rule {Normative rule, §Domain separation}

  > "Each tag is a canonical field element $< p$ placed in limb~$0$ of $\dw(t)$ and hashed as a field element; the ASCII string is a mnemonic only. A wallet MUST use these exact numeric values. Tag words are paired only with $\mathit{base} = \fld(\mathit{address\_seed})$ or, for $\mathrm{DOM\_VLT}$, with $\fld(\mathit{bip39}[32{:}64])$. A wallet MUST NOT define any derivation $\htwo(\mathit{master}, \dw(t))$ for any $t$."

## Wallet spec — BIP39 seed to address seed

- [ ] #ws-kdf-chapter-byte-exact {Normative rule, Chapter Key, salt and nonce derivation intro}

  > "Key material descends deterministically from a $64$-byte BIP39 seed (PBKDF2 over mnemonic and optional passphrase per BIP39). Conforming wallets MUST reproduce all derivations in this chapter byte for byte."

- [ ] #ws-def-addrseed {Definition addrseed — hierarchical address seed}

  > "Given the $64$-byte BIP39 seed $\mathit{bip39}$ and path $(\mathit{account}, \mathit{change}, \mathit{index})$, $\mathit{master} = \htwo\bigl(\fld(\mathit{bip39}[0{:}32]),\ \fld(\mathit{bip39}[32{:}64])\bigr)$, $\mathit{address\_seed} = \htwo\bigl(\mathit{master},\ [\mathrm{DOM\_DRV},\ \mathit{account},\ \mathit{change},\ \mathit{index},\ 0^8]\bigr)$."

- [ ] #ws-path-axis-domains {Normative rule — path axis ranges, §BIP39 seed to address seed}

  > "Axis / Valid range / Meaning: $\mathit{account}$ $[0, p)$ Independent sub-wallet; $\mathit{change}$ $\{0, 1\}$ $0$: external/receive; $1$: internal/change; $\mathit{index}$ $[0, p)$ Address index within the branch. A wallet MUST reject $\mathit{account} \ge p$, $\mathit{index} \ge p$ or $\mathit{change} \notin \{0,1\}$ rather than reduce modulo $p$. The two $32$-byte seed halves enter via $\fld$ ($k = 8$); this reduction modulo $p$ discards approximately $1$ bit per $32$-bit limb ($\approx 16$ of $512$ bits) while yielding a $372$-bit canonical Word $\mathit{master}$."

- [ ] #ws-signing-coordinate {Explanatory/normative passage, §BIP39 seed to address seed}

  > "Each address index selects a distinct XMSS tree of $2^{H}$ leaves ($H = \valXMSSHEIGHT$). The signing leaf $\ell \in [0, 2^{H})$ is selected at signing time under the allocation rule for its band (Wallet Rule~\ref{wr:cursor}). A full signing coordinate is $(\mathit{account}, \mathit{change}, \mathit{index}, \ell)$."

## Wallet spec — Address seed to key material

- [ ] #ws-def-keyexpand {Definition keyexpand — per-address key expansion}

  > "Let $\mathit{address\_seed}$ be serialized as $48$ canonical little-endian bytes and $\mathit{base} = \fld(\mathit{address\_seed})$. The address's WOTS+ secret seed and $4$-limb tree randomizer are $\mathit{sk\_seed} = \htwo\bigl(\mathit{base},\ \dw(\mathrm{DOM\_WSK})\bigr)$, $\mathit{kp\_tree} = \htwo\bigl(\mathit{base},\ \dw(\mathrm{DOM\_WKP})\bigr)[0{:}4]$. For each leaf $\ell \in [0, 2^{H})$, consensus (\cons, Def.\ \emph{Owner keys}) derives the $5$-limb per-leaf public randomizer and $133$ WOTS+ chain secrets as $\mathit{kp\_seed}(\ell) = \htwo\bigl([\mathit{kp\_tree}, 0^8],\ [\ell, 0^{11}]\bigr)[0{:}5]$, $\mathit{sk}_\ell[i] = \htwo\bigl(\mathit{sk\_seed},\ [\ell, i, 0^{10}]\bigr),\quad 0 \le i < 133$."

- [ ] #ws-secrets-encrypted-at-rest {Normative rule, §Address seed to key material}

  > "The $48$-byte $\mathit{address\_seed}$, $\mathit{master}$ and $\mathit{bip39}$ are spend-key secrets. A wallet MUST store them encrypted at rest, hold them in locked memory while active, and MUST NOT display, log or transmit them in cleartext."

## Wallet spec — Output salts

- [ ] #ws-salt-reproducible-until-confirm {Normative rule, §Output salts}

  > "A coin commitment binds $(\mathit{amount}, \mathit{owner}, \mathit{salt})$ (\cons, Def.\ \emph{Commitment}). Salts are public on-chain once confirmed. Until confirmation, every output's owner and salt MUST remain reproducible so the wallet can re-emit the identical $\dig(tx)$ after an orphan (Wallet Rule~\ref{wr:bind}). The mandatory \texttt{replay\_blob} (\S\ref{sec:binding}) satisfies this requirement for any salt choice."

- [ ] #ws-def-rsalt {Definition rsalt — deterministic output salt (RECOMMENDED)}

  > "For a transaction whose first input is authorized by $\mathit{address\_seed}_0$ at leaf $\ell_0$, the deterministic salt for output index $j$ ($0 \le j < n_{\mathrm{out}} \le \valMAXOUTPUTS$, including the floating last output) is $\mathit{recipient\_salt}[j] = \htwo\bigl(\htwo(\fld(\mathit{address\_seed}_0),\ \dw(\mathrm{DOM\_RSALT})),\ [j, \ell_0, 0^{10}]\bigr)$."

- [ ] #ws-rsalt-absolute-index {Normative rule, §Output salts}

  > "A wallet SHOULD derive all output salts by Def.~\ref{def:rsalt} so salts remain reproducible under a seed-only restore. When using Def.~\ref{def:rsalt}, the wallet MUST use the output's absolute wire index $j$, not a recipient-only ordinal."

- [ ] #ws-no-legacy-change-salt {Normative rule with rationale, §Output salts}

  > "A wallet MUST NOT derive change salts from the change address's own seed using the legacy primitive $\mathit{output\_salt} = \htwo\bigl(\htwo(\fld(\mathit{address\_seed}),\ \dw(\mathrm{DOM\_SALT})),\ [\ell_0, 0^{11}]\bigr)$, because distinct transactions whose first inputs are fresh addresses ($\ell_0 = 0$) sharing one change address would produce identical salts and, for equal change amounts, duplicate coin commitments. Consensus permits equal commitments at distinct state-tree slots [...] so duplicate commitments do not forfeit funds; however, a wallet MUST NOT knowingly construct two outputs with identical commitment $C$."

## Wallet spec — Bridge-lock nonce

- [ ] #ws-def-bnce {Definition bnce — deterministic bridge-lock nonce (MANDATORY)}

  > "For a version-2 bridge lock whose first input is authorized by $\mathit{address\_seed}_0$ at leaf $\ell_0$, $\mathit{nonce\_word} = \htwo\bigl(\htwo(\fld(\mathit{address\_seed}_0),\ \dw(\mathrm{DOM\_BNCE})),\ [\ell_0, 0^{11}]\bigr)$."

- [ ] #ws-bnce-mandatory-uniqueness {Normative rule with rationale, §Bridge-lock nonce}

  > "A wallet constructing a version-2 lock MUST derive $\mathit{nonce\_word}$ by Def.~\ref{def:bnce} and MUST NOT use random selection or omit $\ell_0$. Because each leaf $\ell_0$ is consumed at most once (Wallet Rule~\ref{wr:cursor}), Def.~\ref{def:bnce} guarantees per-lock uniqueness and full recoverability from the seed plus on-chain input history without circular dependence on $\dig(tx)$ or $\mathit{mint\_commitment}$."

## Wallet spec — Conformance vectors and address encoding

- [ ] #ws-kat-must-reproduce {Normative rule, §Pinned companion vectors}

  > "A conforming wallet MUST reproduce every field in Table~\ref{tab:kat}, together with the full signature vector, \texttt{replay\_blob\_hex}, \texttt{replay\_blob\_bridge\_lock\_hex} and recovery-scan vectors in \path{wallet_kats.json}. In Table~\ref{tab:kat}, \texttt{recipient\_salt} and \texttt{recipient\_salt\_1} correspond to $j = 0$ and $j = 1$ in Def.~\ref{def:rsalt}."

- [ ] #ws-address-decoder-validation {Normative rule, Chapter Address encoding "Decoder validation"}

  > "An address decoder MUST verify the \texttt{bech32m} checksum and MUST reject an address if any of the following fails: HRP match. The decoded HRP equals the active network's HRP. Exact length. The data part contains exactly $77$ five-bit groups, converting to exactly $48$ bytes. Zero padding. All trailing padding bits in the final $5$-bit group are zero (BIP173/350). Canonical limbs. Interpreted as $12$ little-endian \texttt{u32} limbs, every limb is strictly less than $p$. A decoder MUST NOT reduce non-canonical limbs modulo $p$."

## Wallet spec — Stateful signer interface

- [ ] #ws-signer-stateful-only {Normative rule, §Stateful signer interface}

  > "Wallets MUST sign spends through the stateful XMSS signer interface (\texttt{specie\_signer} C ABI, header \path{specie_wallet.h}) rather than selecting arbitrary leaf indices directly. The signer maintains each address's leaf cursor inside an opaque handle and exposes no ``sign at arbitrary leaf $\ell$'' operation."

- [ ] #ws-signer-abi-contract-table {Definition of signer C ABI contracts, §Stateful signer interface}

  > "specie_xmss_keygen(seed, out_root, out_handle): Builds the $2^{H}$-leaf XMSS tree from the $48$-byte address_seed; writes the $48$-byte owner root and returns an opaque handle. specie_xmss_sign(handle, msg, out_sig, *len): Signs the $48$-byte digest(tx) using the current leaf, advances the cursor, and writes the $7192$-byte wire signature. Fails if the tree is exhausted. specie_xmss_cursor(handle): Returns the next unused leaf index (negative on error). specie_xmss_skip_to(handle, leaf): Advances the cursor forward to $\ell$ without signing; rejects $\ell$ at or below the cursor or $\ge 2^{H}$. specie_xmss_root(handle, out_root): Writes the $48$-byte owner root. specie_xmss_state_save(handle, out, *len): Serializes handle state (including secret seed and cursor) for encrypted durable storage. specie_xmss_state_load(state, len, out_handle): Restores a handle strictly; rejects any malformed encoding or height $\neq H$. specie_xmss_free(handle): Zeroizes and releases a handle. specie_xmss_sig_bytes(), _height(): Returns $7192$ and $16$; callers MUST query these rather than hardcode buffer sizes."

- [ ] #ws-signer-state-sensitivity {Normative rule, §Stateful signer interface}

  > "The $48$-byte $\mathit{address\_seed}$, expanded WOTS+ keys, and any state serialized by \texttt{specie\_xmss\_state\_save} are spend-key material of equal sensitivity; a wallet MUST protect all three at rest and in memory and MUST NOT log or export them."

- [ ] #ws-sig-sign-stateless-forbidden {Normative rule, §Stateful signer "Generic library entry points"}

  > "\texttt{specie\_sig\_sign(seed, msg, out\_sig, *len)}: stateless test entry point fixed to leaf~$0$. A wallet MUST NOT call \texttt{specie\_sig\_sign} to authorize any spend; all spends MUST go through the stateful handle interface."

- [ ] #ws-sig-verify-parity {Definition of stateless verify/keygen/derive entry points, §"Generic library entry points"}

  > "\texttt{specie\_sig\_verify(owner, msg, sig, sig\_len)}: verifies a $7192$-byte XMSS signature with exact consensus accept/reject parity (\cons, Def.\ \emph{Owner keys}). \texttt{specie\_sig\_keygen(seed, out\_owner)}: derives the $48$-byte $\mathit{owner}$ root for address generation and recovery scans. \texttt{specie\_derive\_seed(bip39, account, change, index, out\_seed)}: computes Def.~\ref{def:addrseed}."

- [ ] #ws-watch-only-no-xpub {Normative rule, §Stateful signer "Watch-only wallets"}

  > "Because $\mathit{owner}$ descends from secret seed material through $\htwo$, Specie has no public extended-key (\texttt{xpub}) derivation. A watch-only wallet MUST be provisioned out of band with the explicit list of receive and change owners derived by the signing wallet and updated whenever new addresses are allocated. Until it receives newly allocated change owners, a watch-only wallet cannot verify that change outputs return to the signing wallet."

## Wallet spec — The signer binding map

- [ ] #ws-def-bindingmap {Definition bindingmap — binding map}

  > "Within an account, a \emph{signing path} is $(\mathit{change}, \mathit{index}, \ell)$. The \emph{binding map} is a write-once set of immutable records $(\mathit{path}, \dig, \mathit{replay\_blob})$ containing at most one record per signing path."

- [ ] #ws-binding-not-ledger {Normative rule, §Signer binding map}

  > "The binding map records the signer's reservations. In the disaster band an authenticated per-address bitmap additionally excludes observed leaves without a local binding (Rule~\ref{wr:cursor}). The binding map records only what the signer produced, not broadcast or confirmation status; implementations MUST NOT treat it as a transaction ledger."

- [ ] #ws-next-leaf-selection {Normative rule, §Binding map "Next-leaf selection"}

  > "For ordinary and end-of-life signing within a device's active leaf range $[\mathit{lo}, \mathit{hi})$ (\S\ref{sec:vault}), the next leaf for a new binding is $\ell_{\mathrm{next}} = \max\Bigl\{\ \text{handle cursor},\ 1 + \max(\text{leaves bound in }[\mathit{lo}, \mathit{hi})),\ \mathit{lo},\ \text{anti-rollback floor}\ \Bigr\}$, taking the maximum of an empty set as $-1$. The result MUST satisfy $\ell_{\mathrm{next}} < \mathit{hi}$ and MUST NOT be reduced to resolve a disagreement."

- [ ] #ws-anti-rollback-floor {Normative rule, §Binding map "Next-leaf selection"}

  > "The \emph{anti-rollback floor} includes the device-local high-water cursor for the address and one plus the highest signing leaf observed in a confirmed spend from this address within the device's assigned ranges (zero if none). A peer's spend outside those ranges MUST NOT raise the device's floor. A spend from the address with an unavailable or invalid leaf index MUST block new bindings for that address until the scan can establish its floor. The wallet MUST persist observed floors and applied restore fences in the authenticated high-water record. A disconnect MUST NOT lower a recorded floor. The wallet MUST also raise the high-water cursor before releasing a new signature."

- [ ] #ws-handle-cursor-reconcile {Normative rule, §Binding map "Next-leaf selection"}

  > "For these bands, reconciliation with the handle cursor obeys two rules for a new binding: If $\ell_{\mathrm{next}}$ is ahead of the handle cursor, the signer MUST advance the handle via \texttt{specie\_xmss\_skip\_to} to $\ell_{\mathrm{next}}$ before signing. If a requested binding targets a leaf behind the handle cursor, the signer MUST refuse (fail closed) and MUST NOT rewind the handle or fabricate a binding. Regenerating an already-bound historical leaf (\texttt{resign}) creates no binding and moves no cursor."

- [ ] #ws-binding-operation {Normative rule, §Binding map "Binding operation"}

  > "On every signing request, the signer MUST enforce unconditionally: 1. Unbound path. Persist $(\mathit{path}, \dig, \mathit{replay\_blob})$ atomically across an \texttt{fsync}-class durability barrier before emitting $\sigma$, then emit $\sigma$. 2. Bound path, identical $\dig$. Regenerate and emit the byte-identical $\sigma$ (deterministic XMSS signing). No vault freshness check applies (\S\ref{sec:vault}). 3. Bound path, different $\dig$. Refuse with no override."

- [ ] #ws-bindings-retained-sigs-not-stored {Normative rule, §Binding map "Binding operation"}

  > "Bindings are write-once and MUST be retained in the vault (\S\ref{sec:vault}); a hot signer MAY prune local copies of bindings buried beyond any practical reorg horizon. Signatures $\sigma$ MUST NOT be written to durable storage; they are regenerated on demand from the seed and bound $\dig$."

- [ ] #ws-def-replayblob {Definition replayblob — replay blob encoding}

  > "Every binding carries a \texttt{replay\_blob} containing all fields needed to reconstruct the signed transaction wire from on-chain input openings. For \texttt{ver}~$= 1$ (ordinary spend), the little-endian byte layout is \texttt{u8 ver}{=}1 \Vert \texttt{u32 }network_id \Vert \texttt{u32 }fork_id \Vert \texttt{u64 }fee_max \Vert \texttt{u64 } expiry_height \Vert \texttt{u8 } n_in \Vert n_in \times C_in (48) \Vert \texttt{u8 } n_out \Vert (owner (48) \Vert salt (48) \Vert [\texttt{u64 }amount if not last])^{n_out}. For \texttt{ver}~$= 2$ (bridge-lock re-emission), the lock opening chain_id (48) \Vert \texttt{u64 } a_lock \Vert \texttt{u32 }mint_selector \Vert dest (48) \Vert nonce (48) is inserted immediately between expiry_height and n_in, with the remainder unchanged. Words use $\ser(\cdot)$. The floating last output carries no stored amount."

  - [ ] #ws-replayblob-stored-network-fork {Normative rule, §Binding map after Def. replayblob}

    > "The stored $(\mathit{network\_id}, \mathit{fork\_id})$ pair is part of the immutable signing record (wallet storage only, not wire fields). Reconstruction MUST recompute $\dig(tx)$ using the stored pair and MUST NOT substitute the active network or fork; broadcast requires the stored pair to match the target branch at inclusion."

  - [ ] #ws-replayblob-decoder-strict {Normative rule, §Binding map after Def. replayblob}

    > "A decoder MUST reject any blob with malformed length, trailing bytes, unsupported \texttt{ver}, non-canonical Word limbs, or any $\mathit{fee\_max}$, $\mathit{expiry\_height}$, $a_{\mathrm{lock}}$ or fixed-output $\mathit{amount} > A_{\max} = 2^{32}-1 = \valAMAX$. Both layouts are pinned byte-for-byte in \path{wallet_kats.json} (\texttt{replay\_blob\_hex} and \texttt{replay\_blob\_bridge\_lock\_hex})."

- [ ] #ws-signer-oracle-interface {Definition of signer oracle operations, §Binding map "Signer oracle interface"}

  > "bind_and_sign(path, dig, replay_blob): Returns $\sigma$, or fails with AlreadyBoundToOther(dig$'$) or StaleFreshness when the chain tip is unavailable (\S\ref{sec:vault}). resign(path): Regenerates $\sigma$ from the stored binding, or returns Unbound. Performs no freshness check. is_bound(path): Returns bound $\dig$ or $\bot$. merge(vault_blob): Set-union merge; returns any detected conflicts (\S\ref{sec:vault}). The interface provides no \texttt{unbind}, delete or seed-enumeration operation. Application layers above the signer pass derivation paths, not seeds."

## Wallet spec — Encrypted vault

- [ ] #ws-vault-contents {Definition of vault contents, §Encrypted vault}

  > "The \emph{vault} is an authenticated, encrypted backup container storing: (i)~the binding map (\S\ref{sec:binding}, including optional caller payment IDs and delegated spending charges, safety-critical), (ii)~observed or reserved disaster-recovery leaves (Rule~\ref{wr:cursor}, safety-critical), (iii)~persisted double-sign and range-conflict freezes (safety-critical), (iv)~sole-signer ownership records (\S\ref{sec:ranges}) and writer metadata, and (v)~optionally, pending address allocations (convenience only)."

- [ ] #ws-def-vaultkey {Definition vaultkey — vault encryption key}

  > "The wallet-global vault key Word is derived from the second $32$-byte half of $\mathit{bip39}$: $\mathit{vault\_key} = \htwo\bigl(\fld(\mathit{bip39}[32{:}64]),\ \dw(\mathrm{DOM\_VLT})\bigr), \qquad \mathrm{DOM\_VLT} = \texttt{0x564c5430}$."

- [ ] #ws-vault-aead-impl-defined {Normative passage, §Encrypted vault}

  > "The AEAD algorithm and container framing are implementation-defined; embedded \texttt{replay\_blob} records MUST use Def.~\ref{def:replayblob}, and $\mathit{vault\_key}$ is pinned in \path{wallet_kats.json}."

- [ ] #ws-backup-trust-model {Normative rule, §Encrypted vault "Backup trust model"}

  > "Backup storage requires availability only. Confidentiality and integrity derive from $\mathit{vault\_key}$ authenticated encryption scoped to the seed fingerprint, network and account. A passive backup supplies exact-replay bindings, recovery exclusions and conflict detection; it does not prove that no later signing reservation occurred and MUST NOT by itself grant or transfer ordinary signing authority."

## Wallet spec — Backup persistence, union merge, and planned handoff

- [ ] #ws-write-ahead-persistence {Normative rule, §Backup persistence "Write-ahead persistence"}

  > "Before first broadcasting a newly signed transaction, the wallet MUST durably commit its local signing journal (\texttt{bindings.dat}) and update its configured backup vault (\nolinkurl{vault.bin} or configured backup folder). A failed durability write MUST leave the inputs bound and withhold the transaction."

- [ ] #ws-no-peer-replica-scan {Normative passage, §Backup persistence "Write-ahead persistence"}

  > "A single-signer wallet loads only its own configured backup file on startup and does not scan or merge arbitrary peer-writer replicas from a shared folder to grant or advance signing authority."

- [ ] #ws-union-merge-pure {Normative rule, §Backup persistence "Passive backup union merge"}

  > "Explicitly importing an authenticated backup (\texttt{vaultimport}) performs pure set union over bindings, recovery-band leaves and conflict freezes: a merge MUST NOT delete or overwrite existing records, and non-conflicting records MUST merge even when conflicts exist elsewhere."

- [ ] #ws-double-sign-alarm {Normative rule, §Backup persistence "Passive backup union merge"}

  > "Two bindings for the same signing path with distinct $\dig$ values constitute a \emph{double-sign alarm}: the wallet MUST surface the alarm immediately, MUST freeze all coins at the affected owner, and MUST refuse all further signing on that path."

- [ ] #ws-snapshot-writer-auth-sequence {Normative passage, §Backup persistence "Passive backup union merge"}

  > "Each backup snapshot authenticates its writer identity, a strictly increasing sequence reserved durably before export, and the writer's last scanned block height and hash. Importing a passive backup MUST NOT promote a new installation to ordinary signing authority or clear an incomplete-history hold."

- [ ] #ws-planned-handoff-steps {Normative rule, §Backup persistence "Planned single-signer handoff"}

  > "Moving an active ordinary signer to another machine while the original signer functions MUST use a verified planned handoff: 1. The receiving installation prepares a locked, network- and account-bound destination identity. 2. The source verifies the destination identity, checks exclusive source coverage across its local signing state and configured backup, and stages the transfer package (bindings, cursors, recovery exclusions and freezes). 3. After operator confirmation, the source durably retires its own signing authority \emph{before} returning the activation package. Repeating the same retirement request redelivers the package without re-enabling signing on the retired source. 4. The receiver checks the activation package against its prepared identity and scanned chain, writes the complete signing state atomically, and becomes the sole active signer."

## Wallet spec — Installation identity, network binding and delegated credentials

- [ ] #ws-installation-network-binding {Normative rule, §"Installation identity, copy protection, and network binding"}

  > "An installation MUST bind each seed to one network across its data directories and wallet accounts, and MUST refuse the seed on a different network before creating or replacing signing state."

- [ ] #ws-copy-protection {Normative rule, §"Installation identity, copy protection, and network binding"}

  > "An installation MUST retain state outside the signing directory sufficient to distinguish a copied directory from the original installation. Copying a signing directory MUST NOT duplicate signing authority over the original leaves: opening an unrecognized copy or an unactivated second installation MUST refuse ordinary signing rather than bootstrapping fresh authority. A sole surviving signer with no active sibling installation MAY perform an explicit Tier-2 reclaim (\texttt{sole\_device}) only after verifying that no foreign or partial range claims exist and completing a synced recovery scan and cool-down (Rule~\ref{wr:restore})."

- [ ] #ws-delegated-credentials {Normative rule, §"Delegated agent credentials"}

  > "An operator MAY expose a read-only observation credential and a separate delegated payment credential. The delegated credential MUST be restricted at RPC dispatch (including every member of a batch) to ordinary identified payments and payment-status queries, MUST NOT reset the operator's idle-lock timer, and MUST enforce per-payment and rolling-window caps (charging recipient amount plus maximum signed fee) atomically under the signer lock at the durable reservation boundary. Recorded charges MUST persist with their binding so retries, restarts, reorgs and handoffs retain the original debit; a daemon clock behind a recorded charge MUST fail closed."

## Wallet spec — Single-signer ownership and conflict freezes

- [ ] #ws-single-signer-whole-tree {Normative passage, §Single-signer ownership}

  > "Launch scope permits at most one active ordinary signer per seed (Wallet Rule~\ref{wr:multidevice}). A newly created single-signer wallet records sole whole-tree ownership $(\mathit{device\_id}, \mathit{branch}, [0, 2^{H}))$ on both branches ($\mathit{branch} \in \{0, 1\}$). Concurrent multi-device leaf-range enrollment (\texttt{enroldevice}) is retired from the launch protocol."

- [ ] #ws-sole-ownership-verification {Normative rule, §Single-signer ownership}

  > "Sole ownership verification. At unlock and before planned handoff, an ordinary signer checks that its recorded ownership covers $[0, 2^{H})$ on both branches exclusively for its own writer identity. Foreign writer claims or partial sub-range records MUST NOT be silently upgraded to whole-tree authority."

- [ ] #ws-range-overlap-alarm {Normative rule, §Single-signer ownership}

  > "Overlap and conflict alarms. Any two partially overlapping range records on a branch, or any overlapping records belonging to one writer, encountered in local state or an imported backup constitute a range-integrity failure. The wallet MUST preserve the conflict freeze durably, surface the alarm without silently trimming intervals, and refuse signing on the affected branch."

- [ ] #ws-band-boundaries-ranges {Normative rule, §Single-signer ownership}

  > "Band boundaries. Ordinary payments use leaves $[0, 48\,128)$ and end-of-life sweeps use $[48\,128, 49\,152)$; leaves $[49\,152, 65\,536)$ remain strictly reserved for disaster recovery (Rule~\ref{wr:cursor})."

## Wallet spec — Transaction construction (fee model, bounds, bridge lock)

- [ ] #ws-fee-max-signed-ceiling {Normative rule, §Fee model and floating output}

  > "The wallet MUST compute $b(h)$ under consensus Rule \emph{Base-fee update}, sign $\mathit{fee\_max}$ as a ceiling on $\mathit{realized\_fee} + \mathit{sec\_fee}$ across its intended inclusion heights under the active $(\mathit{network\_id}, \mathit{fork\_id})$, and fold $\mathit{fee\_max}$ (never $\mathit{realized\_fee}$) into $\dig(tx)$. Inclusion requires $\mathit{realized\_fee} + \mathit{sec\_fee} \le \mathit{fee\_max}$ (\texttt{FeeCeilingExceeded} otherwise)."

- [ ] #ws-track-by-digest {Normative rule, §Fee model "Provisional change and transaction tracking"}

  > "Because consensus pins $\mathit{realized\_fee}$ exactly at inclusion height $h$, the last output's amount is realized on-chain as $a_{\mathrm{last}} = \textstyle\sum a_{\mathrm{in}} - \sum\mathit{recipients} - \mathit{realized\_fee} - \mathit{sec\_fee}$, overwriting its fixed $8$-byte wire field without changing $\mathrm{vsize}$. The broadcast last-output amount is therefore provisional. A wallet MUST track transactions by $\mathit{txid} := \dig(tx)$, never by a hash of serialized wire bytes."

- [ ] #ws-output-ordering-floating {Normative rule, §Fee model "Ordering and exact-amount shapes"}

  > "Inputs and outputs MUST appear on the wire in the exact order folded into $\dig(tx)$. Output index $n_{\mathrm{out}} - 1$ always floats under the consensus tagged last-output word, regardless of owner. Therefore: Exact-amount payments require $n_{\mathrm{out}} \ge 2$: $k$ fixed-amount recipients occupy indices $0,\ldots,k-1$ ($k \le \valMAXOUTPUTS - 1$) and floating change occupies index $n_{\mathrm{out}} - 1$. A single-output transaction ($n_{\mathrm{out}} = 1$) has no fixed-amount output; it sweeps the entire fee-dependent residual [...]. A wallet MUST NOT use $n_{\mathrm{out}} = 1$ for an exact-amount payment and MAY use it for a sweep only when the floating residual is disclosed to the user."

- [ ] #ws-coin-selection-impl-defined {Normative passage, §Fee model}

  > "Coin selection, recipient placement order and $\mathit{fee\_max}$ policy are implementation-defined, provided every constructed transaction satisfies all consensus validity rules and preserves deterministic internal replay (Wallet Rule~\ref{wr:bind})."

- [ ] #ws-txbounds-before-signing {Normative rule, §Shape, amount and floor bounds}

  > "A wallet MUST enforce all consensus transaction bounds before signing: 1. Input and output counts. $1 \le n_{\mathrm{in}} \le \texttt{MAX\_INPUTS}$ and $1 \le n_{\mathrm{out}} \le \texttt{MAX\_OUTPUTS}$. 2. Per-output ceiling. Every output amount satisfies $a_j \le A_{\max} = 2^{32}-1$. 3. Aggregate output capacity. [...] A wallet MUST reject any selection with $\sum a_{\mathrm{in}} > n_{\mathrm{out}}\cdot A_{\max} + \mathit{fee\_max}$ (statically unincludable at every height) and MUST verify that the floating output does not exceed $A_{\max}$ at the minimum total fee across permitted inclusion heights."

- [ ] #ws-output-floor {Normative rule, §Shape, amount and floor bounds item 4}

  > "Output floor. $\FLOOR$ applies to every output of any multi-output version-1 transaction ($n_{\mathrm{out}} \ge 2$) and to the single change output of every version-2 bridge lock [...]. Single-output version-1 consolidations ($n_{\mathrm{out}} = 1$) are exempt from $\FLOOR$, allowing recovery of sub-floor coins. For $n_{\mathrm{out}} \ge 2$, a wallet MUST size inputs so that the floating output clears $\FLOOR$ at the signed ceiling: $\sum a_{\mathrm{in}} - \sum\mathit{recipients} - \mathit{fee\_max} \ge \FLOOR$. Implementations MUST distinguish the output-sizing failure \texttt{BelowFloor} from the fee error \texttt{FeeCeilingExceeded} [...]. A wallet SHOULD avoid residuals strictly in $(0, \FLOOR)$ through input selection or a separate single-output consolidation."

- [ ] #ws-bridgelock-canonical-opening {Normative rule, §Bridge-lock construction item 1}

  > "Canonical opening and commitment. $\mathit{chain\_id}$ and $\mathit{dest}$ MUST be canonical Words (every limb $< p$), and $\mathit{mint\_selector}$ MUST satisfy $0 \le \mathit{mint\_selector} < p$. The wallet MUST derive the consensus mint commitment over $(\mathit{chain\_id}, \mathit{mint\_selector}, \mathit{dest}, \mathit{nonce})$ (\cons, Def.\ \emph{Mint commitment}) and MUST reject any opening whose derived commitment is the all-zero Word. Where connected to a node, the wallet SHOULD verify that $\mathit{chain\_id}$ is registered before signing."

- [ ] #ws-bridgelock-deterministic-nonce {Normative rule, §Bridge-lock construction item 2}

  > "Deterministic nonce and change salt. $\mathit{nonce}$ MUST be derived deterministically from the first input's $\mathit{address\_seed}$ and signing leaf index $\ell$ per Def.~\ref{def:bnce}; caller-supplied or random nonces MUST NOT be accepted. When the change output pays the wallet itself, its salt SHOULD be derived deterministically via Def.~\ref{def:rsalt} keyed on the first input's $(\mathit{address\_seed}, \ell)$ at output index $0$."

- [ ] #ws-bridgelock-shape-fee {Normative rule, §Bridge-lock construction item 3}

  > "Shape and fee sizing. A version-2 lock MUST have $1 \le n_{\mathrm{in}} \le \texttt{MAX\_INPUTS}$ and $n_{\mathrm{out}} = 1$ (one floating change output). When sizing $\mathit{fee\_max}$, the wallet MUST include the $156$-byte version-2 wire overhead in $\mathrm{vsize}$ and enforce $\mathit{realized\_fee} + \mathit{sec\_fee} \le \mathit{fee\_max} \le A_{\max}$."

- [ ] #ws-bridgelock-amount-bounds {Normative rule, §Bridge-lock construction item 4}

  > "Lock amount, floor and capacity bounds. The wallet MUST enforce $\valMINLOCKAMOUNT \le a_{\mathrm{lock}} \le A_{\max}, \sum a_{\mathrm{in}} - a_{\mathrm{lock}} - \mathit{fee\_max} \ge \FLOOR, \sum a_{\mathrm{in}} - a_{\mathrm{lock}} \le A_{\max}$, ensuring the lock remains releasable above $\FLOOR$, the floating change clears $\FLOOR$ at the signed ceiling, and the floating change cannot exceed $A_{\max}$ even at zero realized fee."

- [ ] #ws-bridgelock-write-ahead {Normative rule, §Bridge-lock construction item 5}

  > "Domain and write-ahead binding. The lock MUST be bound and signed under the active $(\mathit{network\_id}, \mathit{fork\_id})$ through the write-ahead binding pipeline (Wallet Rule~\ref{wr:writeahead}) using the version-2 \texttt{replay\_blob} format (Def.~\ref{def:replayblob})."

## Wallet spec — Planted outputs and one-shot sweeps

- [ ] #ws-planted-one-leaf-many-inputs {Explanatory/normative passage, §Planted outputs}

  > "Third parties may send arbitrary outputs to any known address. Because consensus identifies inputs by state-tree slot (\cons, Def.\ \emph{Explicit placement}) and all inputs of a transaction sign one shared $\dig(tx)$, a wallet MAY spend up to $\texttt{MAX\_INPUTS}$ coins resting at one owner in a single transaction using one leaf (producing identical deterministic WOTS+ signatures without additional key disclosure)."

- [ ] #ws-sweep-selection {Normative rule, §Planted outputs "Sweep selection"}

  > "When spending an owner, a wallet SHOULD sweep all coins at that owner that meet confirmation depth $D$ (Wallet Rule~\ref{wr:confirm}) and exceed their marginal input fee, subject to $\valMAXINPUTS$ inputs and the aggregate capacity bound of \S\ref{sec:txbounds}. Coins shallower than $D$ MUST NOT be included."

- [ ] #ws-sweep-atomicity-batching {Normative rule, §Planted outputs "Atomicity and batching"}

  > "Once signed, a sweep consumes one leaf and obeys Wallet Rule~\ref{wr:bind}. Coins arriving later or exceeding $\valMAXINPUTS$ are swept under a subsequent leaf. A wallet SHOULD batch planted coins rather than sweep individually so $k$ planted coins consume $\lceil k / \valMAXINPUTS \rceil$ leaves rather than $k$."

- [ ] #ws-equal-commitments-by-slot {Normative rule, §Planted outputs "Equal commitments"}

  > "Consensus permits multiple coins with identical commitment $C$ at distinct slots to be spent together. A wallet tracking coins by commitment alone recovers one instance per distinct $C$; a wallet tracking coins by slot MAY recover all instances and MUST NOT reject distinct-slot inputs solely because their commitments match."

## Wallet spec — One-time leaf discipline (Chapter)

- [ ] #ws-leaf-reuse-consequence {Normative passage, Chapter One-time leaf discipline intro}

  > "Consensus enforces one spend per coin slot but does not detect WOTS+ leaf reuse. Signing two distinct messages under the same $(\mathit{owner}, \ell)$ discloses chain material enabling forgery across the entire XMSS address (including future receipts). Conforming wallets MUST enforce all rules in this chapter."

- [ ] #ws-wr-bind {Wallet Rule wr:bind — Spend binding across reorgs}

  > "Once a leaf's binding is persisted (\S\ref{sec:binding}), that leaf is permanently committed to its bound $\dig(tx)$. A wallet MUST NOT sign a second distinct $\dig(tx)$ under that leaf under any circumstance, including after a reorg, expiry, fee change or failure to broadcast. This prohibition spans all networks and forks sharing the same owner: leaf allocation and binding-map identity MUST NOT be partitioned by signing domain, and a domain mismatch is contingent, never static."

  - [ ] #ws-wr-bind-a-static-invalid {Wallet Rule wr:bind case (a) — statically invalid}

    > "The following rules govern when the wallet may re-spend the \emph{input coins} under a fresh leaf. (a) Statically invalid (coins MAY move). A transaction is statically invalid if and only if it violates a chain-independent rule from the closed list: $n_{\mathrm{in}}$ or $n_{\mathrm{out}}$ outside $[1, \valMAXINPUTS]$; an output amount $> A_{\max}$; $\sum a_{\mathrm{in}} > n_{\mathrm{out}}\cdot A_{\max} + \mathit{fee\_max}$; or malformed wire encoding (non-canonical limbs or invalid length). The leaf remains permanently spent, and the input coins MAY be re-spent under a fresh leaf."

  - [ ] #ws-wr-bind-b-contingent-freeze {Wallet Rule wr:bind case (b) — contingently invalid}

    > "(b) Contingently invalid (coins MUST freeze). Failures outside cases~(a) and~(c) are contingent. These include orphaned inputs, mempool eviction, a fee above the ceiling at the current height and domain mismatch. The wallet MUST freeze the affected inputs and MUST NOT build a competing spend. Eviction from a mempool does not establish consensus expiry."

  - [ ] #ws-wr-bind-c-expired-settle {Wallet Rule wr:bind case (c) — consensus-expired}

    > "(c) Consensus-expired (coins MAY move after the settle window). No block above the signed expiry height $e=\mathit{expiry\_height}$ can include the transaction. Once the synced active tip reaches $e+128$, the wallet MAY re-spend its unspent inputs under a fresh leaf. If several bindings cover an input, each must satisfy the expiry condition for release on this basis. The original leaf remains permanently bound to its digest."

  - [ ] #ws-wr-bind-orphan-replay-practically-dead {Wallet Rule wr:bind — orphan replay and practically-dead release}

    > "For an unexpired orphaned transaction whose inputs remain unspent on the active branch and whose stored signing domain applies, the wallet MUST replay the identical signed transaction via \texttt{resign(path)} and \texttt{replay\_blob} reconstruction (\S\ref{sec:binding}). A frozen case-(b) transaction MAY be declared \emph{practically dead}, releasing its input coins for a new spend under a fresh leaf, only after a specific conflicting on-chain block (spending an input or orphaning its funding) is buried at least $D$ blocks deep (Wallet Rule~\ref{wr:confirm}). Except as provided in case~(c), continued absence from the chain or mempools never releases a freeze."

- [ ] #ws-wr-confirm {Wallet Rule wr:confirm — Confirmation gate}

  > "A wallet MUST NOT treat a coin as spendable or sign a spend of it until it is buried at least $D$ blocks deep ($D = 6$ RECOMMENDED; wallets SHOULD raise $D$ for high values or low network hashrate). A coinbase output additionally requires consensus maturity $\mathrm{coinbase\_maturity\_blocks}$ (\cons, Def.\ \emph{Coinbase ring}), so its minimum spendable depth is $\max(\valCOINBASEMATURITY, D)$."

- [ ] #ws-wr-onetime {Wallet Rule wr:onetime — One leaf, one signed message}

  > "A wallet MUST sign at most one distinct message $\dig(tx)$ under any $(\mathit{owner}, \ell)$ pair over all time. An address MAY be reused across its $2^{H}$ leaves. Multiple inputs of a single transaction share one $\dig(tx)$ and MAY share one leaf without additional key disclosure."

- [ ] #ws-wr-cursor-monotonic {Wallet Rule wr:cursor — Monotonic leaf cursor, ordinary/EOL bands}

  > "For ordinary payments (leaves $0$ through $48\,127$) and end-of-life sweeps ($48\,128$ through $49\,151$), a wallet MUST maintain a strictly monotonic cursor per address. It MUST advance the cursor durably before releasing a signature, MUST NOT move it backward, MUST fail closed when cursor state is unavailable, and MUST apply the lower bounds of \S\ref{sec:binding} on restore or merge."

- [ ] #ws-wr-cursor-recovery-band-allocation {Wallet Rule wr:cursor — disaster-band random allocation}

  > "Leaves $49\,152$ through $65\,535$ are reserved exclusively for a recovery-only sweep to an independently controlled destination. For a fresh batch the recovery signer MUST exclude the union of durable reservations, authenticated imports and observed chain and mempool leaves. It MUST choose uniformly among the remaining indices, and durably commit the used bit, digest, input slots and exact unsigned replay intent together before signing. This allocation MUST leave the ordinary cursor unchanged. Only an operator may confirm the first recovery of a seed."

- [ ] #ws-wr-cursor-verified-resumption {Wallet Rule wr:cursor — verified resumption and journal states}

  > "Verified resumption requires the original replacement installation's current write-ahead journal or a destination-bound transfer from a recovery installation that durably retired before exporting activation authority. A passive journal can supply exclusions and exact replay, but cannot establish complete coverage of the last reservation. When the local recovery journal is missing or unusable, fresh recovery signing MUST be refused and only exact replay of recorded batches permitted. When a usable local recovery journal exists with incomplete prior recovery history, \texttt{FIRST} and \texttt{RESUME} MUST be refused; fresh recovery signing MAY proceed only after explicit operator confirmation (\texttt{REPEAT}) on the foreground recovery console acknowledging unseen-leaf collision risk over the remaining disaster band, and the installation MUST durably retain its unverified-history status across subsequent batches, restarts, and handoff checks (refusing verified recovery handoff)."

- [ ] #ws-wr-multidevice {Wallet Rule wr:multidevice — Single active signer per seed}

  > "Concurrent multi-device signing from one seed is prohibited in the launch wallet protocol. At most one ordinary signing installation may be active for a seed at any time. Moving signing authority to another machine requires a verified planned handoff (\S\ref{sec:freshness}) that durably retires the source before activating the receiver. Watch-only clients, observer credentials and operator-capped delegated payment credentials (\S\ref{sec:freshness}) operate through that single signer without duplicating signing keys."

- [ ] #ws-wr-exhaust {Wallet Rule wr:exhaust — Address retirement}

  > "Each address authorizes exactly $2^{H}$ signatures; coins remaining after leaf exhaustion are permanently unspendable. A wallet MUST: 1. Stop handing out an address for new receipts while a reserve of at least $R$ unused leaves remains. 2. Size $R \ge \lceil n / \valMAXINPUTS \rceil$ plus headroom for $n$ live coins at the address (fixed $R = 1024$ RECOMMENDED). 3. Restrict the end-of-life reserve to sweeps, keeping the disaster band of Rule~\ref{wr:cursor} unavailable to the ordinary signer."

- [ ] #ws-wr-rbf {Wallet Rule wr:rbf — No replace-by-fee}

  > "Specie has no replace-by-fee. A wallet MUST finalize all transaction terms and select $\mathit{fee\_max}$ before calling \texttt{bind\_and\_sign}, accounting for base-fee growth (including the integer minimum-$1$ step per block) and any halving-epoch security-fee step prior to $\mathit{expiry\_height}$. After signing, a wallet MUST NOT re-sign the same leaf with a higher $\mathit{fee\_max}$ or altered outputs; only identical re-emission (Wallet Rule~\ref{wr:bind}) is permitted. The wallet SHOULD disclose both fee components and $\mathit{fee\_max}$ before signing. Unconfirmed floating change has no finalized commitment and MUST NOT be spent as an input until confirmed."

- [ ] #ws-wr-used {Wallet Rule wr:used — Used leaves}

  > "A leaf becomes permanently used at the moment its binding is durably written (\S\ref{sec:binding}), prior to network broadcast. A wallet MUST NOT discard and re-sign a bound-but-unbroadcast leaf, and MUST reserve the input coins of any pending signing request against concurrent transactions. Prior receipt of payments does not consume leaves or require retiring an address."

- [ ] #ws-wr-writeahead {Wallet Rule wr:writeahead — Write-ahead binding}

  > "The signer MUST commit $(\mathit{path}, \dig, \mathit{replay\_blob})$ across an \texttt{fsync}-class durability barrier before releasing $\sigma$ so the binding survives process or power failure. In-memory tracking alone is non-conforming."

- [ ] #ws-wr-restore-fence {Wallet Rule wr:restore — cursor fence on restore}

  > "Before resuming ordinary or end-of-life signing after restore, a wallet MUST fence each address's cursor to at least the maximum of any surviving local or vault cursor and $1 + \max(\text{observed on-chain leaf indices } \ell)$, refusing any lower cursor. Because chain scanning cannot detect unconfirmed, orphaned, expired or cross-domain signatures, recovery follows three distinct paths:"

  - [ ] #ws-wr-restore-path1-handoff {Wallet Rule wr:restore path 1 — planned handoff}

    > "Planned handoff (original signer available). Transfer signing authority via the verified planned handoff protocol (\S\ref{sec:freshness}): retire the original signer durably before activating the replacement, preserving all bindings, cursors, freezes and payment-ID history."

  - [ ] #ws-wr-restore-path2-disaster {Wallet Rule wr:restore path 2 — disaster evacuation}

    > "Disaster evacuation (original signer lost). Open a recovery-only installation pinned to an independently controlled destination on a fresh seed, keeping ordinary and end-of-life signing disabled. Import any passive backup for exact replay of recorded batches, exclusions and conflict freezes, and evacuate remaining funds strictly through the disaster-recovery band (Rule~\ref{wr:cursor}). If the local recovery journal is missing or unusable, refuse fresh recovery signing and permit only exact replay of backed-up batches. If prior recovery history exists without verified journal coverage, refuse \texttt{FIRST}, \texttt{RESUME}, and verified recovery handoff; fresh draws require explicit operator \texttt{REPEAT} confirmation on the foreground recovery console and preserve unverified-history status durably."

  - [ ] #ws-wr-restore-path3-tier2 {Wallet Rule wr:restore path 3 — explicit sole-device reclaim (Tier 2)}

    > "Explicit sole-device reclaim (Tier 2). When no active sibling installation or foreign range claim exists and the operator explicitly confirms sole ownership, treat ordinary restore as hazardous: (i) Advance every touched address's cursor by a safety stride beyond its chain floor ($+1024$ leaves, clamped at $48\,128$; $+64$ leaves within the sweep reserve, preserving at least $16$ sweep leaves), including touched addresses with zero confirmed spends, so expired unconfirmed or unbroadcast transactions just above the on-chain high-water mark are not collided with. (ii) Before signing any coin, scan reachable mempools and recent blocks for spends of recovered coins and quarantine any coin with an unmatched visible spend until it confirms to depth $D$ or disappears for longer than the cool-down below. (iii) Do not treat on-chain unspent status as proof of key safety and do not exempt coins by index position. Observe a global first-spend cool-down of at least the network's mempool-expiry and practical-reorg window across the entire recovered set (or hold the delay for every coin not verified across all prior relay paths). (iv) Keep concurrent multi-device signing prohibited (Wallet Rule~\ref{wr:multidevice})."

## Wallet spec — Withheld signatures

- [ ] #ws-withheld-signatures-bounded-race {Normative rule, §Withheld signatures}

  > "After vault loss (Tier-2 restore), an adversary who captured a prior unbroadcast or orphaned signature cannot forge until the wallet signs a second distinct message under the same leaf. Because a withheld signature does not circulate, neither mempool scanning nor the Tier-2 cool-down detects it. Post-cool-down consolidation of a suspect coin MUST be presented to the operator as a bounded race: if a competing signature exists, exposure lasts until the consolidation reaches depth $D$. A wallet SHOULD consolidate suspect coins with a generous $\mathit{fee\_max}$ during low congestion, monitor mempools for a competing spend during the confirmation window, and raise a key-disclosure alarm if one appears."

## Wallet spec — Payment detection and recovery

- [ ] #ws-historical-owner-index {Normative rule, §Historical owner index and gap limit}

  > "Wallets discover payments by querying derived $\mathit{owner}$ Words against a historical address index. The index MUST answer whether an owner has \emph{ever} appeared as an output in chain history (including spent outputs), not merely whether it currently holds a live UTXO."

- [ ] #ws-wr-gap-touched {Wallet Rule wr:gap — definition of touched address}

  > "An address is \emph{touched} if it has ever appeared as an output on-chain (\emph{ever-received}), has a local or vault binding (\texttt{is\_bound}, \S\ref{sec:binding}), or holds a live local pending allocation; during seed-only restore, the predicate reduces to \emph{ever-received}."

- [ ] #ws-wr-gap-dense-allocation {Wallet Rule wr:gap — dense allocation and gap limit 1}

  > "A wallet MUST allocate addresses densely on each branch ($\mathit{change} \in \{0, 1\}$): it MUST NOT allocate index $n+1$ until index $n$ is retired (Wallet Rule~\ref{wr:exhaust}). During scanning, a wallet derives consecutive indices from $\mathit{index} = 0$ and stops at the first untouched address: the gap limit MUST be $1$ (pinned as \texttt{kdf.gap\_limit} in \path{wallet_kats.json}). Account discovery is out of scope; a single-account wallet uses $\mathit{account} = 0$, and multi-account seeds require the account list out of band."

- [ ] #ws-recovery-scan-conformance {Normative rule, §Recovery-scan conformance}

  > "The end-to-end recovery scan is normatively pinned by the \texttt{recovery} section of \path{wallet_kats.json}: consecutive per-branch derivation, touched-address evaluation, stop-at-first-untouched, spent-output exclusion, and separation of immature coinbase outputs [...] from the spendable balance. The four pinned vectors cover: (i)~\texttt{combined} [...], (ii)~\texttt{hole\_stops\_scan} (out-of-order allocation beyond an untouched index is not discovered), (iii)~\texttt{signed\_continues\_scan} (a touched address with zero live coins continues the scan), and (iv)~\texttt{restore\_quarantine} (a visible pending spend triggers quarantine without altering discovery or balance totals). Two conforming wallets restoring the same seed against the same chain MUST produce identical spendable sets, spendable balances and immature totals. Discovery does not authorize signing; every recovered coin MUST clear Wallet Rule~\ref{wr:restore} first."

- [ ] #ws-query-privacy-scan-to-untouched {Normative rule, §Recovery-scan "Query privacy"}

  > "Streaming derived owners to an untrusted third-party index discloses the wallet's address cluster. A wallet SHOULD query a self-hosted or trusted index, SHOULD batch owner queries, and SHOULD prefer local compact block-filter scanning where supported. Under dense allocation, scans issue one query per used address plus one per branch; wallets MUST still scan to the first untouched index if servers rate-limit requests."

## Wallet spec — Appendix: Behavioral conformance scenarios

- [ ] #ws-conformance-scenarios-mandatory {Normative rule, Appendix Behavioral conformance scenarios}

  > "Binding-map, vault, cursor and restore obligations are behavioral properties verified by scenario testing rather than static vectors. Every conforming wallet signer MUST pass all $15$ scenarios in Table~\ref{tab:harness}."

- [ ] #ws-scenario-01-crash-after-barrier {Conformance scenario 1}

  > "Crash after binding durability barrier, before $\sigma$ is emitted. | After restart, \texttt{bind\_and\_sign} for the same path and a different $\dig$ returns \texttt{AlreadyBoundToOther}; \texttt{resign} emits the original $\sigma$ (Rule~\ref{wr:writeahead})."

- [ ] #ws-scenario-02-merge-conflict {Conformance scenario 2}

  > "Merge two vaults binding one path to different $\dig$ values. | Double-sign alarm fires, all coins at the affected owner freeze, signing on the path is refused; non-conflicting records still merge (\S\ref{sec:freshness})."

- [ ] #ws-scenario-03-passive-import-copy {Conformance scenario 3}

  > "Passive backup imported on a second installation, or a copied signing directory opened without handoff. | Passive import merges bindings, recovery exclusions and conflict freezes for exact replay without granting ordinary signing authority; opening a copied signing directory refuses signing (\S\ref{sec:freshness})."

- [ ] #ws-scenario-04-handoff-inflight {Conformance scenario 4}

  > "Planned handoff with an active original signer and an in-flight bound-but-unconfirmed spend. | Source durably retires before exporting activation authority; after restart the retired source refuses signing and the activated receiver preserves bindings, exact replay and cursors (\S\ref{sec:freshness}, Rule~\ref{wr:restore})."

- [ ] #ws-scenario-05-disaster-tier2 {Conformance scenario 5}

  > "Disaster recovery or explicit Tier-2 sole-device reclaim after device loss. | Disaster-recovery installation keeps ordinary signing disabled, sweeps only through $[49\,152, 65\,536)$ to its fixed destination, and refuses fresh signing if its latest recovery journal is lost; Tier-2 reclaim applies cursor fencing, scan-and-quarantine and global cool-down (Rules~\ref{wr:cursor}, \ref{wr:restore})."

- [ ] #ws-scenario-06-replay-reconstruct {Conformance scenario 6}

  > "Reconstruct a broadcast transaction from vault \texttt{replay\_blob} and on-chain input openings. | Reconstructed wire matches the original up to the floating last-output amount with identical $\mathit{txid} = \dig(tx)$ (\S\ref{sec:fee})."

- [ ] #ws-scenario-07-delegated-caps {Conformance scenario 7}

  > "Delegated agent sends concurrent payments at the configured per-payment and rolling-window caps. | Only payments within both fee-inclusive caps reserve and sign; retries, restarts and reorgs retain the original debit, clock regression fails closed, and unauthorized methods (including in batches) are denied (\S\ref{sec:freshness})."

- [ ] #ws-scenario-08-overlap-import {Conformance scenario 8}

  > "Import a backup containing partially overlapping range claims on a branch, or foreign-writer claims. | Union merge completes, range-integrity alarm fires and freezes branch signing durably without trimming; foreign claims never grant whole-tree authority (\S\ref{sec:ranges})."

- [ ] #ws-scenario-09-second-network {Conformance scenario 9}

  > "Import a seed on a second network on the same installation. | Installation refuses the seed on the second network before creating or replacing signing state (\S\ref{sec:freshness})."

- [ ] #ws-scenario-10-skip-to {Conformance scenario 10}

  > "\texttt{specie\_xmss\_skip\_to} called with target ahead, at/below cursor, and $\ge 2^{H}$. | Advances strictly for valid higher targets without signing; rejects all other targets without altering the cursor (\S\ref{sec:signer})."

- [ ] #ws-scenario-11-behind-cursor {Conformance scenario 11}

  > "New binding requested behind handle cursor; \texttt{resign} of an existing binding behind handle cursor. | New binding is refused; \texttt{resign} emits byte-identical $\sigma$ without moving the cursor (\S\ref{sec:binding})."

- [ ] #ws-scenario-12-static-vs-orphan {Conformance scenario 12}

  > "Statically invalid binding ($\sum a_{\mathrm{in}} > n_{\mathrm{out}} A_{\max} + \mathit{fee\_max}$) versus an unexpired orphaned binding with removed input. | Static case allows re-spending inputs under a fresh leaf; fee-only overflow at current height remains contingent; orphan stays frozen until a conflicting block is buried $\ge D$ (Rule~\ref{wr:bind})."

- [ ] #ws-scenario-13-replayblob-decode {Conformance scenario 13}

  > "Decode a \texttt{replay\_blob} with malformed length, trailing bytes, or $\mathit{fee\_max}$, $\mathit{expiry\_height}$, $a_{\mathrm{lock}}$ or fixed amount $> A_{\max}$. | Rejected at decode without reduction (Def.~\ref{def:replayblob})."

- [ ] #ws-scenario-14-network-fork-switch {Conformance scenario 14}

  > "Restore across a network switch or fork activation. | Original digest and signature reconstruct from stored $(\mathit{network\_id}, \mathit{fork\_id})$; broadcast is refused where that domain does not apply; re-signing the same leaf under a new domain is refused; domain switches do not reset leaf cursors or bindings (Rule~\ref{wr:bind})."

- [ ] #ws-scenario-15-expiry-settle {Conformance scenario 15}

  > "A bound transaction expires at height $e$. Check the synced active tip at $e+127$ and $e+128$. Repeat with a conflicting spend buried $D$ blocks deep before $e+128$. | Without a conflict, the inputs stay frozen at $e+127$. At $e+128$ the unspent inputs are released for a fresh leaf. In the conflict case, the remaining unspent inputs may be released as soon as the conflict is $D$ deep. The old leaf stays bound in both cases (Rule~\ref{wr:bind})."

## Consensus spec (docs/spec/specie-data-structures-spec.tex) — Owner keys, digest, signature

- [ ] #cs-def-wots-owner-tree {Definition wots — Owner keys: XMSS over one-time WOTS+ (intro and digits)}

  > "An owner is the Word root of a height-$h_{\rm XMSS}=\valXMSSHEIGHT$ binary key tree with $\valXMSSCAPACITY$ WOTS+ leaves. The algorithms below define this variant; RFC~8391 is not its wire or hash specification. Signature fields and serialization are specified in Def.~\ref{def:sig}. Digits. This signature scheme fixes $w=\valWOTSW$ (base $4$); $w$ is not a configurable parameter. Each chain has $w-1$ steps. Def.~\ref{def:digest} supplies message digits $\beta_0,\ldots,\beta_{127}$. Append five base-$4$ checksum digits, least-significant first: $\mathrm{cs}=\sum_{i=0}^{127}(w-1-\beta_i),\ \beta_{128+k}=\lfloor\mathrm{cs}/w^k\rfloor\bmod w\ (k\in[0,5))$. There are $\valWOTSCHAINS$ digits in total, each in $[0,w)$."

- [ ] #cs-def-wots-chain-leaf-node {Definition wots — chain step, leaf and tree node}

  > "Chain step. For a Word $x$, chain index $i$, absolute step index $j\in[0,w-1)$ and public randomizer $\mathit{kp\_seed}\in\F^{\valKPSEEDELEMS}$: $T=[\mathrm{DOM\_CHAIN},i,j,\mathit{kp\_seed},0^{12-3-\valKPSEEDELEMS}]$, $\mathrm{step}(x;i,j)=\Hsh([x\Vert T])[0:12]$. Thus $c_i^0$ is the secret Word, $c_i^{j+1}=\mathrm{step}(c_i^j;i,j)$, and $e_i=c_i^{w-1}$ is the chain end. Leaf. $\mathit{leaf}=\htwo\bigl(\mathrm{fold}(e_0;e_1,\ldots,e_{\valWOTSCHAINS-1}), [\mathrm{DOM\_PK},\mathit{kp\_seed},0^{12-1-\valKPSEEDELEMS}]\bigr)$. Tree node. For child Words $l,r$ and address randomizer $\mathit{kp\_tree}$: $\mathrm{node}(l,r;k,m)=\htwo\bigl(\htwo(l,r), [\mathrm{DOM\_TREE},k,m,\mathit{kp\_tree},0^{12-3-\valKPTREEELEMS}]\bigr)$. Here $k\in[0,h_{\rm XMSS})$ is the children's level ($0$ for leaves), and $m$ is the parent's index in level $k+1$."

- [ ] #cs-def-wots-verification {Definition wots — verification procedure}

  > "Verification. Parse and range-check the signature under Def.~\ref{def:sig}. The verifier MUST use the transmitted $\mathit{kp\_seed}$ for the chain and leaf computations and MUST NOT re-derive it from $\mathit{kp\_tree}$. 1. For every chain $i$, start at $\sigma_i$ and apply $\mathrm{step}$ for $j=\beta_i,\ldots,w-2$ to recover $e_i$; an empty step range leaves $\sigma_i$ unchanged. 2. Compute the leaf above; set $x$ to that leaf and $q=\ell$. 3. For $k=0,\ldots,h_{\rm XMSS}-1$, set $m=\lfloor q/2\rfloor$. If $q$ is even, replace $x$ by $\mathrm{node}(x,\mathit{auth}[k];k,m)$; otherwise replace it by $\mathrm{node}(\mathit{auth}[k],x;k,m)$. Set $q=m$. 4. Accept iff $x=\mathit{owner}$."

- [ ] #cs-def-wots-deterministic-delegation {Definition wots — determinism and delegation to wallet spec}

  > "The wire signature for a fixed key, leaf and digest is deterministic. Key derivation, leaf allocation and signer persistence are specified by \walletspec."

- [ ] #cs-def-txexpiry {Definition txexpiry — transaction expiry}

  > "A transaction MUST have $1\le\mathit{expiry\_height}\le A_{\max}$. Inclusion at height $h>\mathit{expiry\_height}$ is invalid (\texttt{ExpiredTx}). Expiry is signed by Def.~\ref{def:digest}."

- [ ] #cs-def-digest {Definition digest — canonical digest}

  > "$\mathit{txid}=\dig(\mathit{tx})$ is a Word. Let $v=\texttt{txVersion}$, $(f_0,f_1)$ be the low/high $16$-bit limbs of $\mathit{fee\_max}$, and $(e_0,e_1)$ those of $\mathit{expiry\_height}$. Let $(N_0,N_1)$ and $(D_0,D_1)$ be the low/high $16$-bit limbs of \texttt{network\_id} and \texttt{fork\_id}. The signer uses the pair expected at inclusion; validation uses the pair prescribed at the actual inclusion height (Transaction signing domain). The initial Word is $W_0=[\mathrm{DOM\_DIGEST},v,n_{\mathrm{in}},n_{\mathrm{out}},f_0,f_1,e_0,e_1,N_0,N_1,D_0,D_1]$. Append the following Words, in order: 1. Each input's full commitment, in input order. 2. Each output's full commitment, in output order, except the last output contributes $\htwo(\htwo([\mathrm{DOM\_LAST\_OUTPUT},0^{11}],\mathit{owner}_{\mathrm{last}}),s_{\mathrm{last}})$ instead. 3. The version-specific suffix: [v1 none; v2 mint_commitment, chain_id, amount_word(a_lock); v3 chain_id]. [...] There is no padding or length suffix. [...] The digest signs the fee ceiling, not the realized fee, and omits the last output's amount and all placement slots."

- [ ] #cs-def-digest-wots-message-expansion {Definition digest — WOTS+ message expansion}

  > "WOTS+ message expansion. Let $M_i=\Hsh([\dig(\mathit{tx})\Vert\mathrm{DOM\_DIGEST},0^{11}])[i] \bmod 2^{16}\quad(i\in[0,16))$. Read each permutation output as its canonical field representative. The $128$ message digits are lane-major, least-significant base-$4$ digit first within each lane: $\beta_j=\bigl\lfloor M_{\lfloor j/8\rfloor}/4^{j\bmod8}\bigr\rfloor\bmod4\quad(j\in[0,128))$. Append the five checksum digits of Def.~\ref{def:wots}."

- [ ] #cs-def-sig {Definition sig — Signature}

  > "Every real input carries one XMSS signature over the shared $\dig(\mathit{tx})$, verified against that input's owner by Def.~\ref{def:wots}. Serialize each signature in this order: Chain values $\sigma_0,\ldots,\sigma_{\valWOTSCHAINS-1}$ ($\valWOTSCHAINS$ Words); $\mathit{kp\_seed}$ ($\valKPSEEDELEMS$ field elements, each \texttt{u32}); $\mathit{auth}$ ($\valAUTHNODES$ Words, leaf-side first); $\ell$ (\texttt{u32}, $\ell<\valXMSSCAPACITY$); $\mathit{kp\_tree}$ ($\valKPTREEELEMS$ field elements, each \texttt{u32}). The total is $\valSIGBYTES$ bytes. A parser MUST reject a different length, an out-of-range leaf index or any non-canonical field element (Def.~\ref{def:word}). The signature carries no separate public-key field; verification reconstructs the owner root."

- [ ] #cs-signing-domain {Normative rule, §Genesis "Transaction signing domain"}

  > "Each network definition MUST fix an unsigned $32$-bit \texttt{network\_id} and a schedule of unsigned $32$-bit \texttt{fork\_id} values. Activation heights MUST strictly increase, starting at zero; identifiers MUST NOT repeat within the schedule. At inclusion height $h$, the entry with greatest activation height $\le h$ applies, including during historical validation and reorgs. Networks requiring replay isolation MUST use distinct \texttt{network\_id} values. A fork requiring replay isolation MUST activate a distinct signing-domain pair; ordinary upgrades preserve the pair. [...] Transactions MUST NOT select either value; neither is a transaction wire field. Transaction identifiers MUST be computed using the signing domain applicable at inclusion. A transaction identifier is stable across heights within one signing domain. Authorizations for a previous domain do not carry across its replacement."

## Consensus spec — supporting definitions referenced by the wallet spec

- [ ] #cs-def-commit {Definition commit — Commitment}

  > "$C(a,\mathit{owner},s)=\htwo\bigl(\htwo(\mathrm{amount\_word}(a),\mathit{owner}),s\bigr)$. Every live coin uses this commitment. A released coin uses the derived salt of Def.~\ref{def:release}. Transaction-created coins publish their openings $(a,\mathit{owner},s)$ in the wire encoding (\S\ref{sec:txwire})."

- [ ] #cs-def-word-canonical {Definition word — Word and canonical parsing}

  > "A Word is an ordered vector of $12$ elements of $\F$. Serialize each element as a four-byte unsigned little-endian integer, in index order, producing $48$ bytes. $\EMPTY=[0]^{12}$. Every serialized field element MUST be a canonical residue $<p$; otherwise parsing MUST reject it. This rule applies to Word limbs and standalone field elements, including signature fields. Commitments, state and ring roots, owners, salts and transaction digests are Words."

- [ ] #cs-def-placement-p2-slots {Definition placement — P2 input slot rule}

  > "P2 (input). $S_{\mathrm{prev}}[i]=C_{\mathrm{in}}$ (\texttt{InputSlotMismatch}) and $i$ has not already been consumed in this block (\texttt{InputSlotConsumed}). Duplicate-input checks identify slots, not commitment values. Distinct slots with equal commitments MAY both be consumed."

## Consensus spec — transaction format and canonical wire encoding

- [ ] #cs-def-amounts {Definition amounts — amount range and limb encoding}

  > "Amounts are integers $0\le a\le A_{\max}=2^{32}-1$. Define $\mathrm{lo}=a\bmod 2^{16},\ \mathrm{hi}=\lfloor a/2^{16}\rfloor,\ \mathrm{amount\_word}(a)=[\mathrm{lo},\mathrm{hi},0^{10}]$. Both limbs MUST lie in $[0,2^{16})$. Every amount encoding MUST reject out-of-range values rather than truncate them to two limbs. Conservation and emission are specified in Rules~\ref{rule:validtx} and~\ref{rule:coinbase}."

- [ ] #cs-def-transaction-counts {Definition transaction — fields and input/output counts}

  > "A transaction contains a version, input and output lists, fee ceiling, expiry height, version-specific fields and one signature per input. All versions require $1\le n_{\mathrm{in}}\le\MAXIN$; output counts are: 1 ordinary spend $1,\ldots,\MAXOUT$; 2 bridge lock $1$; 3 bridge registration $1$. Here $\MAXIN=\valMAXINPUTS$ and $\MAXOUT=\valMAXOUTPUTS$. Coinbase and releases are separate body items, not transactions."

- [ ] #cs-txwire-field-table {§Canonical wire encoding — field table}

  > "Fields appear in the order below; all integers are unsigned little-endian. `txVersion` 1 byte u8, 1, 2, or 3; `n_in`, `n_out` 1 each u8; counts as defined above; `fee_max` 8 u64, $\le A_{\max}$; signed fee ceiling; `expiry_height` 8 u64; Def.~\ref{def:txexpiry}; Version-specific fields variable [...]; Per input: `amount` 8 u64, $\le A_{\max}$; `owner`, `salt` 48 each Words; `idx` 4 u32, $<\mathrm{CAPACITY}$; consumed slot (P2); `sig_len`, `sig` $4+\valSIGBYTES$ u32 length equal to $\valSIGBYTES$, then the signature bytes of Def.~\ref{def:sig}; Per output: `amount` 8 u64, $\le A_{\max}$; `owner`, `salt` 48 each Words; `idx` 4 u32, $<\mathrm{CAPACITY}$; inserted slot (P3)."

- [ ] #cs-txwire-strict-deserialization {§Canonical wire encoding — strict deserialization}

  > "Input and output records follow their list order. Deserialization MUST reject an unsupported version, an invalid count, an out-of-range amount, fee ceiling, expiry or slot, a malformed signature, a non-canonical field element, a short buffer or trailing bytes. Version-specific parse requirements also apply. The producer assigns placement slots at inclusion under Def.~\ref{def:placement}~P6--P9."

- [ ] #cs-txwire-unplaced-relay-form {§Canonical wire encoding — Unplaced relay form}

  > "Standalone relay and mempool transactions use the same wire layout above; no fields are omitted. Wallets emit each input and output \texttt{idx} as four zero bytes. These are placeholders, not requests to consume or insert at slot zero. Other in-range values can parse, but confer no placement authority; the producer selects and validates all slots against the inclusion parent under Def.~\ref{def:placement}. The last output amount is provisional; inclusion follows the floating-output rule below. Relay admission is local node policy."

- [ ] #cs-txwire-floating-output {§Canonical wire encoding — Floating output}

  > "The producer MUST preserve all signed fields and set only the last output's amount to the residual satisfying Rule~\ref{rule:validtx}'s conservation equation at inclusion. The resulting transaction MUST satisfy that rule's amount, output-floor and fee-ceiling requirements."

## Consensus spec — transaction validity, fee and maturity rules

- [ ] #cs-rule-validtx-inputs-signatures-floor {Consensus Rule validtx (1)–(3) — inputs, signatures, empty commitment, floor}

  > "$\Valid_{\mathit{tx}}(\mathit{tx};R,b,h)$ requires the transaction format and expiry rules of \S\ref{sec:tx}, and the following checks against the parent state root $R$ and the including header's base fee $b$ at inclusion height $h$: 1. The transaction's real inputs have distinct slots $i$ satisfying $\Mem(C_{\mathrm{in}},i,R)$. 2. Every real input's signature verifies against its owner and $\dig(\mathit{tx})$ (Defs.~\ref{def:wots}, \ref{def:digest}, \ref{def:sig}). 3. Every real output commitment differs from $\EMPTY$ (\texttt{CommitmentIsEmpty}). If there are at least two outputs, or if $\texttt{txVersion}=2$ (Def.~\ref{def:bridgelock}), each amount is at least $\FLOOR$ (\texttt{BelowFloor}). All amounts satisfy Def.~\ref{def:amounts}."

- [ ] #cs-rule-validtx-fee-ceiling {Consensus Rule validtx (4) — realized fee and fee ceiling}

  > "The realized fee is $\mathit{realized\_fee}=\left\lfloor b\,\mathrm{vsize}(\mathit{tx})/\mathrm{VSIZE\_REF}\right\rfloor$. Here $\mathrm{vsize}$ is the canonical serialized transaction length excluding placement fields, and $\mathrm{VSIZE\_REF}$ is the $1$-in/$2$-out reference size. $\mathit{realized\_fee}+\mathit{sec\_fee}$ MUST NOT exceed $\mathit{fee\_max}$ (\texttt{FeeCeilingExceeded}). Lock amounts and registration burns are outside this ceiling."

- [ ] #cs-rule-validtx-conservation {Consensus Rule validtx (5) — exact conservation}

  > "Conservation holds over real inputs and outputs: $\sum a_{\mathrm{in}}-\sum a_{\mathrm{out}}-a_{\mathrm{lock}}-f_{\mathrm{reg}} =\mathit{realized\_fee}+\mathit{sec\_fee}$. A transaction violating this equality is invalid (\texttt{BadConservation}). Here $a_{\mathrm{lock}}=0$ outside version~2, $f_{\mathrm{reg}}=\mathrm{REGISTRATION\_FEE}$ for version~3 and zero otherwise, and $\mathit{sec\_fee}$ follows Rule~\ref{rule:secfee}. All sums, differences and fee calculations in this rule are exact integer arithmetic, not field arithmetic or unsigned wrapping subtraction. Intermediate values are signed and wide enough for the operands and products."

- [ ] #cs-rule-basefee-update {Consensus Rule basefee — base-fee update (bounds fee_max growth to expiry)}

  > "The header field \texttt{baseFee} is $b(h)$. [...] Genesis: $b(0)=\FFEE$. [...] $D = \texttt{BASE\_FEE\_MAX\_CHANGE\_DENOM} = 8$. Compute, using integer arithmetic with $128$-bit intermediates, $c = b(h)+\max(1,\lfloor b(h)(U-\tau)/(\tau D)\rfloor)$ if $U>\tau$; $b(h)-\max(1,\lfloor b(h)(\tau-U)/(\tau D)\rfloor)$ if $U<\tau$; $b(h)$ if $U=\tau$; $b(h+1)=\min(\mathrm{BASE\_FEE\_MAX},\max(\FFEE,c))$. The ceiling is $\mathrm{BASE\_FEE\_MAX}=\valBASEFEEMAX$; clamp the full sum before narrowing it."

- [ ] #cs-rule-secfee {Consensus Rule secfee — security fee schedule by halving epoch}

  > "At inclusion height $h$, let $k=\lfloor h/\texttt{HALVING\_INTERVAL}\rfloor$. $\mathit{sec\_fee}(\mathit{tx}) = \lfloor r_{\mathrm{bps}}[k] \cdot \sum_{\real} a_{\mathrm{in}} / 10^{4}\rfloor$. $k$: 0..6 → 4; 7 → 12; 8 → 16; 9 → 18; 10 → 19; $\ge 11$ → 20 [$r_{\mathrm{bps}}[k]$]."

- [ ] #cs-rule-indep-parent-state {Consensus Rule indep — independence (no intra-block spend chaining)}

  > "All transactions validate against the same $R_{\mathrm{prev}}$ (the parent header's \texttt{stateRoot}) and the including block's base fee $b$: (i) $\forall\, \mathit{tx} \in \mathit{txs}:\ \Valid_{\mathit{tx}}(\mathit{tx}; R_{\mathrm{prev}}, b,h)$; (ii) the block's recorded input slots satisfy Def.~\ref{def:placement}~P2."

- [ ] #cs-def-ring-coinbase-maturity {Definition ring — coinbase maturity ring, first spendable height}

  > "The ring $G$ is a depth-$d_{\rm ring}$ binary Merkle tree with $2^{d_{\rm ring}}$ slots and root $Q$. Depth is a per-network consensus parameter satisfying $1\le d_{\rm ring}\le32$; mainnet uses $d_{\rm ring}=\valRINGDEPTH$ ($\valRINGSLOTS$ slots, maturity $\valCOINBASEMATURITY$ blocks). [...] A coinbase created at height $h$ is first spendable at height $h+2^{d_{\rm ring}}+1$, since a coin inserted at maturity cannot be spent in the same block (P2)."

## Consensus spec — bridge lock

- [ ] #cs-def-bridgelock-validation {Definition bridgelock — bridge-lock transaction validation}

  > "A version-$2$ transaction moves $a_{\mathrm{lock}}$ into a registered spend layer's reserve. It has at least one input and exactly one ordinary floating output (Chapter~\ref{sec:tx}); the lock itself creates no coin in $S$. [...] Validation MUST enforce: (i) $\mathit{chain\_id}$ is registered (\texttt{BridgeLockUnregisteredChain}). [...] (ii) $\texttt{MIN\_LOCK\_AMOUNT}\le a_{\mathrm{lock}}\le A_{\max}$, where $\texttt{MIN\_LOCK\_AMOUNT}=\valMINLOCKAMOUNT$ units (the smallest gross amount satisfying $a-\lfloor 40a/10^4\rfloor\ge\FLOOR$) ensures every minimum-sized lock remains releasable above $\FLOOR$ under Rule~\ref{rule:secfee}'s terminal release-fee rate. (iii) Its single floating output satisfies $\mathit{amount}\ge\FLOOR$ (\texttt{BelowFloor}; Rule~\ref{rule:validtx}(3)). (iv) $\mathit{mint\_commitment}$ equals the derivation in Def.~\ref{def:mintcommit} from the carried opening and the credited $\mathit{chain\_id}$. (v) Rule~\ref{rule:validtx}'s conservation equation holds at the including block's base fee, with the signed $a_{\mathrm{lock}}$ and $f_{\mathrm{reg}}=0$."

- [ ] #cs-def-mintcommit {Definition mintcommit — mint commitment; nonce uniqueness delegated to wallet}

  > "For Word values $\mathit{chain\_id}$, $\mathit{dest}$ and $\mathit{nonce}$, and a canonical field value $\mathit{mint\_selector}<p$, the mint commitment is $\mathit{token\_struct}=[\mathrm{DOM\_BRIDGE\_MINT},\mathit{mint\_selector},0^{10}]$, $\mathit{token\_word}=\htwo(\mathit{token\_struct},\mathit{chain\_id})$, $\mathit{mint\_commitment}=\htwo(\htwo(\mathit{token\_word},\mathit{dest}),\mathit{nonce})$. Consensus does not require nonce uniqueness; wallet nonce derivation is specified in \walletspec."

- [ ] #cs-bridgewire-v2-fields {§Lock — Wire format (version 2)}

  > "After the common prefix through $\mathit{expiry\_height}$ (\S\ref{sec:txwire}), encode: $\mathit{chain\_id}$ 48 Word; $a_{\mathrm{lock}}$ 8 u64, $\le A_{\max}$; $\mathit{mint\_selector}$ 4 u32, $<p$; $\mathit{dest}$ 48 Word; $\mathit{nonce}$ 48 Word. Then encode the common input and output records. Require version~2 and $n_{\mathrm{out}}=1$. Reject missing opening fields, out-of-range integers, non-canonical Words, a short buffer or trailing bytes, in addition to the common parse checks. The mint commitment is derived, not transmitted."

## Consensus spec and companion — body-size limits bounding node responses

- [ ] #cs-rule-bodysize {Consensus rule rule:bodysize "Serialized body size", consensus spec (specie-data-structures-spec.tex); MAX_PAYLOAD = 33,488,896 bytes per docs/spec/generated/consts.tex}

  > "A block whose serialized producer body (Def.~\ref{def:bodygrammar}) exceeds $\texttt{MAX\_PAYLOAD}=\valMAXPAYLOAD$ bytes MUST be rejected. Equality is permitted by this size rule. The length includes every byte of every body section, including counts, placement fields, releases and witnesses. It excludes the header, outer length prefixes, transport framing and separately supplied chain aggregates. It is the serialized byte length, not fee occupancy or transaction virtual size. [...] Aggregate objects have their own \texttt{MAX\_AGG\_SIZE} limit (Def.~\ref{def:aggwire})."

## Banded XMSS paper (docs/papers/specie-banded-xmss.tex) — Introduction and system model

- [ ] #bx-intro-three-failure-modes {Explanatory passage, §1 Introduction}

  > "Each leaf may sign at most one distinct message; signing two distinct messages under the same leaf discloses intermediate WOTS+ chain values and can make forgery feasible. In self-custodial wallets, three failure modes dominate: 1. Total device loss: after failure, a ledger scan reveals only confirmed spends, leaving unconfirmed, unbroadcast, or orphaned signatures invisible during mnemonic restore. 2. Premature exhaustion and retries: small tree heights can exhaust an address before funds are swept, while fee-bump retries or storage rollbacks risk signing a modified transaction under a used leaf. 3. Passive backup staleness: an encrypted backup from cloud storage or removable media can authenticate cleanly while omitting the lost signer's final local reservations."

- [ ] #bx-def-reuse {Definition reuse — Leaf reuse, §2.1}

  > "An address \(\mathrm{pk}\) suffers \emph{leaf reuse} if there exist distinct message digests \(d_1 \neq d_2\) and a leaf index \(\ell \in \mathcal{L}\) such that both \(\alg{XMSS.Sign}(s, \ell, d_1)\) and \(\alg{XMSS.Sign}(s, \ell, d_2)\) are generated."

  - [ ] #bx-same-digest-safe {Explanatory passage after Def. reuse, §2.1}

    > "Re-evaluating \(\alg{XMSS.Sign}(s, \ell, d)\) on the \emph{same} digest \(d\) yields the identical signature and reveals no additional key material. By contrast, an adversary observing both \(\sigma(\ell, d_1)\) and \(\sigma(\ell, d_2)\) with \(d_1 \neq d_2\) learns intermediate WOTS+ chain values wherever the digests differ, which can make forgery feasible. We treat any leaf reuse as a failure and do not rely on the remaining margin."

- [ ] #bx-fault-classes {Definition of failure model, §2.2 Wallet installations and failure model}

  > "A \emph{wallet installation} \(I\) consists of a unique installation identifier \(\mathrm{id}_I\), a local non-volatile write-ahead store \(\mathcal{D}_I\), and read/broadcast access to a validating node supplying the synchronized active ledger and mempool. We study the single-active-signer setting under five fault classes: 1. Fail-stop crash: \(I\) halts abruptly at any instruction, including mid-commit or between signing and network broadcast. 2. Unpublished signatures: \(I\) emits a signature whose transaction is lost prior to broadcast, dropped by peers, or orphaned by a chain reorganization. 3. Total device loss: \(I\) and \(\mathcal{D}_I\) are permanently lost; the operator retains the mnemonic seed \(s\) and optionally an authenticated passive backup file. 4. Offline resurrection: Original installation \(A\) becomes unreachable before recovery starts on \(B\), then later powers on, still running conforming software, and emits normal transactions. 5. Double loss during recovery: Recovery installation \(B\) commits one or more recovery batches and is itself destroyed without completing a planned handoff."

- [ ] #bx-assumption-a1-a2 {Assumptions A1 (Conformance) and A2 (Honest durability), §2.2}

  > "(A1) Conformance. Every installation holding \(s\) runs the signer of \S\ref{sec:construction}. An adversary who extracts \(s\) from a stolen device can sign with any leaf; that is key compromise, which no leaf-management scheme prevents. (A2) Honest durability. A commit to \(\mathcal{D}_I\) returns only once the written state survives power loss."

- [ ] #bx-assumption-a3-fixed-params {Assumption A3 — Fixed public parameters, §2.2}

  > "(A3) Fixed public parameters. The height \(H\) and the band sizes of Definition~\ref{def:partition} are protocol-fixed constants for the wallet derivation version, never user-configurable, so a replacement holding only \(s\) recomputes the exact same band boundaries as the lost signer."

- [ ] #bx-assumption-a4-no-rollback {Assumption A4 — No cloning or rollback, §2.2}

  > "(A4) No cloning or rollback. We exclude live installation cloning and full-disk state rollback of an active signer (e.g., duplicating a running VM snapshot); without a remote lock or hardware monotonic counter, no purely local protocol can detect rollback of an active image."

- [ ] #bx-passive-backup-no-freshness {Explanatory passage, §2.2 "Passive backups and reachability"}

  > "Because a local signer \(A\) commits reservations to \(\mathcal{D}_A\) without contacting a consensus lock or trusted third party, an authenticated passive backup \(V_k\) (together with \(s\) and the synced ledger and mempool) gives a replacement \(B\) the exact same view whether \(A\) failed immediately after exporting \(V_k\) or committed an unbroadcast reservation after \(V_k\) and crashed before exporting \(V_{k+1}\). Passive backups therefore cannot establish freshness. However, \(B\) need not learn which execution occurred---only find a leaf unused in every execution consistent with its view. Call a leaf \(\ell\) \emph{reachable} for \(B\) if some execution consistent with \(B\)'s view has \(A\) binding \(\ell\) to a digest absent from that view, and write \(\mathrm{Reach}_A\) for the set of reachable leaves."

- [ ] #bx-prop-reach {Proposition reach — Reachability criterion, §2.2}

  > "A replacement \(B\) can sign a fresh digest at leaf \(\ell\) without risking leaf reuse against \(A\) if and only if \(\ell \notin \mathrm{Reach}_A\)."

  - [ ] #bx-reach-bound-sources {Explanatory passage after Prop. reach, §2.2}

    > "Chain-tip scans, cooldowns, and local ``sole device'' assertions do not shrink \(\mathrm{Reach}_A\) for an unconstrained monotonic signer, and a fixed leaf-stride jump is safe only if the signer itself enforces a matching bound. Safe recovery therefore needs a bound on \(\mathrm{Reach}_A\) that \(B\) can compute: an explicit retirement proof from an intact source (\S\ref{sec:handoff}), a \emph{static} bound leaving part of the tree unreachable by construction (\S\ref{sec:construction}), or a \emph{dynamic} bound tied to confirmed ledger state (\S\ref{sec:alternatives})."

## Banded XMSS paper — Construction

- [ ] #bx-def-partition {Definition partition — Three-band leaf partition, §3.1}

  > "Let \(N = 2^H\) and let \(R_{\mathrm{eol}}, R_{\mathrm{rec}}\) be positive reserve parameters satisfying \(R_{\mathrm{eol}} + R_{\mathrm{rec}} < N\). Set \(\beta_1 = N - R_{\mathrm{eol}} - R_{\mathrm{rec}}\) and \(\beta_2 = N - R_{\mathrm{rec}}\). The leaf space \(\mathcal{L} = \{0,\dots,N-1\}\) is partitioned into three pairwise disjoint inclusive intervals: \(\Bnorm = [0,\; \beta_1 - 1]\), \(\Beol = [\beta_1,\; \beta_2 - 1]\), \(\Brec = [\beta_2,\; N - 1]\). Every signing invocation carries a purpose tag \(\tau \in \{\mathrm{norm}, \mathrm{eol}, \mathrm{rec}\}\) and is rejected if \(\ell \notin \mathcal{B}_\tau\)."

  - [ ] #bx-band-sizes-domain-tag {Rationale passage after Def. partition, §3.1}

    > "By~(A3), \(H\) is a consensus constant and \((R_{\mathrm{eol}}, R_{\mathrm{rec}})\) are fixed by the wallet derivation version, so any change to band sizes requires a distinct derivation domain tag. Separating \(\Beol\) from \(\Brec\) ensures that ordinary address exhaustion sweeps funds using \(\Beol\) without touching \(\Brec\), while XMSS verification remains unchanged."

- [ ] #bx-dual-state-rationale {Rationale passage, §3.2 Dual-state signer specification}

  > "A single scalar monotonic cursor \(c \in \{0,\dots,N\}\) is incompatible with unordered random draws in \(\Brec\): if batch~1 of a first recovery draws \(\ell_1 = N - 1\), the cursor advances to \(c = N\) and strands the remaining \(R_{\mathrm{rec}} - 1\) unused recovery leaves. Conversely, calling an exact-replay helper directly for fresh digests would bypass write-ahead durability and leaf-reuse checks. Banded XMSS therefore separates signing into three primitives over one shared tree."

- [ ] #bx-durable-state-components {Definition of per-address durable signer state, §3.2}

  > "For each address \(\mathrm{pk}\), durable storage \(\mathcal{D}_I\) maintains: (i) a mode flag \(\mathrm{mode} \in \{\mathrm{active}, \mathrm{retired}, \mathrm{rec\_only}\}\); (ii) a monotonic cursor \(c \in [0, \beta_2]\) governing \(\Bnorm \cup \Beol\); (iii) an \(R_{\mathrm{rec}}\)-bit allocation bitmap \(U \subseteq \Brec\) recording known used or observed disaster leaves; (iv) a write-once binding map \(M : \mathcal{L} \rightharpoonup (d, \mathrm{intent})\) storing each bound digest and its \emph{intent} (the canonical unsigned transaction from which \(d\) is recomputed); and (v) an optional pinned evacuation destination \(\mathrm{dst}^*\) under a seed independent of \(s\)."

- [ ] #bx-sign-monotonic {Algorithm SignMonotonic, §3.2 paragraph 1}

  > "On input \((\tau, \ell, d, \mathrm{intent})\) with \(\tau \in \{\mathrm{norm}, \mathrm{eol}\}\): 1. Assert \(\mathrm{mode} = \mathrm{active}\), \(\ell \in \mathcal{B}_\tau\), \(\ell \ge c\), and \(\ell \notin \mathrm{dom}(M)\). 2. Atomically commit \(c \leftarrow \ell + 1\) and \(M[\ell] \leftarrow (d, \mathrm{intent})\) to \(\mathcal{D}_I\). 3. Compute \(\sigma \leftarrow \alg{XMSS.Sign}(s, \ell, d)\), verify \(\alg{XMSS.Verify}(\mathrm{pk}, d, \sigma) = 1\), and return \(\sigma\)."

- [ ] #bx-sign-evac {Algorithm SignEvac, §3.2 paragraph 2}

  > "On input \((\ell, d, \mathrm{intent}, \mathrm{auth}_{\mathrm{human}})\): 1. Assert \(\mathrm{mode} = \mathrm{rec\_only}\), \(\ell \in \Brec\), \(\ell \notin U\), and \(\ell \notin \mathrm{dom}(M)\). 2. Verify interactive on-device human authorization \(\mathrm{auth}_{\mathrm{human}}\) (gated by passphrase or hardware confirmation, unavailable to automated or delegated RPC credentials) bound to \((\mathrm{intent}, \mathrm{dst}^*)\), and assert that every output of \(\mathrm{intent}\) pays to \(\mathrm{dst}^*\) with no change back to \(s\). The wallet rejects any destination in its finite discovered address set (up to the scan gap limit); for an external address, verifying seed independence rests with the operator. 3. Atomically commit \(U \leftarrow U \cup \{\ell\}\) and \(M[\ell] \leftarrow (d, \mathrm{intent})\) to \(\mathcal{D}_I\) under an exclusive lock so concurrent callers observe at most one winner for \(\ell\). 4. Derive \(\mathrm{otsk}_\ell\) and \(\mathrm{auth}_\ell\) from \((s, \ell)\), compute \(\sigma \leftarrow \alg{XMSS.Sign}(s, \ell, d)\), verify against \(\mathrm{pk}\), and return \(\sigma\)."

- [ ] #bx-replay {Algorithm Replay, §3.2 paragraph 3}

  > "On input \((\ell, d)\): assert \(\mathrm{mode} \neq \mathrm{retired}\) and that \((\ell, d)\) matches \(M[\ell]\) in \(\mathcal{D}_I\), recompute \(\sigma \leftarrow \alg{XMSS.Sign}(s, \ell, d)\), verify against \(\mathrm{pk}\), and return \(\sigma\). \(\alg{Replay}\) never mutates \(c\), \(U\), or \(M\), and never signs a digest absent from \(M[\ell]\). Disallowing \(\alg{Replay}\) on a retired installation keeps post-handoff broadcasts on the activated destination."

- [ ] #bx-evac-leaf-selection {Algorithm passage "Evacuation leaf selection", §3.2}

  > "The replacement first latches \(\mathrm{rec\_only}\) mode (disabling \(\alg{SignMonotonic}\)), then scans the synchronized ledger, the connected node's mempool, and all imported authenticated backups to initialize \(U\) to the union of all observed Band-3 leaves (blocking on any node read failure). Each new evacuation batch selects \(\ell\) uniformly without replacement from \(\Brec \setminus U\) (or via random-start cyclic stepping in ascending index order; \S\ref{sec:analysis}) and calls \(\alg{SignEvac}\)."

## Banded XMSS paper — Planned handoff and verified resumption

- [ ] #bx-handoff-epoch-keys {Protocol setup, §4.1 Retire-before-export handoff}

  > "When an intact installation \(A\) migrates to a replacement \(B\), normal signing continues on the same seed via a four-step key/state transfer protocol parameterized by a monotonic epoch \(e \in \mathbb{N}\). A fresh original signer initializes \(e = 1\); an unactivated replacement \(B\) initializes \(e_B = 0\). Transfers are authenticated under a seed-derived key \(K_{\mathrm{xfer}} = \alg{KDF}(s, \text{``HANDOFF''})\) disjoint from passive backup keys \(K_{\mathrm{bak}} = \alg{KDF}(s, \text{``BACKUP''})\), carrying an explicit activation tag and target \(\mathrm{id}_B\) so passive backups are rejected by \(\alg{Activate}\)."

- [ ] #bx-handoff-steps {Protocol steps Prepare/QuiesceRetire/Transfer/Activate, §4.1}

  > "1. \(\alg{Prepare}(B)\): \(B\) generates \(\mathrm{id}_B\) with \(e_B = 0\) and signing disabled; the operator confirms \(\mathrm{id}_B\). 2. \(\alg{QuiesceRetire}(A, \mathrm{id}_B)\): \(A\) locks all accounts, blocks new signing calls, settles in-flight bindings, and atomically writes \(\mathrm{mode}_A \leftarrow \mathrm{retired}\) together with a retryable payload \(\mathcal{T}_{A \to B} = \alg{Auth}_{K_{\mathrm{xfer}}}(\text{``ACTIVATE''}, \mathrm{id}_B, \text{net}, e+1, \mathrm{role}, c, U, M, \mathrm{dst}^*)\) for \(\mathrm{role} \in \{\mathrm{active}, \mathrm{rec\_only}\}\) (with \(\mathrm{dst}^* = \bot\) when \(\mathrm{role} = \mathrm{active}\)). 3. \(\alg{Transfer}\): \(\mathcal{T}_{A \to B}\) moves over any untrusted channel (local file, QR, or cloud folder). 4. \(\alg{Activate}(B, \mathcal{T}_{A \to B})\): \(B\) verifies \(\alg{Auth}_{K_{\mathrm{xfer}}}\), the activation tag, \(\mathrm{id}_B\), network identifier, and \(e_{\mathcal{T}} > e_B\), then atomically commits the imported state, \(e_B \leftarrow e_{\mathcal{T}}\), and \(\mathrm{mode}_B \leftarrow \mathrm{role}\) before reconciling with the ledger and enabling signing."

- [ ] #bx-handoff-interruption {Explanatory/normative passage, §4.1 after steps}

  > "If interrupted before step~2 commits, only \(A\) can sign. If interrupted between steps~2 and~4, neither can sign until \(A\) redelivers \(\mathcal{T}_{A \to B}\) to \(B\); a missing acknowledgment never reactivates \(A\) or authorizes a third installation \(C\). Duplicate delivery after \(B\) advances is ignored since \(e_{\mathcal{T}} \le e_B\), preventing cursor rollback."

- [ ] #bx-handoff-liveness-limits {Passage "Liveness limits", §4.1}

  > "The protocol trades liveness for safety. If \(B\) is destroyed after step~2, \(A\) stays retired and \(\mathcal{T}_{A \to B}\) is bound to an identity that no longer exists. For \(\mathrm{role} = \mathrm{active}\) the operator treats this as a first total loss and evacuates through Band~3 on a fresh installation; Proposition~\ref{thm:firstloss} still applies because no installation has signed in \(\Brec\). For \(\mathrm{role} = \mathrm{rec\_only}\) the retired source still holds its complete \((U, M)\), but a new installation can import that state only as a passive backup: whether the lost destination activated and drew further Band-3 leaves cannot be verified, so continuing is a blind repeat (\S\ref{sec:analysis}) even though the source is intact."

- [ ] #bx-verified-resumption-two-cases {Definition of verified resumption, §4.2}

  > "Consistent with Proposition~\ref{prop:reach}, \emph{verified resumption}---machine certainty that the journal covers the last local reservation---holds in exactly two cases: 1. Intact local restart: \(B\) reopens its own uncopied, unrolled-back store \(\mathcal{D}_B\) and reconciles any interrupted commit before drawing new leaves. 2. Retired recovery handoff (\(B \to C\)): \(B\) runs the handoff protocol above with \(\mathrm{role} = \mathrm{rec\_only}\), durably retiring before exporting \((U, M, \mathrm{dst}^*)\) to \(C\)."

- [ ] #bx-passive-import-replay-only {Normative passage, §4.2}

  > "After unexpected loss of \(B\), importing an authenticated passive backup of \(B\)'s journal onto \(C\) merges it by set union: every recorded Band-3 leaf is added to \(U\), and every recorded batch whose digest recomputes from its stored intent for the same network and whose inputs remain unspent is offered for exact \(\alg{Replay}\). Importing that backup never grants verified resumption for fresh Band-3 draws."

- [ ] #bx-table-guarantees {Summary table tab:security — guarantees per fault scenario, §4.2}

  > "Planned move (A→B): reuse risk 0, Guaranteed, Retire-before-export transfer bound to id_B and epoch e. Evacuation with observed Band-3 history (incl. first total loss): 0, Guaranteed, given attestation, Disjoint B_rec and ledger/backup exclusions in U; human attests no unobserved prior Band-3 signatures. Crash before broadcast or reorg on active/recovery host: 0, Guaranteed, Commit-before-sign write-ahead durability with deterministic Replay. Verified resumption on B or retired handoff B→C: 0, Guaranteed. Passive backup import after unexpected loss of B: 0 (replay), Replay only, Set-union merge into U and exact Replay of verified batches; never claims freshness. Blind repeat after unobserved prior Band-3 draw: P_unif or P_cyc, Probabilistic, Outside verified resumption; 1/16,384 for (1,1); human-only policy decision. Destination lost mid-handoff: 0 or blind repeat, Depends on role."

## Banded XMSS paper — Security analysis

- [ ] #bx-commit-before-sign {Explanatory passage, §5 Security analysis intro}

  > "Both \(\alg{SignMonotonic}\) and \(\alg{SignEvac}\) follow the standard commit-before-sign ordering: under~(A2), a crash before commit emits no signature (with ambiguous writes reconciled by preferring to burn \(\ell\)), while a crash after commit or a chain reorganization permits byte-identical replay via \(\alg{Replay}\) without consuming another leaf."

- [ ] #bx-prop-firstloss {Proposition firstloss — No leaf reuse on observed-history evacuation, §5}

  > "Suppose an address \(\mathrm{pk}\) is governed by Banded XMSS (Definition~\ref{def:partition}) from key generation, (A1)--(A4) hold for every prior installation, and every leaf in \(\Brec\) signed prior to the current evacuation appears in \(U\) (which holds on any first disaster recovery and on any repeat recovery whose prior evacuation leaves confirmed on-chain or were imported into \(U\)). Let \(S_{\mathrm{prior}} \subseteq \mathcal{L}\) be the set of all leaves ever signed by prior normal/EOL installations (including unconfirmed, unbroadcast, expired, and post-loss offline signatures) together with any prior Band-3 leaves, and let \(S_{\mathrm{rec}} \subseteq \mathcal{L}\) be the set of leaves freshly allocated by a single conforming recovery installation \(B\) during the evacuation. Then \(S_{\mathrm{prior}} \cap S_{\mathrm{rec}} = \varnothing\), and no leaf in \(S_{\mathrm{rec}}\) signs two distinct digests."

  - [ ] #bx-prop-firstloss-proof {Proof sketch of Prop. firstloss, §5}

    > "By Definition~\ref{def:partition}, \(\alg{SignMonotonic}\), and~(A3), every prior normal or EOL signature lies in \(\Bnorm \cup \Beol = [0, \beta_2 - 1]\), disjoint from \(\Brec = [\beta_2, N - 1]\), while by hypothesis every prior Band-3 signature lies in \(U\). Within \(B\), \(\alg{SignEvac}\) selects only \(\ell \in \Brec \setminus (U \cup \mathrm{dom}(M))\) and atomically records \((\ell, d)\) in \(U\) and \(M\) before invoking \(\alg{XMSS.Sign}\); replays of \(d\) invoke \(\alg{Replay}\) on the same \((\ell, d)\), while any \(d' \neq d\) requires a fresh \(\ell' \notin U\)."

- [ ] #bx-firstloss-not-covered {Passage "What the proposition does not cover", §5}

  > "The hypothesis that no \emph{unobserved} prior Band-3 signatures exist is supplied by the human operator and cannot be checked by \(B\): concurrent recovery installations from the same seed, or an aborted unconfirmed recovery omitted from \(U\), fall under Theorem~\ref{thm:blind}. The proposition also concerns leaf reuse only: a surviving conforming installation \(A\) may still race \(B\) to spend the same coin using distinct leaves without compromising the address key."

- [ ] #bx-prop-handoff {Proposition handoff — Single-writer handoff, with proof, §5}

  > "Under (A1)--(A4), the retire-before-export protocol (\S\ref{sec:handoff}) maintains at most one installation in \(\mathrm{active}\) mode at every point in time across crashes, dropped messages, duplicate deliveries, and replayed historical transfers. Proof. \(A\) commits \(\mathrm{mode}_A = \mathrm{retired}\) strictly before emitting \(\mathcal{T}_{A \to B}\), and both \(\alg{SignMonotonic}\) and \(\alg{SignEvac}\) refuse once retired (persisted across restarts by~(A2)). \(B\) stays inactive until \(\alg{Activate}\) verifies \(\mathcal{T}_{A \to B}\), so \(A\)'s signing interval strictly precedes \(B\)'s. Binding \(\mathrm{id}_B\) under \(K_{\mathrm{xfer}}\) prevents acceptance by any third installation \(C\) or from passive backups, and requiring \(e_{\mathcal{T}} > e_B\) (with \(e_B = 0\) initially) prevents duplicate or stale transfers from rolling back state."

- [ ] #bx-tlc-model-scope {Description of TLC model check, §5.1 Finite-state model checking}

  > "[...] we formalize the signer and handoff protocol in TLA+ and check a finite instance with TLC: \(N = 6\) leaves (\(\Bnorm = \{0,1\}\), \(\Beol = \{2\}\), \(\Brec = \{3,4,5\}\)), three installations \(\{A,B,C\}\), and two digests \(\{d_1,d_2\}\), under the state constraint \(|\mathit{emitted}| \le 4\) and \(|\mathit{channel}| \le 2\). The specification splits \(\alg{SignMonotonic}\) into separate durable-commit and signature-emission actions so crashes can occur pre-broadcast, models unordered Band-3 evacuation across restarts, allows passive backup export and import, allows drop/redeliver and destination destruction during handoff, and allows \(A\) to keep signing normally after \(B\) enters recovery. Entry into recovery is gated by a first-loss guard encoding the human attestation (no prior Band-3 use); the no-leaf-reuse invariant holds only under that guard."

- [ ] #bx-tlc-invariants-mutants {Claimed TLC invariants and mutation results, §5.1}

  > "[...] with \(0\) errors across seven safety invariants (type safety, no leaf reuse, at most one active normal writer, band disjointness, write-ahead commit before emission, monotonic epochs without rollback, and no promotion from passive backups) together with write-once binding persistence. Four mutation checks [...] confirm sensitivity of both the protocol and its assumptions: emitting a transfer before retiring violates single-writer safety at depth~\(4\); promoting a passive backup violates backup non-promotion at depth~\(3\); removing the human-attestation guard produces a Band-3 leaf-reuse trace between two recovery installations at depth~\(5\) (exhibiting Theorem~\ref{thm:blind}); and allowing local store rollback of an active signer produces normal-band leaf reuse at depth~\(6\) (confirming assumption~(A4) is necessary). [...] Unbounded-parameter mechanized proofs remain future work."

- [ ] #bx-thm-blind {Theorem blind — Blind-repeat collision probabilities, §5.2}

  > "Suppose \(b_1\) unobserved prior leaves lie inside \(R\) apparently unused indices of \(\Brec\), with \(b_1 + b_2 \le R\). 1. Under independent uniform sampling without replacement of \(b_2\) indices, the exact probability of at least one leaf collision is \(P_{\mathrm{unif}}(R, b_1, b_2) = 1 - \binom{R - b_1}{b_2}/\binom{R}{b_2}\). 2. Under random-start cyclic allocation---each recovery orders the \(R\) available leaves in ascending leaf-index order, samples one uniform start \(t \in \{0,\dots,R-1\}\), and allocates positions \((t + k) \bmod R\)---the exact probability that two runs of lengths \(b_1\) and \(b_2\) intersect is \(P_{\mathrm{cyc}}(R, b_1, b_2) = \frac{b_1 + b_2 - 1}{R}\)."

  - [ ] #bx-blind-repeat-not-security-level {Explanatory/normative passage after Table blind, §5.2}

    > "A probability of \(1/16{,}384\) is still large by cryptographic standards, and we do not present it as a security level: at \(w = 4\) with \(128\) message chains, a single reuse reduces forgery to roughly \(2^{57}\) work for a typical colliding pair, so any collision is treated as key compromise. Beyond the confirmed-recovery exclusion noted above, exploiting a collision requires an adversary to possess \emph{both} \(\sigma(\ell, d_1)\) and \(\sigma(\ell, d_2)\), which does not occur if \(B\)'s storage failed before transmitting an unbroadcast batch. Even so, a blind repeat sits outside verified resumption and must remain inaccessible to automated callers."

## Banded XMSS paper — Instantiation, alternatives and limitations

- [ ] #bx-instantiation-bands {Instantiation of band boundaries for Specie, §6.1}

  > "Fixing \(R_{\mathrm{eol}} = 1{,}024 = 2^{10}\) and \(R_{\mathrm{rec}} = 16{,}384 = 2^{14}\) yields: \(\Bnorm = [0,\; 48{,}127]\) (\(48{,}128\) leaves), \(\Beol = [48{,}128,\; 49{,}151]\) (\(1{,}024\) leaves), \(\Brec = [49{,}152,\; 65{,}535]\) (\(16{,}384\) leaves). Because \(48{,}128 = 47 \times 2^{10}\) and \(49{,}152 = 3 \times 2^{14}\), \(\Beol\) is an aligned height-10 subtree (subtree~47 of~64) and \(\Brec\) is an aligned height-14 subtree (subtree~3 of~4). [...] the Band-3 bitmap \(U\) takes \(16{,}384\text{ bits} = 2{,}048\text{ bytes}\) (\(2\)~KiB) per address."

- [ ] #bx-no-rbf-replacement-fresh-leaf {Explanatory passage, §6.1}

  > "Specie's ledger-level RBF prohibition and floating-change fee ceilings avoid congestion-driven re-signing; on a ledger that permits replacement, each replacement is a new digest consuming a fresh normal-band leaf."

- [ ] #bx-confirmed-window-rejected {Rationale passage "Confirmed-window signing", §6.2}

  > "Let \(m\) be one more than the highest leaf index of \(\mathrm{pk}\) appearing in a transaction buried at least \(\Delta\) blocks, and let the signer refuse any \(\ell \ge m + K\). [...] we do not adopt it for three reasons: 1. It fails under offline resurrection (fault class~4). Suppose \(m_A = m_B = m\) and \(B\) signs at leaf \(m + K\) without that transaction confirming. If \(A\) resurfaces and one of its own pending transactions at \(\ell_A \ge m\) is buried, \(A\)'s window advances to \(\ell_A + 1 + K > m + K\), letting \(A\) sign a different digest at leaf \(m + K\). A static boundary does not move when \(A\)'s transactions confirm. 2. It depends on the ledger view. Safety requires \(m_B \ge m_A\) with no reorganization deeper than \(\Delta\) [...]. 3. It can stall. [...] A second loss before the replacement's first transaction is buried is unsafe in both designs."

- [ ] #bx-band3-subtree-cache-verify {Normative-style passage, §6.3 Evacuation timings}

  > "However, because \(\Brec\) is an aligned height-14 subtree, caching its two immutable public 48-byte upper sibling hashes (\(96\)~bytes per address) in any passive backup or watch-only record lets recovery rebuild only the \(16{,}384\)-leaf disaster subtree [...]. Before allocating or committing any Band-3 leaf, the wallet folds the subtree root with the two cached siblings and verifies equality against \(\mathrm{pk}\), discarding the cache without burning a leaf and falling back to full-tree regeneration on any mismatch."

- [ ] #bx-limitations {Limitations passage, §6.3}

  > "Three limitations remain. First, we do not measure end-to-end STARK proving latency or implement a Poseidon2 stateless fallback circuit, so Table~\ref{tab:compare}'s relative proving costs remain qualitative. Second, the non-overlap guarantee (Proposition~\ref{thm:firstloss}) rests on an unverified human attestation that no unobserved prior recovery occurred, whose operator reliability we have not studied. Third, recovery abandons every address derived from the old seed."

## Design trade-offs — docs/design-tradeoffs.md (§11 Stateful XMSS keys, §12 No RBF)

- [ ] #dt-leaf-reuse-and-exhaustion {Trade-off statement, §11}

  > "Spend authorization uses stateful hash-based signatures (XMSS over WOTS+ leaves). Reusing a leaf compromises the address key, and each static address has a finite lifetime of $2^{16} = 65{,}536$ leaves—coins sent to an exhausted address cannot be spent."

- [ ] #dt-banded-partition-handoff {Design rationale, §11 "Why"}

  > "To address stateful recovery without adding a second in-circuit verifier, wallets enforce **Banded XMSS**: each address is hard-partitioned into `0–48,127` for normal spends (~131 years at one spend per day, consuming one leaf per transaction across up to 32 same-owner inputs), `48,128–49,151` (1,024 leaves) for planned end-of-life sweeps, and `49,152–65,535` (16,384 leaves) exclusively for human-authorized disaster evacuation to a fresh seed. Planned device moves use a retire-before-export handoff protocol that preserves the existing seed."

- [ ] #dt-wallet-design-bind-before-release {Design statement, §11 "Wallet design"}

  > "Before releasing a signature, the signer durably binds its leaf to the exact transaction. A crash or reorg can then be handled by replaying the original payment. The encrypted vault backs up these bindings. A human or an agent can ask the wallet to preview, send, or replay a payment without ever selecting a leaf."

- [ ] #dt-agent-lost-reply-pause {Design statement, §11 "Agent operation"}

  > "A lost reply is an ordinary automation failure. The current API lets an agent pin an approved preview and rebroadcast an identified transaction. If a reply is lost and the agent cannot identify the original payment, it must pause for reconciliation. Submitting a new payment could pay the recipient twice."

- [ ] #dt-residual-boundary-rollback-out-of-scope {Residual boundary, §11}

  > "First-loss evacuation shares no leaf with the lost normal signer (including unbroadcast transactions), conditional on conformance and human attestation that no unobserved prior recovery signatures exist. A second unobserved loss during an evacuation remains probabilistic (`1/16,384` for a single-batch draw), recovery abandons the old addresses, and live cloning or full-disk state rollback of an active signer remains out of scope."

- [ ] #dt-recovery-limit-unpublished-signature {Recovery limit, §11}

  > "A phrase recovers addresses, while the active chain reveals only the signing leaves visible in its history. A backup can authenticate successfully and still omit the last payment. A scan, a forward jump in the leaf counter, and a cooldown reduce exposure, but cannot establish whether an unpublished signature exists. An agent can recognize that uncertainty and pause. It has no additional evidence with which to clear it."

- [ ] #dt-no-rbf-no-cpfp {Trade-off and rationale, §12 No replace-by-fee, no CPFP and non-spendable floating change}

  > "Unconfirmed transactions cannot be fee-bumped, and floating change outputs cannot be spent until confirmed. Under sustained base-fee spikes, a transaction waits within its signed `fee_max` or expires at `expiry_height`. [...] Prohibiting RBF is a direct consequence of XMSS one-time leaf security: signing a second transaction with the same leaf to raise its fee compromises the key. Floating change lets the wallet cap fees cleanly via `fee_max` without re-signing. [...] Wallets must size `fee_max` and `expiry_height` conservatively during congestion. If the transaction expires unconfirmed, the wallet can re-spend its unspent inputs under a fresh leaf once its synced tip reaches `expiry_height + 128`."

## Whitepaper — docs/whitepaper/specie-whitepaper.tex (wallet passages)

- [ ] #wp-banded-xmss-overview {Informative overview, Banded XMSS paragraph}

  > "To resolve the stateful seed-recovery hazard of XMSS without adding a second in-circuit verifier, Specie wallets enforce \emph{Banded XMSS}: each address's $65{,}536$ leaves are hard-partitioned into three disjoint bands---normal spends ($0\text{--}48{,}127$, over 131~years at one spend per day), planned end-of-life sweeps ($48{,}128\text{--}49{,}151$, $1{,}024$ leaves), and human-authorized disaster evacuations ($49{,}152\text{--}65{,}535$, $16{,}384$ leaves). Because a conforming normal signer can never enter the disaster band, seed-phrase evacuation to a fresh wallet after device loss shares no leaf with any unseen or unbroadcast normal signature, while uniform or cyclic random sampling across the $16{,}384$ disaster leaves bounds even a second unobserved loss ($1/16{,}384$ for a single batch). Planned device moves transfer signing authority by durably retiring the original wallet before activating the replacement"

- [ ] #wp-fee-ceiling-expiry-floating-change {Informative passage, fee model}

  > "To handle changing fees in a single signature without burning extra one-time leaves, wallets sign a maximum fee ceiling, an expiry height and a floating change output; the including block computes the exact realized fee and adjusts the change output deterministically. If congestion keeps the transaction unconfirmed through its expiry height, the wallet waits past a reorganization safety margin before re-spending unspent inputs with the next unused leaf."

## Formal model — formal/banded-xmss/ (TLA+ BandedXMSS) — scope and stated invariants

- [ ] #tla-readme-scope {Model scope statement, formal/banded-xmss/README.md}

  > "Finite-state TLA+ specification of the Banded XMSS signer and retire-before-export handoff protocol described in `docs/papers/specie-banded-xmss.tex` (§§2–5). [...] state machine covering three-band leaf partitioning ($N = 6$: B_norm = {0,1}, B_eol = {2}, B_rec = {3,4,5}), three installations {A, B, C}, two digests {d_1, d_2}, split commit-before-emit monotonic signing with pre-broadcast crash and exact replay, unordered Band-3 evacuation across restarts, passive backup export/import, retire-before-export handoffs (with drop, redelivery, and mid-handoff destination loss), and offline resurrection of $A$ after $B$ enters recovery. [...] bounded by $|\mathit{emitted}| \le 4$ and $|\mathit{channel}| \le 2$."

- [ ] #tla-inv-no-leaf-reuse {Invariant NoLeafReuse, BandedXMSS.tla}

  > "NoLeafReuse == \A e1, e2 \in emitted: (e1[1] = e2[1]) => (e1[2] = e2[2])"

- [ ] #tla-inv-single-active-writer {Invariant SingleActiveNormalWriter, BandedXMSS.tla}

  > "SingleActiveNormalWriter == Cardinality({i \in Inst : mode[i] = "active"}) <= 1"

- [ ] #tla-inv-band-disjointness {Invariant BandDisjointness, BandedXMSS.tla}

  > "BandDisjointness == /\ \A i \in Inst: c[i] <= Beta2 /\ \A i \in Inst: \A ell \in Brec: M[i][ell] \in Digests => ell \in U[i] /\ \A e \in emitted: e[1] \in Bmono \/ e[1] \in Brec /\ \A e \in emitted: e[1] \in Brec => \E i \in Inst: M[i][e[1]] = e[2] /\ \A i \in Inst: mode[i] = "active" => \A ell \in Brec: pendingLeaf[i] # ell"

- [ ] #tla-inv-write-ahead-barrier {Invariant WriteAheadBarrier, BandedXMSS.tla}

  > "WriteAheadBarrier == \A e \in emitted: \E i \in Inst: M[i][e[1]] = e[2]"

- [ ] #tla-prop-binding-persistent {Temporal property BindingPersistent, BandedXMSS.tla}

  > "\* Durable M is write-once: Activate/import may merge, never drop or overwrite. BindingPersistent == [][\A i \in Inst, ell \in Leaves: M[i][ell] \in Digests => M'[i][ell] = M[i][ell]]_vars"

- [ ] #tla-inv-monotone-epoch {Invariant MonotoneEpochNoRollback, BandedXMSS.tla}

  > "MonotoneEpochNoRollback == /\ \A i \in Inst: c[i] \in 0..Beta2 /\ \A i \in Inst: epoch[i] \in 0..4 /\ \A i \in Inst: mode[i] = "inactive" => c[i] = 0 /\ \A i \in Inst: mode[i] = "active" => epoch[i] >= 1"

- [ ] #tla-inv-passive-never-promotes {Invariant PassiveBackupNeverPromotes, BandedXMSS.tla}

  > "\* Passive import never grants active (epoch stays 0). Activate and Init set epoch >= 1. PassiveBackupNeverPromotes == \A i \in Inst: mode[i] = "active" => epoch[i] >= 1"

## Formal model — formal/banded-xmss/ (TLA+ BandedXMSS) — modeled actions, guards and mutations

- [ ] #tla-action-sign-monotonic-commit {Modeled action SignMonotonicCommit + EmitSig, BandedXMSS.tla}

  > "SignMonotonicCommit(i, ell, d) == /\ alive[i] /\ mode[i] = "active" /\ pendingLeaf[i] = NoPend /\ ell \in Bmono /\ ell >= c[i] /\ M[i][ell] = None /\ c' = [c EXCEPT ![i] = ell + 1] /\ M' = [M EXCEPT ![i] = [@ EXCEPT ![ell] = d]] /\ pendingLeaf' = [pendingLeaf EXCEPT ![i] = ell] [...]. EmitSig(i) == /\ pendingLeaf[i] # NoPend /\ emitted' = emitted \cup {<<pendingLeaf[i], pendingD[i]>>} [...]"

- [ ] #tla-action-sign-evac {Modeled action SignEvac (atomic commit+emit), BandedXMSS.tla}

  > "\* ----- SignEvac: unordered Band-3 draw, atomic commit+emit ----- SignEvac(i, ell, d) == /\ alive[i] /\ mode[i] = "rec_only" /\ dst[i] /\ pendingLeaf[i] = NoPend /\ ell \in Brec /\ ell \notin U[i] /\ M[i][ell] = None /\ U' = [U EXCEPT ![i] = @ \cup {ell}] /\ M' = [M EXCEPT ![i] = [@ EXCEPT ![ell] = d]] /\ emitted' = emitted \cup {<<ell, d>>} [...]"

- [ ] #tla-action-replay {Modeled action Replay, BandedXMSS.tla}

  > "Replay(i, ell) == /\ alive[i] /\ mode[i] # "retired" /\ M[i][ell] \in Digests /\ emitted' = emitted \cup {<<ell, M[i][ell]>>} [...]"

- [ ] #tla-action-crash {Modeled action Crash — wipe volatile, keep durable D, BandedXMSS.tla}

  > "\* ----- Crash / Restart: wipe volatile, keep durable D ----- Crash(i) == /\ pendingLeaf[i] # NoPend /\ pendingLeaf' = [pendingLeaf EXCEPT ![i] = NoPend] /\ pendingD' = [pendingD EXCEPT ![i] = None] [...] UNCHANGED <<mode, epoch, c, U, M, dst, emitted, ...>>"

- [ ] #tla-action-passive-import {Modeled actions ExportPassiveBackup / ImportPassiveBackup / MergeM, BandedXMSS.tla}

  > "\* ----- Passive backup: union into U and M; never promotes ----- ExportPassiveBackup(i) == /\ alive[i] /\ mode[i] # "inactive" /\ ~backup.has /\ backup' = [has |-> TRUE, U |-> U[i], M |-> M[i]] [...] MergeM(dstM, srcM) == [ell \in Leaves |-> IF dstM[ell] # None THEN dstM[ell] ELSE srcM[ell]] ImportPassiveBackup(i) == /\ alive[i] /\ backup.has /\ mode[i] = "inactive" /\ U' = [U EXCEPT ![i] = @ \cup backup.U] /\ M' = [M EXCEPT ![i] = MergeM(@, backup.M)] /\ mode' = IF MUTANT = "passive-promotes" THEN [mode EXCEPT ![i] = "active"] ELSE mode"

- [ ] #tla-action-handoff-retire-activate {Modeled actions HandoffQuiesceRetire / HandoffActivate, BandedXMSS.tla}

  > "HandoffQuiesceRetire(from, to) == /\ alive[from] /\ from # to /\ prepared[to] /\ mode[from] \in {"active", "rec_only"} /\ pendingLeaf[from] = NoPend /\ LET t == MkT(from, to) IN /\ lastT' = [lastT EXCEPT ![from] = t] /\ IF MUTANT = "emit-before-retire" THEN [...] ELSE /\ mode' = [mode EXCEPT ![from] = "retired"] /\ channel' = channel \cup {t} [...] HandoffActivate(i, t) == /\ t \in channel /\ t.has /\ t.to = i /\ alive[i] /\ prepared[i] /\ t.e > epoch[i] /\ mode[i] = "inactive" /\ mode' = [mode EXCEPT ![i] = t.role] /\ epoch' = [epoch EXCEPT ![i] = t.e] /\ c' = [c EXCEPT ![i] = IF t.c > @ THEN t.c ELSE @] /\ U' = [U EXCEPT ![i] = @ \cup t.U] /\ M' = [M EXCEPT ![i] = MergeM(@, t.M)] [...]"

- [ ] #tla-first-loss-guard {Modeled guard NoPriorRec / EnterFirstRecovery, BandedXMSS.tla}

  > "\* First recovery after loss of A. A may still be active (offline resurrection). \* NoPriorRec encodes the human attestation that no unobserved prior recovery occurred. NoPriorRec == /\ \A i \in Inst: mode[i] # "rec_only" /\ \A i \in Inst: U[i] = {} /\ \A i \in Inst: \A ell \in Brec: M[i][ell] = None EnterFirstRecovery(i) == /\ alive[i] /\ mode[i] = "inactive" /\ (MUTANT = "no-first-loss-guard" \/ NoPriorRec) /\ mode' = [mode EXCEPT ![i] = "rec_only"] [...]"

- [ ] #tla-rollback-mutant-a4 {Modeled mutation RollbackStore (assumption A4), BandedXMSS.tla}

  > "\* Assumption (A4) mutation: active installation rolls back local durable store. RollbackStore(i) == /\ MUTANT = "store-rollback" /\ alive[i] /\ mode[i] = "active" /\ pendingLeaf[i] = NoPend /\ c[i] > 0 /\ c' = [c EXCEPT ![i] = 0] /\ M' = [M EXCEPT ![i] = EmptyM] [...]"

## Formal model — wallet/model/vault_state_model.py (bounded vault/backup/conflict model) stated invariants

- [ ] #vm-model-scope {Model scope docstring, wallet/model/vault_state_model.py}

  > "vault_state_model.py: an executable model of walletd's single-signer backup and conflict state machine (spec §vault, wr:multidevice) and a bounded model checker over it. Modelled: install, passive copy bring-up, lock/unlock, cold boot, pay, vaultimport, conflicting rewrite import, vaultsetlocation, and time. Multi-device enrollment (enroldevice) and peer-replica merging are retired: at most one active ordinary signer holds sole whole-tree ownership [0, 2^H). Knobs re-enable known defects; --selftest checks each knob alone trips its invariant. [...] Exported traces feed walletd_model_replay_test, which replays them through the real entry points."

- [ ] #vm-invariant-knob-map {Invariant names and the defects they detect, vault_state_model.py --selftest}

  > "expect = { "narrow_on_freeze": "I_FROZEN_NO_SELF_CLAIM", "drop_rewrite_record": "I_CLAIMS_RETAINED", "selfclaim_not_persisted": "I_SELFCLAIM_DURABLE", "cursor_not_persisted": "I_CURSOR_MONOTONIC", "passive_copy_promotes": "I_PASSIVE_COPY_NO_SIGN", "freeze_not_persisted": "I_FREEZE_STICKY" }"

- [ ] #vm-i-cursor-monotonic {Invariant I_CURSOR_MONOTONIC as checked in Model.pay}

  > "if self.knobs.cursor_not_persisted: nxt = m.cursor[0] else: highest = max((b[1] for b in m.bindings if b[0] == 0 and 0 <= b[1] < self.K), default=-1); nxt = max(m.cursor[0], highest + 1) [...] prev_leaf = w.last_leaf[w.idx(d)][0]; if nxt <= prev_leaf: self.violations.append(("I_CURSOR_MONOTONIC", f"{d} reused leaf {nxt} <= {prev_leaf}"))"

- [ ] #vm-i-passive-copy-no-sign {Invariant I_PASSIVE_COPY_NO_SIGN, Model.pay and _ensure_sole_owner}

  > "if m.passive_copy: self.violations.append(("I_PASSIVE_COPY_NO_SIGN", f"{d} signed from passive copy")) [...] if m.passive_copy and self.knobs.passive_copy_promotes: claims = frozenset({(d, 0, 0, self.K), (d, 1, 0, self.K)}) [...] self.violations.append(("I_PASSIVE_COPY_NO_SIGN", f"{d} promoted passive copy to whole-tree signer"))"

- [ ] #vm-pay-guards {Modeled pay preconditions, Model.pay}

  > "frz = frozen_branches_of(m.claims, m.frozen_sticky); if 0 in frz: return w, "REFUSED_FROZEN"; if not sole_whole_tree(m.claims, d, self.K): return w, "REFUSED_NO_RANGE" [...] if nxt >= self.K: return w, "REFUSED_EXHAUSTED""

- [ ] #vm-i-freeze-sticky {Invariant I_FREEZE_STICKY, Model.relock_unlock / Model.boot}

  > "was_frozen = bool(frozen_branches_of(prev.claims, prev.frozen_sticky)); sticky = frozenset() if self.knobs.freeze_not_persisted else f.frozen_branches; if was_frozen and not frozen_branches_of(f.local_ranges, sticky): self.violations.append(("I_FREEZE_STICKY", f"{d} lost branch freeze across relock"))" (and "across cold boot")

- [ ] #vm-i-claims-retained {Invariant I_CLAIMS_RETAINED, Model.import_blob / import_rewrite}

  > "if rconf and self.knobs.drop_rewrite_record: merged_c = set(before_c); self.violations.append(("I_CLAIMS_RETAINED", f"{d} dropped conflicting claims on import"))"

- [ ] #vm-i-selfclaim-durable-frozen {Invariants I_SELFCLAIM_DURABLE and I_FROZEN_NO_SELF_CLAIM, Model._ensure_sole_owner}

  > "if frz: if self.knobs.narrow_on_freeze and not m.claims: [...] self.violations.append(("I_FROZEN_NO_SELF_CLAIM", f"{d} self-claimed whole tree over frozen branch")) [...] return w [...] claims = frozenset({(d, 0, 0, self.K), (d, 1, 0, self.K)}) [...] if self.knobs.selfclaim_not_persisted: self.violations.append(("I_SELFCLAIM_DURABLE", f"{d} claimed whole tree without persisting ranges"))"

- [ ] #vm-conflict-definition {Definition of range conflict, functions overlaps/nested/conflicting}

  > "def overlaps(a, b): return a[1] == b[1] and a[2] < b[3] and b[2] < a[3] / def nested(inner, outer): return inner[1] == outer[1] and outer[2] <= inner[2] and inner[3] <= outer[3] and (inner[2], inner[3]) != (outer[2], outer[3]) / def conflicting(a, b): if a[1] != b[1]: return False; if a[0] == b[0]: return overlaps(a, b) and a[2:] != b[2:]; if not overlaps(a, b): return False; return not (nested(a, b) or nested(b, a))"

- [ ] #vm-fresh-install-single {Modeled single-install rule, Model.fresh_install}

  > "if w.folder(d).exists: return w, "EXISTS"; already = any(f.exists for f in w.folders); if already: return replace(w, forbidden_installs=w.forbidden_installs + 1), "REFUSED_INSTALL""

## Formal models — formal/verus/{wallet_kdf,xmss_wots}/ and formal/cbmc/ stated properties

- [ ] #vv-wallet-kdf-tier-scope {Assurance tier and binding scope, formal/verus/wallet_kdf/README.md}

  > "Isolated, zero-trust (`verus --no-cheating`) verified model of `prover/validity/src/wallet_kdf.rs`: wallet/consensus domain-tag separation, HD path anti-aliasing, BIP-350 Bech32m polymod checksum soundness, 48-byte <-> 77-quintet `convertbits` bijection, and full `encode_address` <-> `decode_address` round-trip & injectivity. Tier: Verified model (NOT byte-exact bound). Production `wallet_kdf.rs` uses `String`, `KoalaBear`, `Vec::extend`, and loops without Verus invariants. [...] Caller / enforcement scope: `wallet_kdf.rs` is non-consensus wallet interop code (address & key derivation); bugs here do not break consensus but can burn or strand user funds."

- [ ] #vv-wallet-kdf-tag-disjoint {Proved property 1, formal/verus/wallet_kdf/README.md}

  > "Wallet & consensus domain-tag separation (`lemma_wallet_domain_tags_disjoint_and_canonical`): all 7 wallet tags (`DOM_WSK`..`DOM_VLT`) are canonical `< P`, pairwise distinct, and disjoint from all 7 consensus domain tags."

- [ ] #vv-wallet-kdf-hd-path-injective {Proved property 2, formal/verus/wallet_kdf/README.md}

  > "HD path anti-aliasing (`build_hd_path_word`, `lemma_hd_path_injective`): enforces `account < P`, `address_index < P`, `change <= 1`, proving no two distinct valid HD paths alias modulo `P`."

- [ ] #vv-wallet-kdf-address-roundtrip {Proved properties 4-5, formal/verus/wallet_kdf/README.md}

  > "48-byte <-> 77-quintet `convertbits` bijection [...] proves strict rejection of non-zero trailing pad bits (`(data[76] & 1) != 0`), and proves exact two-sided inverse over all $2^{384}$ payloads. Full address round-trip & injectivity (`encode_address`, `decode_address`, `lemma_encode_address_injective`, `exec_address_roundtrip`): decoding any encoded address recovers the exact `(hrp, owner)` and distinct `(hrp, owner)` pairs never share an address string."

- [ ] #vv-xmss-wots-checksum-codec {Proved properties, formal/verus/xmss_wots/README.md}

  > "Verified model of Specie's post-quantum signature encoding across `prover/validity/src/{digest_w24.rs, wots_w24.rs, xmss_w24.rs, sig.rs, xmss_sig.rs}`. [...] 1. WOTS+ anti-forgery checksum incomparability theorem: for any two distinct 16-limb messages `m1 != m2`, there exists a chain index `i in 0..133` with `digits(m2)[i] < digits(m1)[i]` (so no adversary can forge a signature on `m2` by advancing hash chains from a signature on `m1`). 2. 7,192-byte XMSS wire bijection & injectivity: exact length `7,192`, `leaf_index < 2^16` (no mod-`2^16` aliasing), canonical KoalaBear limbs `< P` across all 4 sections (`sigma`, `wots.kp`, `auth`, `kp_tree`), and lossless round-trip."

- [ ] #cbmc-signing-domain {Proved property, formal/cbmc/README.md row cbmc_signing_domain.cpp}

  > "`cbmc_signing_domain.cpp` | `node/consensus/signing_domain.hpp` (direct `#include`) | `proof_signing_domain`: zero UB/OOB/pointer errors, 16-bit lossless `domain_limbs` anti-replay injectivity over all networks & heights, and `fork_id_at_in` activation boundary determinism"

## Wallet docs — wallet/docs/operator-guide.md

- [ ] #og-leaf-record-before-release {Intended-guarantee passage, operator-guide intro}

  > "Each address has a finite set of one-time signing keys, called leaves. A leaf can authorize one distinct transaction. The wallet chooses the leaf and records the transaction before releasing its signature. An operator's job is to preserve that record and to recognize when a payment's outcome is uncertain."

- [ ] #og-secrets-out-of-agent {Operator instruction, "Before receiving funds" step 1}

  > "Create the wallet on the intended network. Write down the recovery phrase privately. Keep the phrase, wallet passphrase and operator RPC cookie out of agent prompts and logs."

- [ ] #og-backup-location-autosave {Operator instruction, "Before receiving funds" step 2}

  > "In Settings → Backup location, choose a folder that survives loss of this machine. Check Auto-save. For a synced folder, verify from the destination that the encrypted vault arrived. A successful local save can precede the remote upload. Export a copy also produces an encrypted snapshot. A manual copy covers payments up to that export."

- [ ] #og-receive-no-leaf-observer {Operator instruction, "Before receiving funds" step 3}

  > "Use Receive to obtain an address or invoice. Receiving consumes no signing leaves. A watch-only wallet can display the balance on another device. For an agent observing this daemon, enable `--observer-cookie` and provide its `.observer.cookie` through a secret store. Keep the data directory and operator cookie inaccessible to the agent."

- [ ] #og-resend-same-tx {Intended behavior, "Make a payment once"}

  > "After a timeout, open History. Where Resend is offered for the original payment, it rebroadcasts the same transaction. Starting a new payment can pay the recipient twice."

- [ ] #og-delegated-allowance {Intended behavior, "Give an agent a spending limit"}

  > "Start the ordinary single-signer daemon with, for example, `--delegated-payments=5000000,20000000,86400`. This authorizes up to 5,000,000 base units per payment and 20,000,000 over a rolling 24 hours. Both caps include the maximum signed fee. Give the agent its own secret containing `<datadir>/.delegate.cookie`. Its two methods are `send` and `getpaymentstatus`. The operator unlocks the wallet and controls the limits, backups, exact rebroadcasts, handoffs and disaster recovery."

- [ ] #og-payment-id-idempotence {Intended behavior, "Give an agent a spending limit" steps 1-3}

  > "A reservation consumes the allowance before signing. Payments awaiting a reply or confirmation still count. [...] After a timeout, restart or reorg, call `getpaymentstatus` with the original ID. Retry `send` with the same ID and terms to retrieve the existing receipt (`status: recorded`); retrying returns the recorded txid without rebroadcasting, so use `rebroadcast` if the original transaction still needs network delivery. A changed request under a reserved ID returns `PAYMENT_ID_CONFLICT`. On `PAYMENT_ID_HISTORY_INCOMPLETE`, take the original records to the operator. A new ID authorizes another payment."

- [ ] #og-allowance-rotation {Intended behavior, "Give an agent a spending limit"}

  > "Rotate access by restarting the daemon with the allowance enabled and replacing the agent's cookie. Revoke it by omitting the option on restart. A cookie change, a lost reply or a reorg preserves the original charge until its window ends."

- [ ] #og-reorg-mempool-drop {Operator table row: payment disappears after reorg/mempool drop}

  > "An outgoing payment disappears after a reorg or drops from the mempool | Look up the original transaction. It can still confirm while valid. Keep its inputs reserved and use exact replay if eligible. After consensus expiry the wallet can release still-unspent inputs at the synced tip `expiry_height + 128`. Confirm that a replacement is still owed before paying again."

- [ ] #og-vault-missing-write-failed {Operator table row: vault missing or backup write failed}

  > "A configured vault is missing, or a backup write failed | Keep the data directory intact. Reconnect the configured folder or restore its latest authenticated backup to the path walletd reports. Reconcile the original payment before attempting another."

- [ ] #og-device-lost-first {Operator table row: normal signing device lost}

  > "A normal signing device was lost | Preserve the phrase and surviving encrypted backups. A synced scan discovers funds. For a first disaster recovery, prepare a separate wallet with a backed-up fresh seed, verify its receiving address and use the operator terminal for `FIRST` only if no prior or concurrent recovery took place."

- [ ] #og-disaster-interrupted {Operator table row: disaster sweep interrupted}

  > "A disaster sweep was interrupted | An intact recovery installation or a retired recovery handoff can continue with `RESUME`. A passive backup can supply recorded batches for eligible exact replay. If the latest journal was lost, `FIRST` and `RESUME` are refused; check recorded batches first, then confirm `REPEAT` on `--recovery-console` only if you accept the unseen-leaf collision risk of drawing from the remaining disaster band."

- [ ] #og-moving-signer {Operator table row: moving signer to another machine}

  > "You are moving the signer to another machine | Prepare the receiver, verify its destination ID, stage the current snapshot, retire the source and activate the receiver with the retirement result. Keep the source records through successful activation."

## Wallet docs — wallet/docs/file-formats.md — signing-state file inventory

- [ ] #ff-scope-not-interchange {Scope statement, file-formats intro}

  > "These are local C++ wallet files. The wallet specification defines signing and recovery behavior; the byte layouts below describe the current implementation, not a cross-wallet interchange format."

- [ ] #ff-bindings-dat {File definition, bindings.dat row}

  > "`bindings.dat` | `SPCBINDE` | Seed fingerprint, AEAD-sealed journal of payment bindings, frozen paths and observed recovery indices, and seed-keyed MAC."

- [ ] #ff-tree-cursor-file {File definition, XMSS tree cursor row}

  > "XMSS tree cursor | `SPCTREEF` | Seed fingerprint, AEAD-sealed tree state and seed-keyed MAC. The seal binds the address path as associated data."

- [ ] #ff-keychain-highwater-ranges {File definitions, keychain / keys/highwater / keys/ranges.dat rows}

  > "`keychain` | `SPCKEYCH` | Seed fingerprint, owner roots, active indices and seed-keyed MAC. `keys/highwater` | `SPCHWTR1` | Wallet birthday, last scanned height and hash, per-address leaf floors and seed-keyed MAC. `keys/ranges.dat` | `SPCRNGE2` | Network, backup directory selection, range claims and the highest sequence issued or observed for each vault writer, protected by a seed-keyed MAC."

- [ ] #ff-installation-seed-record {File definition, Installation seed record row}

  > "Installation seed record | `SPCINST2` | A length-prefixed identity (network, bootstrap state, installation salt and primary ticket ID), a history-complete flag and sorted pairs of account number and signing ticket ID. A prepared receiver appends its 32-byte placement hash. A reclaimed record appends the range owner's ID so existing signing records remain usable. Reclaim rotates the salt. A retired record retains its placement salt and primary ticket and pins the destination ID and the staged package's SHA-256 digest. The seed-keyed MAC and filename use account zero. Opening an assigned `SPCINST1` record preserves ordinary signing and marks its earlier account history unknown."

- [ ] #ff-device-ticket-recovery-head {File definitions, keys/device.ticket and Recovery installation journal head rows}

  > "`keys/device.ticket` | `SPCDEVC1` | Network, bootstrap or awaiting-handoff role, placement hash, random device ID and seed-keyed MAC. `keys/device_id` is the readable ID identifying the local writer. Recovery installation journal head | `SPCRECHD` | Seed-keyed MAC over the ticket-scoped filename, fixed destination, optional SHA-256 of the encrypted local journal and optional digest of its covered disaster reservations."

- [ ] #ff-handoff-stage-no-authority {File definition, handoff.stage row}

  > "`handoff.stage` | `SPCHNDST` or `SPCHNDRS` | Encrypted account snapshot. The authenticated context includes the seed fingerprint, network, account and both installation IDs. The package carries no activation authority."

- [ ] #ff-marker-frames-v2 {Passage — version-2 marker frames}

  > "Recovery height, applied fence, fresh origin and vault checkpoints use version-2 marker frames. The MAC covers the marker type, the network byte and the payload. On unlock, older unscoped markers cannot establish provenance or authorize a recovery checkpoint."

- [ ] #ff-watch-only-manifest {Passage — Public watch-only manifest}

  > "The public manifest identifies its network and wallet account. Each root in the current layout (version 2) includes a one-byte branch, a little-endian 32-bit address index and a 48-byte owner. Branch 0 receives payments and branch 1 receives change. The active index selects a receiving address. A locked reader checks the scope and the checksum before loading the roots. Unlock the originating wallet to regenerate an older development manifest."

## Wallet docs — wallet/docs/file-formats.md — binding, freeze and recovery record layouts

- [ ] #ff-placement-and-payment-fields {Record layout passage — input placement, payment ID and delegated charge}

  > "Both the local journal and writer snapshots store original input placement alongside each portable replay blob. The low six bits of the placement byte give the number of ledger slots, followed by their little-endian 32-bit indices in transaction input order. A nonzero count must match the number of replay inputs. Zero indicates that placement was unavailable when the binding was made. Reconstructing the original wire requires the recorded slots for every input. A binding without slots can still be replayed from its saved wire. When the high bit is set, two 32-byte SHA-256 digests follow the slots. They identify the caller's payment ID and authorized send parameters. Bit 6 marks a delegated payment and requires the payment ID flag. Two little-endian 64-bit unsigned integers then give the amount charged in base units and the reservation time in Unix seconds. The amount includes the maximum signed fee. [...] These fields commit with the input reservations and travel with the binding in an authenticated backup or handoff."

- [ ] #ff-freeze-encoding-union {Record layout passage — signing freezes}

  > "Both stores encode signing freezes as a 32-bit count followed by branch numbers, then a 32-bit count followed by branch and address-index pairs. Each number is an unsigned little-endian 32-bit integer. Vault import preserves the union of local and imported freezes even when the original conflicting record is absent."

- [ ] #ff-recovery-leaf-bitmap {Record layout passage — recovery-leaf records and pending allocations}

  > "The local binding journal and writer snapshot can end with recovery-leaf records. Each record has a little-endian 32-bit branch, a little-endian 32-bit address index, and a 2,048-byte bitmap. Bit zero of the first byte represents leaf 49,152. A set bit preserves known use on that address. An absent bit or record cannot establish that another installation has never used the leaf. An observation alone carries no replay intent or signing authority. A pending address allocation identifies a branch and address index for discovery. Its leaf field must be zero. A nonzero leaf makes the record ambiguous and causes the snapshot to be refused."

- [ ] #ff-recovery-journal-publication {Procedure — Recovery journal publication}

  > "A recovery installation writes the complete encrypted journal to `bindings.dat.next`. It then durably replaces its per-ticket head in the installation directory before promoting the candidate to `bindings.dat`. A stable per-head lock serializes publication. On restart, the head selects the exact bytes of the committed reservation. A mismatch prevents fresh signing. An authenticated passive import contributes exclusions and replay records without extending verified coverage."

- [ ] #ff-recovery-handoff-package {Passage — recovery handoff package}

  > "A recovery handoff authenticates its distinct package magic, fixed output address and whether the source has begun signing. The receiver can inherit coverage only from the retirement that pins this exact package. Receiving the package again after activation preserves subsequent reservations."

## Wallet docs — wallet/docs/file-formats.md — at-rest sealing, seed identity and vault writers

- [ ] #ff-vault-plaintext-sealed {File definitions, Vault plaintext and sealed container rows}

  > "Vault plaintext | `SPCVLTW3` | Writer checkpoint followed by bindings, pending allocations, leaf-range claims, signing freezes and known recovery leaves. Vault sealed container | `SPCVAUL2` | A 24-byte random nonce and 16-byte scope tag followed by XChaCha20-Poly1305 ciphertext. The entire header is associated data."

- [ ] #ff-journal-tree-seal {At-rest encryption description, file-formats}

  > "The local journal and tree cursor files use the wallet's XChaCha20-Poly1305 seal. They share the `SPCTREEK` key derivation label. Each uses its own eight-byte file magic and 32-byte seed fingerprint as associated data. Tree files append the branch and address index to that data. A fresh 24-byte nonce precedes the ciphertext and authentication tag. The outer seed-keyed MAC lets mnemonic import identify the file before opening the journal. Previous plaintext development journals are refused and preserved."

- [ ] #ff-mac-no-rollback-detection {Explanatory passage — MAC vs rollback}

  > "The first three files carry a 32-byte seed fingerprint as well as a keyed MAC. `keys/highwater` uses the keyed MAC without a separate fingerprint. The loaders reject a wrong magic, bad authentication or malformed records. A MAC cannot distinguish a current file from an older authentic copy; the wallet specification defines the signing and restore obligations across rollback."

- [ ] #ff-seed-enc-roles {File passage — seed.enc payload roles H and R}

  > "A prepared receiver's passphrase-encrypted `seed.enc` payload starts with `H` and contains its canonical recovery phrase. Ordinary wallet unlock refuses this role, including when a backup contains only the sealed file. A disaster recovery wallet uses `R` followed by its canonical phrase. Its installation record holds the 48-byte fixed destination for the seed and an account inventory whose entries identify recovery directory placements. Its recovery ticket binds the network, placement and account. Unlock requires the matching installation record and ticket. This role grants no ordinary leaves."

- [ ] #ff-seed-fp {Definition of seed fingerprint keys/seed.fp}

  > "The separate `keys/seed.fp` used during mnemonic import is SHA-256 of the nine ASCII bytes `SPCSEEDFP` followed by all 64 BIP39 seed bytes. Wallet unlock refreshes the file after authenticating the signing state. Import also checks the authenticated range and binding stores."

- [ ] #ff-writer-checkpoint-sequence {Record layout passage — vault writer checkpoint and sequence}

  > "The vault writer checkpoint contains a length-prefixed device ID, a nonzero 64-bit sequence, a 64-bit last scanned height and its 48-byte block hash. Integers use little-endian encoding. An unknown scan position uses the maximum unsigned height and an all-zero hash. The writer reserves its sequence in `keys/ranges.dat` before publishing a snapshot, so gaps are valid. The records that follow always include the range count, even when it is zero."

- [ ] #ff-writer-stamped-scoped-only {Normative-style passage — accepted vaults and recovery authorization}

  > "Only writer-stamped, scoped vaults are accepted. Recovery authorization requires a newer sequence from another writer and a verified scan checkpoint."

- [ ] #ff-superseded-sequence-limits {Explanatory passage — rollback of all copies}

  > "A receiver can recognize a superseded sequence after a restart if its local record survives. A new receiver has no history for its first observation of a writer. Rolling back all copies of the local record and vault together can likewise erase evidence that a newer snapshot existed."

- [ ] #ff-vault-folder-scope-tag {Passage — per-writer vault files and scope tag}

  > "A selected directory holds `vault-<scope>-<writer>.bin` for each writer. The scope is a MAC derived from the wallet account and network. The writer suffix is the SHA-256 digest of its device identity. Each file uses the sealed vault format above. The wallet leaves other wallets' replicas in place when selecting a folder or replacing the seed. A directory may also contain a live writer's default `vault.bin`. The wallet checks it on selection, save and reload. The container's scope tag is BLAKE2b-128 keyed with the vault key over the container magic, nonce, full seed fingerprint, network byte and little-endian account number. A matching tag selects a candidate whose ciphertext must authenticate before any records are merged. An older unscoped `SPCVAULF` default blocks the operation because its account and network cannot be established."

## Wallet docs — wallet/docs/restore-trust-model.md — second network, copied directories and backup folder

- [ ] #rt-seed-network-reservation {Intended behavior, "Opening a seed on a second network or device"}

  > "On a given OS user account, walletd reserves each seed for its first network, across all wallet directories and wallet accounts. The reservation lives in `~/.specie-wallet-installation`, outside the data directory. `SEED_NETWORK_MISMATCH` means the seed is already registered for another network. Use the original network for that seed and a separately generated seed for the other network."

- [ ] #rt-copied-directory-transfer-required {Intended behavior, "Opening a seed on a second network or device"}

  > "If you copy or move a signing wallet directory without a planned handoff, opening it reports `DEVICE_TRANSFER_REQUIRED` with the new installation ID. The path, filesystem and directory inode identify the local directory, and concurrent multi-device enrollment (`enroldevice`) is not supported in the single-signer launch protocol."

- [ ] #rt-three-paths-handoff-disaster-sole {Intended behavior — RPC flows for handoff, disaster recovery and sole_device reclaim}

  > "If the original signer still functions, move signing authority with a verified planned handoff (`importmnemonic prepare_handoff=true` → `previewhandoff` → `stagehandoff` → `retirehandoff` → `activatehandoff`, described below). If the original signer was lost, evacuate funds to a fresh seed through the disaster-recovery flow (`importmnemonic recovery_destination=<addr>` → `previewrecoverysweep` → `reviewrecoverysweep` → `signrecoverysweep`), importing any passive backup for exact replay of recorded batches and exclusions. If you moved or restored your only signing wallet on a synced node with no foreign grants, lock any wallet processes using the seed and run `importmnemonic` with the original phrase, passphrase and `sole_device=true`. The import scans both branches, saves the signing floors, and starts the post-restore cool-down. Once it succeeds, the new ticket is primary and earlier tickets on this installation are retired. Keep older copies offline. A failed scan leaves the new directory ineligible to sign, and any recorded foreign or partial grants refuse reclaim with `SOLE_DEVICE_CONFLICT`."

- [ ] #rt-installation-check-limits {Stated limitation, "Opening a seed on a second network or device"}

  > "These checks cover one OS user's installation and ordinary directory copies. A separate installation opening only a mnemonic has no record of the first installation's network. Rolling back or cloning the entire OS account, including its installation state, can also remove the evidence used to distinguish copies."

- [ ] #rt-missing-vault-procedure {Intended behavior, "When a wallet's configured backup vault is missing"}

  > "If unlock reports that the configured signing-range vault is missing, keep the wallet data directory intact. Re-importing the same recovery phrase in that directory preserves the device's signing records and retries the same unlock. It still needs the backup file. [...] 3. Retry unlock. The wallet authenticates its backup with a key derived from the seed and merges its signing records with the local records. Overlapping claims keep the affected branches frozen. If every copy of the backup and local state is permanently lost, use the disaster-recovery band to evacuate remaining funds to a fresh seed."

- [ ] #rt-vaultsetlocation {Intended behavior, "Selecting a backup folder"}

  > "Unlock the wallet and use `vaultsetlocation` in Settings. Selecting a custom directory requires the wallet passphrase. The wallet verifies its configured backup and saves its own file before committing the new location in the authenticated local range record."

- [ ] #rt-durable-save-before-send {Intended behavior, "Selecting a backup folder"}

  > "Each writer replaces only its own file. Unlock and signing merge the available files for this wallet. Before sending a newly signed transaction to the node, the wallet requires a durable save of the binding to its configured replica. If the save fails, the inputs remain bound. Restore access to the folder and use exact rebroadcast once the binding has been backed up. A successful save confirms a local write. Your sync client determines when other devices see it."

- [ ] #rt-signing-limits-per-address {Intended behavior, "Signing limits per address"}

  > "Payments use leaves 0–48,127. A sweep to the wallet's change address can also use leaves 48,128–49,151. Leaves 49,152–65,535 are reserved for disaster recovery. Reaching that band stops fresh payment and end-of-life signatures. An existing grant keeps its recorded indices. Its usable leaves depend on the purpose of the transaction."

## Wallet docs — wallet/docs/restore-trust-model.md — spending after a restore and node trust

- [ ] #rt-vault-import-no-clear-restrictions {Intended behavior, "Spending after a restore"}

  > "During phrase recovery, importing an authenticated vault can recover its recorded payments for exact replay. It also keeps their signing leaves reserved. A recent block hash and an unseen writer sequence cannot establish that the backup includes the last payment. Importing it does not clear the restore restrictions."

- [ ] #rt-cli-no-secret-args {Intended behavior, "Spending after a restore"}

  > "Restore from a recovery phrase through `specie-wallet-cli importmnemonic` (the CLI prompts for the phrase and the new passphrase; it never takes those values as arguments) or through the same `importmnemonic` JSON-RPC on `specie-walletd`."

- [ ] #rt-seed-only-restore-node-signals {Trust-model passage — four node-sourced signals}

  > "A wallet restored from its recovery phrase alone, without its binding vault, has lost its local record of which one-time keys it has used (`used.dat`, the bindings and `keys/highwater`). It rebuilds that record by scanning the blocks of the node it is connected to (`ScanRecoveryView`, `recovery_scan.h`). Four signals come from that one node, with no cross-check: Restore fence | `highest_leaf_used(owner)`: the highest on-chain `leaf_index` per owner | The key cursor must move past every consumed leaf; Chain floor | One past the highest confirmed signing leaf seen for the address in this device's ranges | Anti-rollback floor for the leaf cursor; Freshness tip | `tip_height()` and `node_network_synced` | Signing only at the network tip; Quarantine | `has_pending_spend` (the node's mempool) | Catching an orphaned spend still in flight."

- [ ] #rt-lying-node-risk {Trust-model passage — lying node}

  > "A node that lies about the chain, whether through an eclipse or a fork that leaves out the wallet's past spends, makes all four read empty at once. The restored wallet could then sign with a leaf the real chain shows as already used. Reusing a one-time key lets an observer forge a spend, so this can lose funds. The `RECOVERY_SETTLE_BLOCKS` cool-down does not help here: it counts blocks on the node's own reported tip, which a dishonest node can advance at will."

- [ ] #rt-cannot-close-alone {Trust-model passage, "Why the wallet cannot close this on its own"}

  > "Closing it would need full block validation, which a light wallet does not do. Two partial checks do not help: Checking that blocks link by previous hash. A dishonest node can serve correctly linked blocks with the spends removed, and a real alternative fork links correctly too. Lifting the restriction after the cool-down. The cool-down clock belongs to the node. The real defences are an independent source (a second node) or an informed decision by the user."

- [ ] #rt-refuse-pre-restore-coins {Intended behavior, "What the wallet does" items 1-2}

  > "1. It refuses to spend pre-restore coins by default. A coin from before the restore that the vault has not cleared is refused unless the user passes `allow_recovery_risk=true` (`guard_withheld_risk` in `wallet_coins.cpp`). This applies after the cool-down too, so the node's reported tip cannot get around it. 2. It says why. `RECOVERY_WARNING` and the `RECOVERY_RISK_NOT_ARMED` refusal state that the fence, floor, tip and quarantine all trust the node, and ask the user to verify independently before allowing the spend."

- [ ] #rt-own-node-limits {Trust-model passage, "What the wallet does"}

  > "Running your own fully synced node gives you an independently validated active chain. Even that node can lack an unpublished payment or a payment from a discarded fork. Keep the signing journal and authenticated backups when you replace a device."

- [ ] #rt-receiving-node-trust {Trust-model passage, "Receiving"}

  > "What the wallet checks: only that each block the node serves has the hash and height the same node reported (`verify_block_identity`). That shows the node is consistent with itself, not that it is honest. No proof of work, header chain or consensus rule is checked. [...] What limits it: by default the wallet only accepts a node on the local machine, and refuses a remote plaintext endpoint without that flag. [...] Signing is refused while the node is in initial block download, while its headers are ahead of its blocks, or while it has fewer than `min_peers` connections."

## Wallet docs — wallet/docs/restore-trust-model.md — payment IDs and agent credentials

- [ ] #rt-payment-id-before-sign {Intended behavior, "Looking up a payment after a timeout"}

  > "On a single signing wallet, assign a unique `payment_id` before the first `send`. Keep it with the approved recipient, amount, fee, selected coins, invoice salt, and `expected_txid` from the reviewed preview. Reuse the same arguments on every retry. The wallet records the ID and those terms when it reserves the inputs, before signing. Reusing the ID with different terms returns `PAYMENT_ID_CONFLICT`."

- [ ] #rt-payment-status-table {Definition of payment statuses, "Looking up a payment after a timeout"}

  > "`recorded` | The wallet reserved the payment. Network or input-slot evidence is incomplete. `unobserved` | The connected node's current chain and mempool do not show the reserved transaction. `pending` | The connected node reports the transaction in its mempool. `confirming`, `settled` | The wallet observed inclusion. A reorg can change the reported status. `expired`, `replaced` | The wallet observed expiry or a conflicting confirmed spend. Keep the ID with the original transaction."

- [ ] #rt-retry-and-replay-slots {Intended behavior, "Looking up a payment after a timeout"}

  > "For a known ID, retrying `send` retrieves its reservation without submitting another payment. Use `rebroadcast` with the original transaction ID when exact replay is appropriate. If a binding lacks the original input slots, a later coin with the same commitment cannot establish what happened to that payment. The wallet can still report a mempool or chain sighting. To reconstruct the wire it needs the original slots and exactly one reserved leaf for each input owner. Missing slots, a missing or extra owner, or two leaves for one owner make the saved wire the only replay option."

- [ ] #rt-payment-id-history-incomplete {Intended behavior, "Looking up a payment after a timeout"}

  > "A restored wallet can look up IDs present in its authenticated records. If an ID is missing, `PAYMENT_ID_HISTORY_INCOMPLETE` means an older backup may have omitted it. Check the original payment records before deciding what happened. An agent should return this result to its operator. On an intact wallet, `PAYMENT_ID_UNKNOWN` means there is no local reservation for the supplied ID."

- [ ] #rt-observer-credential {Intended behavior, "Giving an agent observation access"}

  > "Start `specie-walletd` with `--observer-cookie` to issue a separate credential at `<datadir>/.observer.cookie`. [...] Keep the wallet directory, the operator's `.cookie`, and the passphrase outside the agent's filesystem access. The RPC permissions apply to the credential the client presents. An observer can call `getinfo`, `getbalance`, `gethistory`, `getpaymentstatus` and `listpending`. Balance, history and status by payment ID require an unlocked wallet. Polling leaves the idle-lock timer alone. A balance or history query can refresh the wallet scan. The daemon returns HTTP 403 for a method outside this list and rejects an entire batch containing one. [...] Each daemon start with the option issues a new cookie."

- [ ] #rt-delegated-allowance-rules {Intended behavior, "Giving an agent a spending allowance"}

  > "A payment uses the recipient amount plus its maximum signed fee. A payment exactly at either cap qualifies. The wallet rejects an excess with `DELEGATED_PAYMENT_LIMIT` or `DELEGATED_WINDOW_LIMIT`. Give the agent the owner-readable `<datadir>/.delegate.cookie` through its own secret store. It authorizes only `send` and `getpaymentstatus`. Only the operator can unlock the wallet, manage backups, hand off a device, quote or perform recovery, rebroadcast, or change the configured caps. The daemon checks every method in a batch before executing any of them."

- [ ] #rt-delegated-reserve-before-sign {Intended behavior, "Giving an agent a spending allowance"}

  > "Persist the payment ID and authorized terms before calling `send`. The signer reserves the charge with the payment ID before signing, including when concurrent calls arrive. A timeout, restart, reorg or lost broadcast reply leaves that debit in its original window. Retrying the same terms under the same ID returns the original transaction ID. An incomplete restored history blocks new identified payments. The window uses whole seconds on the daemon clock. A charge leaves the window when its age reaches the configured duration. A clock behind a recorded charge blocks new delegated payments. [...] Changing credentials or limits keeps the signing wallet's existing reservations."

## Wallet docs — wallet/docs/restore-trust-model.md — planned handoff

- [ ] #rt-handoff-prepare-receiver {Intended behavior, "Preparing the receiving installation for a planned move"}

  > "The CLI prompts the operator for the phrase and a new local passphrase. Keep both out of agent prompts and command arguments. The receiving daemon returns its network, account, `destination_id` and `receiver_request`. Repeating preparation in the same directory for the same account returns the same ID and request. The receiver stays locked across restart, including if its directory is copied."

- [ ] #rt-handoff-preview-verify {Intended behavior, previewhandoff}

  > "Check the returned network, account, destination ID and `receiver_verified`. A value of `true` means the request authenticated under this wallet's seed and matched all three fields. An ID-only preview returns `false`. Anyone with the phrase can produce a request, so the operator's destination check matters. Preview requires the installation to have admitted a signer only for this account and ticket. Closing another signer preserves its entry. An older installation with unknown signing-account history can continue spending but cannot establish coverage for a planned move. The preview checks the current account's signing journal, address floors, payment holds, and cached payment wires. [...] If an older payment has neither its original input slots nor its cached wire, preview requires a synced node to verify that payment has settled. The original remains the signer during review."

- [ ] #rt-handoff-stage-retire-activate {Intended behavior, stagehandoff / retirehandoff / activatehandoff}

  > "The result contains the encrypted snapshot in `blob_hex` and its `transfer_id`. The original keeps one package in `handoff.stage`. To retrieve that exact package after a restart or a later payment, supply the ID as the third argument. With two arguments, the wallet stages its current state. Changed state or a different verified receiver replaces the previous package. Staging leaves the original signer active. After verifying the destination and transfer ID, the operator re-authenticates with `retirehandoff` on the source and delivers the complete result to `activatehandoff` on the prepared receiver. `specie-wallet-cli` prompts for the passphrase without echo for both calls (and for `vaultsetlocation` when targeting a custom directory) and refuses a passphrase on the command line. The source durably retires before returning the activation authority. If delivery is interrupted, repeat the same retirement request to retrieve it. On the receiver, exact redelivery preserves later payments."

## Wallet docs — wallet/docs/restore-trust-model.md — disaster recovery

- [ ] #rt-recovery-quote {Intended behavior, previewrecoverysweep quote}

  > "The wallet rejects destinations it recognizes as its own. The operator still needs to verify control of the independent destination. `inputs` lists the selected coin instances. `remaining_inputs` counts all live instances outside this batch, including `pending_inputs`. A mempool spend against a member of an equal-commitment group holds the whole group. If a node read fails or the quoted tip changes, refresh the scan before using the quote. [...] The ID covers the scanned block hash and height, the proposed expiry, coins and slots, receiving outputs, fee ceiling, and recovery observations and payments for this source. A new block or a change to any of those details requires a fresh review. [...] Rechecking an ID grants no spending authority."

- [ ] #rt-quote-records-observations {Intended behavior, previewrecoverysweep observations}

  > "The quote records newly observed recovery indices. It allocates no new leaf and broadcasts no transaction. A positive `known_recovery_leaves` count is evidence of prior recovery use or reservation for that source. A zero count leaves first use unverified. An ordinary backup can carry a known freeze even when it contains only one side of the conflicting payment history. Import retains that freeze."

- [ ] #rt-recovery-destination-check {Intended behavior, "Opening a replacement wallet for disaster recovery"}

  > "Before recording the destination, the wallet checks both address branches of account 0, the requested account and every account in the installation record. It probes at least the first four indices on each branch and continues discovery past touched addresses. Spent payments and immature rewards count. A phrase cannot identify every unused address the operator might have derived outside those accounts or beyond the scan gap. Verify the destination on an independent receiving wallet. The installation fixes the destination for all accounts of the seed. [...] Copying that directory does not transfer its authority. The recovery wallet can display its current address. It refuses to issue receiving addresses or invoices, export a vault writer snapshot, or make an ordinary payment or end-of-life sweep."

- [ ] #rt-recovery-vaultimport {Intended behavior, disaster recovery vaultimport}

  > "Use `vaultimport` to add records from an authenticated passive backup. It can supply an eligible exact replay or identify previously reserved leaves. A new reservation requires a separate terminal confirmation."

- [ ] #rt-recovery-console-first-repeat {Intended behavior, "Confirming a recovery review on the operator terminal"}

  > "Choose `FIRST` only if you know this seed has had no previous or concurrent recovery. A quiet chain and a zero count cannot establish that history. Choose `REPEAT` in the review if an earlier recovery may have been interrupted. It acknowledges a potentially missing reservation. When `account_recovery_observed` is true, the review requires that answer even if this source's count is zero. On `signrecoverysweep`, `FIRST` and `RESUME` are refused without verified local journal coverage; fresh signing requires explicit `REPEAT` confirmation on `--recovery-console` and durably retains blind-repeat status across later batches, restarts, and handoff checks. Any other answer cancels. The wallet also cancels on lock or after 90 seconds. After confirmation it checks the quote again. A changed batch requires a new review. A successful response [...] creates no reusable approval, leaf reservation or payment."

- [ ] #rt-sign-recovery-sweep {Intended behavior, "Signing a recovery sweep"}

  > "For later batches, `RESUME` requires this installation's intact signing journal or a destination-bound handoff from a recovery installation that has retired. [...] A new batch reserves one leaf per input address and records its original transaction and slots before signing. Keep the returned transaction ID. `broadcast` means the node acknowledged submission. `recorded` means the reservation exists and delivery still needs checking. Retrying the same source, destination and quote ID returns that receipt."

- [ ] #rt-recovery-journal-unverified-blind-repeat {Intended behavior, "Signing a recovery sweep" failure modes}

  > "If the local recovery journal itself is missing or unusable, the wallet refuses all fresh signing with `RECOVERY_JOURNAL_UNVERIFIED` and permits only exact replay of recorded batches. If a usable recovery-only installation has prior disaster-recovery evidence without matching local coverage (for example after an earlier recovery device died mid-sweep), the wallet refuses `FIRST` and `RESUME` with `RECOVERY_BLIND_REPEAT_REQUIRED`. [...] the signer excludes every known on-chain, mempool, and backup disaster leaf, draws uniformly from the remaining disaster band, records the new reservation before signing, and durably preserves blind-repeat status so later batches also require `REPEAT` and verified recovery handoff stays refused. Restoring both the operating system's installation record and the wallet directory from an old snapshot also loses that evidence. Treat that situation as an interrupted recovery."

- [ ] #rt-recovery-handoff {Intended behavior, recovery planned move}

  > "For a planned move, prepare a receiver, stage the recovery handoff and retire the source before activating the receiver. Check the pinned sweep destination in `previewhandoff`. The receiver retains that destination and recovery-only role. Unlock a handoff receiver before exact replay so it can authenticate its role. As with ordinary handoff, the transfer must cover the seed's admitted signing accounts."

- [ ] #rt-recovery-observations-retained {Intended behavior, "Reading recovery observations"}

  > "The `rescan` result includes `observed_recovery_leaves`, the number of distinct recovery-band indices found on this wallet's addresses in the scanned chain and mempool. The signing journal retains earlier observations when a later scan returns zero. Encrypted vault exports include these reservations, and import takes the union with local observations. An observed index can rule out a future leaf choice. Only a complete payment binding can support exact replay."

## Agent operations — docs/agent-operations.md

- [ ] #ao-core-boundary-secrets {Intended guarantee, "Core boundary"}

  > "Keep every secret and every irreversible recovery decision with the human operator: Never put a recovery phrase, wallet passphrase, operator wallet `.cookie`, or node `.cookie` into agent prompts, command-line arguments, tool logs, or agent-readable directories. Never grant an agent filesystem access to a wallet data directory (`seed.enc`, `bindings.dat`, `keys/`, `.cookie`) or its configured backup folder. Keep irreversible actions human-only: wallet unlock, backup location changes, planned handoff (`stagehandoff`, `retirehandoff`, `activatehandoff`), disaster recovery (`FIRST` / `RESUME` / `REPEAT` on `--recovery-console`), resolving Bitcoin-anchor conflicts (`clearanchoralert`), and overriding `PAYMENT_ID_HISTORY_INCOMPLETE`."

- [ ] #ao-role-cookies {Intended guarantee, "Wallet (specie-walletd)"}

  > "`specie-walletd` runs as a single-signer installation and issues two separate, method-whitelisted role cookies on loopback (`127.0.0.1`). Both rotate on every daemon restart and are checked on every request, including every element of a JSON-RPC batch."

- [ ] #ao-observer-cannot-sign {Intended guarantee, "Read-only observation"}

  > "Allowed methods: `getinfo`, `getbalance`, `gethistory`, `getpaymentstatus`, `listpending`. An observer cannot sign, unlock, change backup locations, or export vault snapshots."

- [ ] #ao-delegated-charged-before-release {Intended guarantee, "Capped spending"}

  > "This writes `<datadir>/.delegate.cookie`, restricted to `send` and `getpaymentstatus`. Both caps include the recipient amount plus the maximum signed fee, and are charged durably under the signer lock before any signature is released."

- [ ] #ao-retry-no-resign {Intended guarantee, agent payment loop step 4}

  > "Retrying `send` with the exact same `payment_id` and terms returns the recorded receipt (`status: recorded`) without signing again and without rebroadcasting. If the transaction still needs network delivery, escalate to the operator for `rebroadcast`."

- [ ] #ao-payment-loop-persist-id-expected-txid {Intended guarantee, agent payment loop steps 1–3}

  > "1. Persist a unique `payment_id` (1–128 bytes) together with recipient, integer amount, and any invoice salt before calling `send`. If the operator approved a `buildtx` preview, pass its `txidPreview` as `expected_txid`. 2. Submit `send` with that `payment_id` and save the returned transaction ID. 3. On timeout, disconnect, restart, or reorg, call `getpaymentstatus <payment_id>` before doing anything else. Do not invent a new `payment_id` for the same order—a new ID authorizes a second payment."

- [ ] #ao-error-table-conflict-history-incomplete {Intended guarantee, agent error-handling table}

  > "`DELEGATED_PAYMENT_LIMIT` / `DELEGATED_WINDOW_LIMIT` | Per-payment or rolling-window cap reached (pending and unconfirmed reservations still count). | Stop; report cap reached to operator. `PAYMENT_ID_CONFLICT` | The `payment_id` is already bound to different terms. | Stop; inspect local order records and do not retry with mutated parameters. `PAYMENT_ID_HISTORY_INCOMPLETE` | Wallet was restored without complete payment-ID history; an older backup may have omitted this ID. | Stop and escalate to operator with original order records. `RECOVERY_ONLY` / `DEVICE_TRANSFER_REQUIRED` / `HANDOFF_*` | Wallet installation is in recovery, copy-refused, or handoff state. | Stop and escalate to operator."

- [ ] #ao-delegated-rotate-revoke-charges-persist {Intended guarantee, delegated access rotation}

  > "Rotate delegated access by restarting `specie-walletd` with `--delegated-payments=...` and replacing the agent's secret copy. Revoke it by omitting `--delegated-payments` on restart. Existing reservations remain charged until their rolling window expires."

## Security properties — docs/security/SECURITY-PROPERTIES.md (wallet-relevant sections)

- [ ] #sp-signing-domain-leaf-accounting {Security property, "Transaction signing domains"}

  > "Under signature unforgeability and the transaction-hash binding assumptions, a signature for one configured `(network_id, fork_id)` pair does not authorize the transaction under a different pair. This does not prevent replay by a chain that deliberately adopts the same pair. Domain changes do not select the canonical chain or establish finality. Wallet leaf-use accounting must span every domain sharing an XMSS owner: signing a changed-domain digest requires a fresh leaf."

- [ ] #sp-derivation-tag-separation {Security argument, "Wallet derivation separation and bridge nonce" para 1}

  > "Wallet tag Words have a first limb at least `0x424E4345`; leaf and index data Words start below `2^16`. The address path Word is the exception: at path `(0,0,0)` it equals `dw(DOM_DRV)`. That equality names the address-seed derivation itself. The wallet rule forbids an additional `h2(master, dw(t))` tag derivation, which would make the exception an alias if `t = DOM_DRV`. Other tag derivations use the address seed as their first input, or the second BIP39 seed half for the vault key. This is a statement about exact hash preimages, subject to the hash's ordinary binding assumption."

- [ ] #sp-bridge-nonce-leaf {Security argument, "Wallet derivation separation and bridge nonce" para 2}

  > "Version-2 lock transactions publish both `dest` and `nonce`; the nonce supplies no destination confidentiality. The wallet derives it from the first input's address seed and leaf, so separate leaves of one address do not intentionally reuse a nonce. Specie consensus does not enforce nonce uniqueness. A spend layer whose mint anti-replay key is based on the lock's `(amount, mint_commitment)` pair must specify how it handles distinct locks with the same pair; the current wallet derivation prevents a conforming signer from creating that duplicate through ordinary leaf reuse."

- [ ] #sp-sk-seed-independence {Security argument, "Wallet derivation separation" para 3}

  > "The secret `sk_seed`, the public `kp_tree` (hence every leaf's `kp_seed`), the output and recipient salts and the vault key all descend from one `base` (or, for the vault key, the second seed half) under distinct domain tags. Modelling `h2` as a random oracle, equivalently a PRF keyed by `base`, distinct domain inputs yield independent outputs, so the public randomizer and the public salts give no advantage in predicting `sk_seed`; sharing `base` does not weaken the secret. `kp_seed` differs per address because `address_seed` does, preserving the multi-target separation of the WOTS+ security argument. The BIP39 step is the only lossy reduction in the derivation [...]"

- [ ] #sp-vault-key-seed-fp-pairings {Security argument — vault key and seed.fp pairings}

  > "The vault key `h2(field(bip39[32:64]), dw(DOM_VLT))` keys `h2` on the second seed half as a first argument; its other uses are as `master`'s second argument and in the unsealed local seed fingerprint `keys/seed.fp` (`h2(field(bip39[0:48]), field(bip39[48:64] || 0^31 || 0x5D))`, used by `walletd` for same-seed re-import detection). All three pairings have distinct inputs (a collision between `vault_key` and `master` or `seed.fp` requires matching structured constants, negligible for a PBKDF2 output). The first half would have been strictly worse: it already keys `h2` as `master`'s first argument."

- [ ] #sp-restore-fence-needed {Security argument — seed-only restore}

  > "The mnemonic and complete owner history recover funds because creating transactions publish each coin's opening. They do not prove that an apparently unspent one-time leaf never signed: an unconfirmed, orphaned or expired transaction can leave no active-chain trace. The durable binding record supplies that fact; losing a draft known never to have been released is different from losing a binding for a signature that might still circulate. Seed-only restoration therefore requires the wallet's restore fence before any new signature."

## Spec companion — docs/spec/SPEC-COMPANION.md

- [ ] #sc-one-time-leaves {Rationale passage, §5 One-time WOTS+ leaves under XMSS para 1}

  > "An address is the root of a height-16 XMSS tree authorizing `2¹⁶ = 65,536` spends, one WOTS+ leaf each (`def:wots`). Each leaf is strictly one-time: signing two distinct messages under the same leaf exposes chain preimages, and because the authentication path is published in the signature, a compromised leaf renders every remaining coin at that address forgeable."

- [ ] #sc-wallet-obligation-leaf-reuse {Rationale passage, §5 para 2}

  > "Consensus enforces one spend per coin, not leaf selection. Preventing leaf reuse is a wallet obligation (`wr:onetime`): persist a monotonic next-unused-leaf cursor, advance it durably before releasing a signature, partition leaf ranges across devices, and fence on restore. Two consensus properties support this discipline: the leaf index `ℓ` is carried in the clear for auditability, and signing is deterministic in `(ℓ, digest(tx))`, so re-broadcasting an unconfirmed transaction reproduces the identical signature without consuming another leaf."

- [ ] #sc-kp-tree-wallet-convention {Rationale passage, §5 para 3}

  > "Recovering a WOTS+ leaf alone does not authorize a spend; the authentication path must reconstruct the coin's owner root. Deterministic derivation of `kp_tree` from the address seed is a wallet convention, not enforced by consensus."

- [ ] #sc-duplicate-commitment-griefing {Rationale passage, §6 Explicit placement}

  > "Creating a commitment equal to an existing live commitment is valid as long as it is placed at a distinct empty slot. This prevents mempool freeze griefing: an attacker who observes a pending transaction's public change commitment `C` and front-runs a coin with the same `C` cannot invalidate the victim's transaction, which simply lands at another empty slot. The attacker's duplicate coin is bound to the victim's owner root and can be ignored or spent using a separate leaf."

- [ ] #sc-expiry-settle-window {Rationale passage, §7 Transactions: expiry}

  > "`expiry_height` (`def:txexpiry`) is the last block height that can include the signed transaction. While the active tip is at or above that height, the transaction cannot confirm in the next block. A reorg can lower the tip and make the transaction eligible again. The wallet therefore waits until its synced active tip reaches `expiry_height + 128` before releasing unspent inputs for a new transaction under a fresh XMSS leaf (`wr:bind`). The original leaf stays bound."

- [ ] #sc-wallet-exact-conservation-floor {Rationale passage, §FLOOR / fee — wallet selection obligation}

  > "Wallets must select inputs and outputs satisfying the exact conservation equality and output floor; leftover value cannot be silently dumped into fees (`rule:validtx`, `rule:coinbase`)."

- [ ] #sc-coinbase-first-spendable {Rationale passage, §6 coinbase maturity ring}

  > "Coinbase maturity uses a fixed depth-7 ring tree `Q` (`128` slots, `def:ring`) rather than storing a creation height inside every leaf of `S`. [...] A coinbase created at height `h` pops from slot `h mod 128` into `S` during block `h + 128`; because transactions validate against the parent state root (`rule:indep`), it is first spendable at height `h + 129`."

- [ ] #sc-input-cap-floating-change-digest {Rationale passage, §7 input cap and floating change}

  > "Transactions carry at most `MAX_INPUTS = 32` inputs and `MAX_OUTPUTS = 32` outputs. [...] intra-block spend chaining is prohibited (`rule:indep`), so deeper consolidation proceeds across blocks. The signed digest folds only the real inputs and outputs (`def:digest`), omitting the last output's amount so floating change absorbs base-fee changes up to `fee_max` without re-signing."

- [ ] #sc-bridgelock-change-floor-min-lock {Rationale passage, §7 bridge-lock change and minimum lock}

  > "Every version-2 bridge lock carries a single floating change output (`n_out = 1`) that must satisfy `change ≥ FLOOR` (`def:bridgelock`, `rule:validtx`). Its lock amount must satisfy `MIN_LOCK_AMOUNT ≤ a_lock ≤ A_max`, where `MIN_LOCK_AMOUNT = 21,084` units is the smallest gross amount whose net minted coin after the terminal 40 bps release fee still meets `FLOOR`"

## Component READMEs — top-level README.md

- [ ] #rm-walletd-seed-encrypted-demo-seed {Intended behavior, top-level README "Creating a wallet"}

  > "A wallet is created by the wallet daemon, `specie-walletd` (built by default with the node). The daemon serves a JSON-RPC interface over cookie-authenticated HTTP and stores the seed encrypted under a passphrase. Start it with a chain, a data directory and `--await-setup`, which boots it with no wallet so one can be created or restored over RPC. Without the flag, regtest boots an unlocked wallet from the compiled-in public demo seed, and testnet or mainnet refuse to start."

- [ ] #rm-cli-no-secret-args-backup-vault {Intended behavior, top-level README "Creating a wallet"}

  > "In a second terminal, create the wallet with `specie-wallet-cli`. It reads the cookie from `--datadir` (default `~/.specie-walletd`) and prompts for the passphrase; it never takes a passphrase or mnemonic on the command line. [...] Write the recovery phrase down when it is shown. It recovers the addresses. Back up the encrypted vault as well to preserve the record of prior signatures. The daemon stores the encrypted seed in `<datadir>/seed.enc`. [...] Restarting the daemon locks the wallet."

- [ ] #rm-walletd-cookie-loopback {Intended behavior, top-level README.md "Creating a wallet" — operator cookie location and loopback listener}

  > "The daemon writes its RPC cookie to `<datadir>/.cookie` and listens on `127.0.0.1:18645`; `--chain` accepts `mainnet`, `testnet` or `regtest`."

## Component READMEs — wallet/core/README.md

- [ ] #wc-storage-at-rest-components {Component description, wallet/core/README.md Components table}

  > "Storage | `atomic_file`, `at_rest`, `wallet_mac`, `secure_wipe` | Crash-safe file writes, passphrase encryption (Argon2id, XChaCha20-Poly1305), keyed integrity of safety-critical files"

- [ ] #wc-mock-not-consensus-valid {Component description, wallet/core/README.md "Build and test"}

  > "Standalone, the cryptographic ABI is served by a deterministic mock (`mock/mock_abi.cpp`), so the unit tests run without the native signer. The mock is not consensus-valid. In the full build the node's native signer and hash implementation back the same ABI."

- [ ] #wc-never-sign-leaf-twice {Design statement, wallet/core/README.md "Never signing a leaf twice"}

  > "The rule is that no signature leaves the library before the use of its leaf is durable. `XmssTree::sign_at` signs in memory, then durably writes the advanced cursor and the bind-once record (the leaf and the digest it signed), and only then returns the signature. A crash in between loses both the signature and the cursor advance, so after a restart the leaf is still unused. The worst case is a wasted leaf, never a reused one."

- [ ] #wc-startup-next-leaf {Design statement, wallet/core/README.md "Never signing a leaf twice"}

  > "On startup the next leaf is the highest of three values: the tree's cursor, the keyed high-water mark, and the highest bound leaf plus one. A stale or rolled-back tree file therefore cannot offer a leaf that was already used, and a corrupt high-water file is treated as tampering, not as missing."

- [ ] #wc-consts-mirror-conformance {Component description, wallet/core/README.md Components table — Constants}

  > "Constants | `consts.h` | Mirrors `conformance/consensus_constants.json`; `consts_test` checks that they match"

- [ ] #wc-component-roles-signing-recovery {Component description, wallet/core/README.md Components table — One-time signing and Recovery}

  > "One-time signing | `xmss_tree`, `leaf_cursor`, `binding`, `delegated_budget`, `highwater`, `vault` | Leaf allocation, the bind-once signer (below), durable delegated spending caps, and authenticated passive backups [...] Recovery | `recovery`, `recovery_scan`, `recovery_journal`, `recovery_leaves`, `recovery_sign` | Chain-body discovery, disaster-band leaf reservations, exact replay and operator-confirmed recovery sweeps"

- [ ] #wc-readme-cli-prompts-secrets {Intended behavior, wallet/core/README.md "Tests"}

  > "The daemon's JSON-RPC is driven from a shell by `specie-wallet-cli` (built with walletd): `specie-wallet-cli help` lists methods; passphrases and mnemonics are prompted and are refused as command-line arguments."

## Component READMEs — wallet/ui/README.md

- [ ] #ui-no-protocol-logic {Design statement, wallet/ui/README.md}

  > "The desktop wallet: a React and Vite frontend in a Tauri shell, over the local JSON-RPC of `specie-walletd`. The UI contains no protocol logic. It displays what the daemon returns, and every signing and value decision is made in the daemon. [...] `tauri` | Running in the desktop shell | The real `specie-walletd`, through the Rust `walletd_rpc` command in `src-tauri/` with cookie authentication. It never falls back to the fixture. [...] `none` | A production web build | Fails to start, so a build can never present a fake wallet"

- [ ] #ui-backends-http-dev-env-cookie {Design statement, wallet/ui/README.md "Backends"}

  > "`http` | `VITE_WALLETD_HTTP` is set outside Tauri | The real daemon through a same-origin proxy, for browser end-to-end tests. `dev` | The Vite development server | The in-process fixture. [...] `VITE_WALLETD_ENDPOINT` (default `127.0.0.1:18645`) and `VITE_WALLETD_COOKIE` configure the daemon connection. [...] Automated agent credentials (`--observer-cookie` and `--delegated-payments`) are configured on `specie-walletd` rather than in the desktop UI"

## Code-level design comments the wallet treats as contracts — signer ABI and consensus headers

- [ ] #abi-sig-sign-stateless-leaf0-comment {ABI doc comment, wallet/core/include/specie/wallet/specie_wallet.h — specie_sig_sign}

  > "// Stateless signing at leaf 0; safe for one spend per address (out_sig NULL sizes it). int32_t specie_sig_sign(const uint8_t seed[48], const uint8_t msg[48], uint8_t* out_sig, size_t* out_sig_len);"

- [ ] #abi-xmss-sign-persist-before-release-comment {ABI doc comment, specie_wallet.h — specie_xmss_sign / state_save}

  > "// Persist specie_xmss_state_save output BEFORE releasing the signature; otherwise a crash lets the same leaf sign a second message, which forfeits every coin at the address. // Signs msg at the handle's next leaf and advances the cursor. [...] // Returns the next leaf index to be consumed, or a negative error. int64_t specie_xmss_cursor(...); // Advances the cursor forward only, never backward. int32_t specie_xmss_skip_to(...); // Marks every leaf consumed without signing. Repeating exhaustion is safe. int32_t specie_xmss_exhaust(...); // Serializes the handle state, including the cursor, for durable storage."

- [ ] #abi-shim-not-consensus-verify {Implementation note, node/src/ledger/wallet_abi_shim.cpp header}

  > "Native C++ implementation of the Specie wallet crypto C ABI (specie/wallet/specie_wallet.h). It is the signer used by the wallet, fixture generators and Python functional tests. No crypto is implemented here: each function delegates to a vendored, byte-identical port (Poseidon2 hash/commit, the wallet seed KDF, XMSS keygen/sign, WOTS+ verify). [...] Consensus verification is VerifyTxSig in ledger/sig_scheme.h, not this file. Return codes: 1 ok, 0 invalid request, negative error."

- [ ] #xmss-w24-per-leaf-derivation-comment {Design comment, node/consensus/xmss_w24.hpp header}

  > "Leaves are bare WOTS (wots.hpp); this file adds only the tree. Each leaf gets its own WOTS kp_seed (wots_kp_for_leaf) for domain separation. Includes the 7192-byte wire codec, verify_wire (the consensus check, run on the hot path), sign_wire, and a stateful BDS signer (Bds). per-leaf wots kp: first KP limbs of h2([kp_tree(4), 0...], [leaf, 0...]); wots sk: sk[i] = h2(sk_seed, [leaf, i, 0...]); tree node: h2(h2(left, right), [DOM_TREE, height, index, kp_tree(4), 0...])"

- [ ] #wots-wallet-frozen-derivation-comment {Design comment, node/consensus/wots_wallet.hpp header}

  > "Wallet key derivation for one-time WOTS+ keys (not consensus), the recovery standard. The verifier only sees the owner (the address) and the public kp_seed; how a wallet derives them from a BIP39 seed is an interoperability convention pinned by the wallet conformance vectors. Every wallet restoring the same seed must reproduce the same keys, so the map is frozen. [...] BIP39 seed (+ account, change, index) --DOM_DRV--> address_seed (48 bytes, a canonical Word); address_seed --DOM_WSK/DOM_WKP--> (sk_seed, kp_tree) --> owner root. Per-leaf WOTS parameters come from specie_xmss::wots_kp_for_leaf, not from this derivation."

- [ ] #signing-domain-header-comment {Design comment, node/consensus/signing_domain.hpp header}

  > "Signing domain: the (network_id, fork_id) pair a transaction signature is bound to. This header is consensus authority and must agree with the Rust validity crate's signing domain; boundary tests on both sides pin the designated ids, launch schedules, signing limbs and activation. The pair is designated, never derived from a genesis hash, and an identifier is never reused. The fork schedule is compile-time because changing fork_id changes the signing preimage. The fork is read at the authenticated inclusion height, never the tip, so a reorg cannot change the verdict on a signed transaction."

## Code-level design comments — wallet core headers and sources (BIP39, at-rest sealing, transaction building and sweeps)

- [ ] #bip39-header-nfkd-comment {Design comment, wallet/core/include/specie/wallet/bip39.h header}

  > "BIP39 mnemonic <-> entropy <-> seed conversion. The mnemonic is the human-facing backup secret; the 64-byte seed (the key manager's master) is derived from it with PBKDF2-HMAC-SHA512 (2048 iterations). Only the English wordlist (ASCII) is supported, so NFKD normalization is the identity."

- [ ] #bip39-cpp-nfkd-wipe-comment {Design comment, wallet/core/src/bip39.cpp header (contrast #bip39-header-nfkd-comment)}

  > "// BIP39 mnemonic support: entropy to words, words to entropy, validation and seed derivation. // Mnemonics are checksummed against SHA-256 of the entropy and mapped through the 2048-word list. // bip39_to_seed NFKD-normalizes the phrase and passphrase, then runs PBKDF2-HMAC-SHA512 with 2048 rounds, so the same visible text yields the same seed on every platform. Intermediate secret copies are wiped before return."

- [ ] #at-rest-header-kdf-params-in-blob-comment {Design comment, wallet/core/include/specie/wallet/at_rest.h header (restated in src/at_rest.cpp)}

  > "// Passphrase-based authenticated encryption for the wallet's at-rest secrets. // Argon2id (libsodium) derives a 32-byte key from the passphrase and a random salt; the secret is sealed with XChaCha20-Poly1305 under a random 24-byte nonce. // The blob is self-describing: MAGIC | VER | opslimit | memlimit | salt | nonce | ciphertext+tag. // The whole header is authenticated as additional data, so tampering (including a KDF downgrade) is detected. KDF cost parameters live in the blob, so tuning stays backward-decryptable. // The cryptography is libsodium's; this file owns only framing and file lifecycle."

- [ ] #at-rest-open-nullopt-comment {API contract comments, at_rest.h — seal/open/write/read}

  > "// Seals plaintext under the passphrase into a self-describing blob; throws only on libsodium failure. [...] // Opens a sealed blob; nullopt on wrong passphrase, tamper, truncation or bad header. [...] // Seals the secret and durably writes the blob to path; throws on IO or crypto error. [...] // Reads and opens the file; nullopt if missing, wrong passphrase or tampered."

- [ ] #tx-builder-no-fee-bump-comment {Design comment, wallet/core/include/specie/wallet/tx_builder.h header}

  > "Assembles an unsigned Tx from spendable coins: at most MAX_INPUTS inputs, two outputs, a size-based fee at or above the fee floor, and a required self-change last output at or above FLOOR. The node recomputes (floats) the last output, so the recipient is always a fixed non-last output and a sub-FLOOR remainder is an error, never folded into the fee. Selection is greedy largest-first; there is no fee bump, because re-signing a one-time key would be unsafe."

- [ ] #sweep-one-shot-comment {Design comment, wallet/core/include/specie/wallet/sweep.h header}

  > "One-shot sweep selection for a planted or reused owner. A reused owner may rest several coins, but its one-time key signs exactly once, so the only safe multi-coin spend is a single transaction taking a subset of them together. A signed but unbuildable sweep would burn the owner's only message and strand every input, so the selection is a pure, heavily tested function."

- [ ] #tx-sign-allow-reserve-comment {Design comment, wallet/core/include/specie/wallet/tx_sign.h — sign_tx}

  > "// Signs each input over dig(tx) through the bind-once signer; throws on unknown owner or null signer. [...] // allow_reserve is true only for a sweep, which may consume the tree's reserve leaves; // ordinary sends are refused there to avoid exhausting the address."

## Code-level design comments — desktop shell, development proxy and CLI (loopback endpoints, keychain, redaction)

- [ ] #tauri-shell-cookie-endpoint-webview-comment {Design comment, wallet/ui/src-tauri/src/main.rs header}

  > "// The UI is transport-blind: its Tauri transport invokes the walletd_rpc command, which proxies a JSON-RPC call to the local specie-walletd over cookie-authenticated HTTP. The cookie stays on the Rust side and never reaches the webview. // The walletd endpoint and cookie path come from the launch environment, are validated at startup, and are held in managed state; the webview cannot supply them. Biometric unlock reads the passphrase from the OS keychain and passes it to walletd without exposing it to the webview."

- [ ] #tauri-endpoint-loopback-check-comment {Design comments, wallet/ui/src-tauri/src/main.rs — endpoint_host / endpoint_is_loopback}

  > "/// Extracts the host from host:port, [v6]:port or a bare host, returning lookalikes whole. [...] /// True only if the endpoint host is exactly 127.0.0.1, ::1 or localhost."

- [ ] #tauri-cookie-path-suffix-comment {Design comment, wallet/ui/src-tauri/src/main.rs — cookie_path_ok}

  > "/// Accepts only paths ending in .cookie, so arbitrary files cannot be read as credentials."

- [ ] #tauri-secret-methods-sync-comment {Design comments, wallet/ui/src-tauri/src/main.rs — is_secret_method}

  > "/// True for methods whose params or response carry a passphrase or mnemonic. [...] // Keep in sync with the SECRET_METHODS set in the TypeScript transport, which redacts the same methods on the webview side. [...] \"walletunlock\" | \"createwallet\" | \"importmnemonic\" | \"exportmnemonic\" | \"vaultsetlocation\" | \"retirehandoff\" | \"activatehandoff\" | \"generatemnemonic\" | \"walletpassphrasechange\""

- [ ] #tauri-keychain-presence-acl-comment {Design comment, wallet/ui/src-tauri/src/keychain.rs header}

  > "// macOS Keychain storage for the wallet passphrase, bound to a biometric / user-presence ACL. // Reading the item is gated by the OS (Touch ID, with the device passcode as fallback) at the keychain layer, via kSecAttrAccessControl and kSecAccessControlUserPresence. A caller that reaches SecItemCopyMatching without the user authenticating cannot obtain the passphrase, so a bug in the Rust code cannot bypass the gate. Only macOS has such a store, so biometric remember is disabled elsewhere (see main.rs). Runtime failures return Err, so biometric unlock falls back to typing."

- [ ] #tauri-biometric-macos-only-comment {Design comment, wallet/ui/src-tauri/src/main.rs — biometric_storage_supported and keychain item identity}

  > "const KR_SERVICE: &str = \"cash.specie.wallet\"; const KR_USER: &str = \"seed-passphrase\"; [...] /// True only where the OS protects a stored passphrase at the hardware/ACL layer (macOS). [...] /// Releases the keychain passphrase after biometric prompt and calls walletunlock with it."

- [ ] #ui-ts-secret-methods-redaction-comment {Design comment, wallet/ui/src/rpc/tauriTransport.ts header and SECRET_METHODS}

  > "// Tauri transport: the real path from the wallet UI to the local specie-walletd. // It proxies JSON-RPC through the Rust `walletd_rpc` command, which holds the cookie and does the HTTP. [...] // Console logging is development-only, and secret-bearing methods are redacted. [...] // Methods whose params or response carry a passphrase or BIP39 mnemonic; never log these."

- [ ] #vite-proxy-session-token-csrf-comment {Design comment, wallet/ui/vite.config.ts header — development RPC proxy}

  > "// When WALLETD_COOKIE_PATH is set (the end-to-end UI runner), the dev server exposes a same-origin /rpc endpoint that forwards JSON-RPC to the real specie-walletd using cookie (Basic) auth, so a browser can drive the UI against a real walletd and node. Without it there is no proxy. // The proxy is guarded by a per-run session token, injected into the client bundle and required in the X-Specie-Session header, so a cross-origin page cannot drive walletd through it. [...] // Minted only when the proxy is active. A cross-origin page can neither read this token nor set the custom header (the preflight is refused), which is what blocks CSRF."

- [ ] #cli-secrets-prompted-comment {Design comment, wallet/walletd/src/wallet_cli.cpp header}

  > "// Command-line client for specie-walletd JSON-RPC. // Reads the daemon cookie, sends one method with typed positional or named parameters, and prints the JSON result. Passphrases and mnemonics are prompted (or read from stdin) and are refused as command-line arguments."

## Code-level design comments — walletd daemon: listener, credentials, startup options and passphrase limits

- [ ] #walletd-main-refuses-unsafe-config-comment {Design comment, wallet/walletd/src/main.cpp header}

  > "// specie-walletd, the local wallet daemon. [...] // Parses options (see --help), refuses unsafe configurations such as the public demo seed on a real network or plaintext RPC to a non-loopback node, boots the wallet locked, unlocked or awaiting setup, then runs the idle-lock and background sync ticks until SIGINT or SIGTERM. // The UI reads the RPC cookie from <datadir>/.cookie."

- [ ] #walletd-help-passphrase-seed-args {User-facing option documentation, specie-walletd --help (main.cpp) — startup secrets}

  > "--seed-hex=<128hex>           regtest only: BIP39 seed --passphrase=<pw>             regtest only: encrypt or unlock seed.enc --passphrase-file=<path>      read from an owner-only regular file [...] --i-know-this-is-insecure     allow the compiled-in demo seed on a real network (TESTING ONLY)"

- [ ] #walletd-help-idle-lock-min-peers {User-facing option documentation, specie-walletd --help (main.cpp) — idle lock and anti-rollback sign gate}

  > "--idle-lock=<seconds>         auto-relock after N idle seconds (0 = off) --min-peers=<n>               anti-rollback sign-gate connection floor (default: regtest 0 / testnet 1 / mainnet 3)"

- [ ] #walletd-server-loopback-owner-only-cookie-comment {Design comment, wallet/walletd/src/wallet_server.cpp header}

  > "// Implements the wallet daemon's HTTP JSON-RPC server start and stop. // Configures the vendored framework arguments (datadir, loopback bind, owner-only cookie file, port, thread count), initializes the HTTP server, registers the wallet RPC methods, and hands the WalletContext to each request. Stopping interrupts in-flight node I/O first so shutdown cannot block behind an unresponsive node."

- [ ] #walletd-server-rpcauth-role-cookies-comment {Design comment, wallet/walletd/src/wallet_server.cpp — role cookie issuance}

  > "constexpr std::string_view observer_user = \"wallet-observer\"; constexpr std::string_view observer_methods = \"getinfo,getbalance,gethistory,getpaymentstatus,listpending\"; // The HTTP RPC framework accepts a salted verifier in rpcauth and checks the user's allowed methods before dispatch."

- [ ] #walletd-passphrase-cooldown-comment {Design comment, wallet/walletd/src/wallet_rpc.hpp — passphrase attempt limit}

  > "// Throws while the passphrase brute-force cooldown is active. void throw_if_passphrase_cooldown(const WalletContext& w); void note_passphrase_miss(WalletContext& w); void note_passphrase_ok(WalletContext& w);"

## Code-level design comments — walletd daemon: node endpoint, response limits and node-response parsing

- [ ] #walletd-help-node-endpoint-insecure-rpc {User-facing option documentation, specie-walletd --help (main.cpp) — node endpoint}

  > "--node-endpoint=<host:port>   specied RPC endpoint (default 127.0.0.1:29591) --node-cookie=<path>          specied's .cookie (to reach the node) --allow-insecure-node-rpc     permit plaintext RPC to a NON-loopback node (unsafe: the node cookie + your queries travel in the clear; prefer an SSH tunnel or TLS proxy so the endpoint stays loopback)"

- [ ] #seed-boot-policy-demo-seed-loopback-comment {Design comment, wallet/walletd/src/seed_boot_policy.hpp header}

  > "// Boot policy for specie-walletd: when a signing wallet may be built from the demo seed. // main.cpp uses a public compiled-in demo seed (byte 0 = 0x42, rest zero) as a regtest convenience. A signing wallet unlocked from it on a real network hands out addresses anyone can derive and sweep, so boot is refused there. Also holds the loopback checks that decide whether plaintext node RPC, which carries the node's cookie, is acceptable. [...] // An existing seed.enc is not proof of a real seed: a regtest run can seal the demo seed into it. // The decrypted seed is checked again at unlock with is_demo_seed."

- [ ] #seed-boot-policy-loopback-predicates-comment {Design comments, wallet/walletd/src/seed_boot_policy.hpp — node endpoint loopback predicates}

  > "// True only for a strict numeric IPv4 address in 127.0.0.0/8 with no trailing text. [...] // True for localhost, ::1 or [::1], or a strict 127.0.0.0/8 address; unusual forms fail closed. [...] // True if boot must be refused: non-loopback node RPC over plaintext HTTP without opt-in."

- [ ] #realchain-client-adversarial-node-comment {Design comment, wallet/walletd/src/real_chain_client.hpp header and constructor}

  > "// RealChainClient: the live ChainClient that talks to the node over JSON-RPC. // Reads the node's datadir cookie, authenticates with HTTP Basic and posts JSON-RPC via libevent. [...] // Also declares the pure parse-and-decide helpers so adversarial node responses can be tested without a live node. [...] // Connects to host:port; the cookie is re-read per call, min_peers is the signing sync floor."

- [ ] #node-response-max-bytes-comment {Design constant and comment, wallet/walletd/src/real_chain_client.hpp}

  > "// Upper bound on the size of one node response body. inline constexpr size_t NODE_RESPONSE_MAX_BYTES = size_t(128) << 20;"

- [ ] #realchain-parse-fail-closed-comments {Design comments, wallet/walletd/src/real_chain_client.hpp — parse-and-decide helpers}

  > "// Decides signing readiness from node info; false on any missing or mistyped field. // Parses node status; known is false unless every field is present and well-typed. // Parses an untrusted verbose tx into a WTx; false to skip, throws on a malformed tx. // Read every transaction named in the mempool response, or throw without returning a partial view. [...] // Throws unless the served block has exactly the requested hash and height."

## Code-level design comments — walletd daemon: restore tiers and pre-restore spend holds

- [ ] #walletd-restore-tier-comment {Design comment, wallet/walletd/src/wallet_rpc.hpp — restore tiers}

  > "// Restore tier: 0 never restored, 1 vault-assisted, 2 vault-less blanket cool-down. bool has_restore_history_gap(const WalletContext& w); int restore_tier(const WalletContext& w);"

- [ ] #walletd-tier1-marker-comments {Design comments, wallet/walletd/src/wallet_rpc.hpp — Tier-1 (vault-synced) marker}

  > "// Loads the Tier-1 marker into vault_synced. void load_vault_synced(WalletContext& w); // Loads the restore-fence marker; an absent or unauthenticated marker reads as not applied. [...] // Writes the Tier-1 marker; advance_clock stamps the tip only on evidence of newer peer writes. void persist_vault_synced(WalletContext& w, bool advance_clock = true);"

- [ ] #walletd-restore-guard-comments {Design comments, wallet/walletd/src/wallet_rpc.hpp — pre-restore spend guards}

  > "// Throws if the spend includes an input quarantined by a restore. void guard_inputs_not_quarantined(...); // Throws on a risky pre-restore input unless the hazardous mode is armed. void guard_withheld_risk(...); // Refuses a spend of a recovered coin if the node mempool shows a spend of it. void guard_inputs_no_pending_spend(...);"

- [ ] #walletd-coin-settling-message {User-facing refusal text, wallet/walletd/src/wallet_coins.cpp — guard_inputs_not_quarantined}

  > "COIN_SETTLING: this coin is under the post-restore cool-down (a pre-restore spend of it may still be in flight). Wait for the cool-down to clear or import this seed's vault (Tier-1) before spending it. [the node tip is unmeasurable, so the cool-down cannot be confirmed cleared — refusing rather than risk re-signing a one-time key. This CANNOT be overridden with allow_recovery_risk; bring the node online or import the Tier-1 vault]"

## Node HTTP framework and vendored dependencies on the walletd path

- [ ] #node-httpserver-rpcbind-allowip-loopback-default-comment {Design comment, node/src/bitcoin_shell/httpserver.cpp — bind address selection (shared by walletd)}

  > "// To prevent misconfiguration and accidental exposure of the RPC // interface, require -rpcallowip and -rpcbind to both be specified // together. If either is missing, ignore both values, bind to localhost // instead, and log warnings. [...] m_allow_subnets.emplace_back(LookupHost(\"127.0.0.1\", false).value(), 8);  // always allow IPv4 local subnet m_allow_subnets.emplace_back(LookupHost(\"::1\", false).value());  // always allow IPv6 localhost"
