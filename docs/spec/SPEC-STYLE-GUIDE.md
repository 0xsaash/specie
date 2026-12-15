# Specification style guide

This is the editing standard for [the Specie consensus specification](specie-data-structures-spec.tex).
It governs presentation and review, not protocol behavior. Apply the same conventions to the wallet
specification within its own scope. Existing inconsistencies are cleanup work, not precedents.

The goal is a compact, complete protocol definition from which a developer can implement the system.
Preserve the document's mathematical, declarative voice. Do not shorten away information needed for
an independent implementation, or add explanation merely to make a passage sound more comprehensive.

## 1. Choose the sentence form by function

| Function | Form | Example |
|---|---|---|
| Definition | Present-tense declaration or equation | “An empty sequence returns the initial Word.” |
| Validity conditions | One mandatory lead-in, then parallel predicates | “A registration is valid only if all hold: … The key is absent from the registry.” |
| Standalone obligation | Explicit subject with MUST or MUST NOT | “The parser MUST reject trailing bytes.” |
| Algorithm | Imperative steps, with inputs and output identified | “Set the accumulator to the initial Word. Append the items in order.” |
| Diagnostic entry | Name and precise rule/clause pointer; retain a qualifier when it disambiguates the failed check | “`BelowFloor`: Rule N(3), output floor.” |

Read the whole paragraph and its lead-in before editing a sentence. Under “valid only if all hold”,
use predicates throughout; do not alternate “is absent”, “MUST select”, and “Burn”. A sub-algorithm
can use commands if it is explicitly introduced as a procedure.

For the registration example, use:

> **Envelope conformance.** `envelope_version` identifies a supported profile under the canonical
> proof-envelope definition; an unsupported version is invalid (`BridgeRegisterEnvelopeViolation`).

Do not mechanically replace every command with MUST, or every MUST with a declaration. Algorithms
remain normative without repeating MUST at each step. “Valid only if” and “valid if and only if”
are different claims; a style edit must not exchange them.

## 2. Preserve normative force and responsibility

- Use uppercase RFC keywords for explicit requirements, prohibitions and permissions. Do not use
  lowercase “must” for a normative obligation. Prefer MUST to introducing SHALL as another form.
- Definitions, equations and conditions governed by a mandatory lead-in need no added MUST.
  Do not weaken a requirement to SHOULD or MAY while smoothing prose.
- Name the responsible actor for behavior: parser, native validator, proof verifier or node.
  A proof requirement can say “The proof MUST establish …”. Data does not perform rejection:
  write “An unsupported version is invalid”, not “The version rejects”.
- Keep parsing, native validity, proof constraints, activation and application policy distinct.
  Equalities about the same value can impose different obligations at these boundaries.
- A parenthesized diagnostic annotates failure of a positive validity predicate. For a separately
  stated failure condition, use “is invalid (`Code`)”. Keep “MUST reject” for parser or verifier
  behavior; do not restate block invalidity as a passive rejection instruction.
- Do not invent evaluation order or diagnostic precedence. Preserve order when it defines bytes,
  a state transition, or an explicitly ordered check. Preserve existing diagnostic names and codes. Printed enum ordinals
  must be explicit on every entry and checked against the exported registry; never infer them from list position.

## 3. Put each kind of content in its proper place

- Define each object, formula and rule once at its authoritative location; refer to it elsewhere.
  Consolidation must preserve scope, intermediate roots, multiplicity and boundary cases.
- Keep exact encodings, inputs, outputs, bounds, formulas and rejection conditions in the spec.
  A reference to a standard must identify the applicable version/profile and any deviations.
- Keep rationale and worked explanations in [the companion](SPEC-COMPANION.md). Keep cryptographic
  reductions and formal-verification records outside the normative rulebook. Do not discard useful
  invariants into Git history when removing them from normative prose.
- Keep implementation plans and benchmark records outside the specification.
- Do not add sections whose only content is a pointer elsewhere, or repeat a rule to introduce
  its consequence. Retain explanation only where it resolves an implementation ambiguity.

## 4. Use precise, consistent language and notation

- Use established terms and exact scheme names, such as XMSS and WOTS+. Do not introduce synonyms
  for existing concepts. Preserve wire-field and API identifiers verbatim when naming them.
- Prefer explicit equalities to engineering shorthand: “the exiting root equals the next entering
  root”, not “thread the roots”. Avoid labels such as “height seam”.
- Compare values with values: “differs from the salt prescribed by Rule …”, not “salt differs from
  Rule …”. Write “the signature bytes of Def. …”, not “then Def. …”.
- Define symbols before use and retain the notation table's meanings. Use `[a,b)` for half-open
  ranges and `x[a:b]` for slices. Keep integers, field elements, Words and byte-digests distinct.
- Use existing constant and offset macros; do not create a second literal source of their values.
  Do not change field names, formulas, bounds or encoding details for stylistic symmetry.
- Use sentence case for every chapter, section, paragraph and theorem title, preserving proper names
  and identifiers.
- Omit serial commas in uncomplicated prose lists; retain a comma when it disambiguates grouping
  or separates independent clauses. Do not alter mathematical tuples or wire sequences to match prose.
  Preserve the abstract unless its revision is explicitly requested.
- Use `\path{...}` for file paths and filenames, with raw underscores; `\texttt` is for literal
  identifiers. Keep short paragraphs and parallel list items; avoid tutorial questions, conversational
  asides and revision-history prose.

### Agreed terminology

Use one name per concept, while preserving distinctions between different objects. Literal source
identifiers, artifact paths and wire names are not renamed to match prose.

| Concept | Accepted form and boundary |
|---|---|
| Tree location | **slot**, qualified by its tree when ambiguous; **frontier entry** for a history peak position |
| Padded logical data | **input/output entry**, **operation position** or the defined **segment**; **row** means an actual AIR trace row |
| Registration parameter location | **Word index**; identify a limb separately |
| Profiles | **verifier profile**, **release verifier profile**, **width-24 Poseidon2 profile**, **Bitcoin-anchor profile**; “the profile” is allowed with a clear local antecedent |
| Destination-specific interpretation | The **spend layer's mint-interface specification**, not an undefined “destination profile” |
| Hash accumulation / recursive verification | **Word fold** / **chain aggregate**; keep filenames such as `fold_vk.bin` verbatim |
| Proof objects | **block AIR** defines constraints; its proof is verified by a **class wrapper**; **composed block proof** denotes the one-block obligations realized by component proofs and aggregate bindings; **chain aggregate** covers the chain. Do not invent a serial four-proof pipeline. |
| Release objects | **release** (operation), **release proof** (authorization), **released coin** (output); “release wrapper VK” identifies that wrapper's verifying key |
| External system | **spend layer**, with “registered” or “destination” when the role matters |
| Execution commitment | **executionRoot** is the value computed by the specified Word fold; use **binding** for required equalities, not “weld” |
| Counts and heights | `n_rel(h)` for a height-indexed release count, `n_rel` within one block; `h` for mathematical block height. Preserve literal public-input/wire names. |
| Spelling and typography | **BLAKE3**, **MTP-11**, **RFC 6962**; wire identifiers such as `txVersion` use monospace even inside mathematics |
| Formal proofs | **Lean formalization**; retain the stated scope of selected properties under explicit assumptions and its informative status |
| Abbreviations | Expand VK, PI, AIR, KAT, MTP, IMT and ASERT at first prose use. Source identifiers need no artificial expansion. |
| Diagnostics | State the condition and put its code in parentheses; registry entries use `Code: rule/clause pointer`, with a short qualifier where needed. Retain unique scope, precedence and failure-handling information; do not restate the underlying rule. Preserve positive validity predicates and mandatory lead-ins. API-specific aliases remain informative. |
| Citations | `Def. N P2` for placement clauses; `Rule N(1)` for numbered rule clauses; local `P2` is allowed where the referenced definition is unambiguous. Unnumbered remarks are cited by name. |

Splitting or renaming consensus parameters is a protocol decision, not terminology cleanup. Short
forms such as “block proof” are allowed only when the local referent is clear. A profile-specific
serialization type must be identified as such; its name alone does not define its bytes.

## 5. Editing procedure

1. **Establish the baseline.** Inspect the working tree and read the affected rule, its lead-in and
   referenced definitions. Keep the abstract and overall layout unchanged unless their revision is
   explicitly requested.
2. **Classify the change.** Editorial edits preserve protocol meaning. A change to an encoding,
   accepted input, obligation or enforcement boundary is a protocol change and needs an explicit
   decision; do not smuggle it into cleanup. If an ambiguity cannot be resolved without choosing
   behavior, flag it rather than guessing.
3. **Check correspondence.** Check relevant implementation, formal-model and artifact definitions
   when a clarification could change an implementer's reading. Do not silently rewrite a normative
   rule to match an outdated implementation.
4. **Edit locally.** Apply the sentence form for the passage's function, then reread the complete
   paragraph and neighboring items. Preserve labels and update references when moving text.
5. **Build and verify.** From `docs/spec/`, compile the TeX twice to settle cross-references:

   ```sh
   pdflatex -interaction=nonstopmode -halt-on-error specie-data-structures-spec.tex
   pdflatex -interaction=nonstopmode -halt-on-error specie-data-structures-spec.tex
   ```

   Run `ci/spec_lint.sh` and `ci/wallet_spec_lint.sh` (from the repository root) and check the
   build log for undefined references, overfull boxes and severe underfull-box warnings. Inspect
   rendered changed pages at readable magnification. Document lint verifies structural and artifact
   consistency; it is not a substitute for checking semantic correspondence against the code.

## 6. Review checklist

Complete this check for every specification edit, including moved text:

- [ ] Sentence forms fit their functions and the surrounding paragraph or list.
- [ ] Subjects, defined terms and notation are consistent; references resolve to the intended object.
- [ ] Quantifiers, conditions, bounds, exceptions, ordering and enforcement responsibilities are
      preserved, or protocol changes are explicitly called out.
- [ ] Each obligation remains stated once at the proper scope; no required binding was removed as
      “redundant”, and no rationale, history or duplicate rule was added.
- [ ] `ci/spec_lint.sh`, `ci/wallet_spec_lint.sh` and rendered-page inspection pass cleanly.

## 7. Review discipline

Reviewers examine a concrete diff and report specific defects: the passage, the violated convention
or implementation ambiguity, and the smallest correction. Alternative wording without such a defect
is a stylistic preference rather than a blocking finding. Formatting fixes must not alter protocol
meaning, and no page-count target justifies deleting required information.
