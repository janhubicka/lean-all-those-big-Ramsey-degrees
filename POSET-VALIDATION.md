# Validation ledger: poset-diaries-fat-trees

Baseline: manuscript main at 43c862790a9cea38717f1e59fa4230b325a1a19e.
Counts are equal-weight proof obligations, not estimates of remaining effort.
I = complete proof code written, pending check; V = exact statement checked on
an exact-head successful module build and transitive axiom audit; O = open. V also counts as
implemented. A theorem conditional on an unproved manuscript premise does not
close that premise. The status of imported declarations is audited separately.

| Track | Implemented | Verified | Units |
|---|---:|---:|---:|
| A. Ternary words and boring extensions | 7/7 (100%) | 7/7 (100%) | 7 |
| B. Diaries and shape maps | 6/6 (100%) | 6/6 (100%) | 6 |
| C. Rooted successor monoid and fat images | 6/6 (100%) | 6/6 (100%) | 6 |
| D. Synchronisation and unrooted Ramsey | 5/5 (100%) | 5/5 (100%) | 5 |
| E. Generic poset and type-complete levels | 5/5 (100%) | 5/5 (100%) | 5 |
| F. Copy space and abstract Ellentuck | 7/7 (100%) | 7/7 (100%) | 7 |
| **Overall** | **36/36 (100%)** | **36/36 (100%)** | **36** |

## Obligations and interfaces

| ID | Status | Manuscript label / deliverable |
|---|---|---|
| A1 | V | def:delta: finite level distance, zero/triangle/bound |
| A2 | V | lem:extend: clipped minimum extension, including empty domain |
| A3 | V | def:word-prec and eq:short-word: order laws, prefix truncation |
| A4 | V | def:word-elt, def:comp: coordinate order and compatibility |
| A5 | V | prop:orders: linear extensions, mixed transitivity, compatible cases |
| A6 | V | eq:delta-iso: append isometry and pair distance classification |
| A7 | V | lem:boring and rem:polymorphism: exact equivalence on compatible sets; clarify full-level wording |
| B1 | V | def:posetdiary: exact four diary events |
| B2 | V | def:interesting: interesting levels and shape deletion |
| B3 | V | shape maps, uniqueness, embeddings and composition |
| B4 | V | lem:lift(1): shape preservation under ambient maps |
| B5 | V | lem:lift(2): extension of rooted equal-shape maps |
| B6 | V | cited poset-diary representation and relative embedding-type bridge |
| C1 | V | def:stree: rooted forest, levels, successor operation |
| C2 | V | prop:monoid: insertion maps and closed monoid M1 |
| C3 | V | prop:monoid: M2 skip decomposition |
| C4 | V | prop:monoid: M3 duplication |
| C5 | V | lem:cone-cover: canonical fat maps and cone coverage |
| C6 | V | thm:shaperamseyN, thm:shapeborel: finite action and Borel/Baire transfer |
| D1 | V | lem:sync: interval/prefix and block coding |
| D2 | V | lem:sync: root retention and exact embedding-type conclusion |
| D3 | V | finite colour transfer, thm:unrooted(1) |
| D4 | V | Borel continuity and all-copy factorization |
| D5 | V | thm:unrooted(2): Souslin-measurable colouring (literal diary hypotheses) |
| E1 | V | generic poset: one-point types, countability and extension property |
| E2 | V | prop:complete: construct a type-complete diary (including cited construction) |
| E3 | V | lem:hereditary: type-complete levels of copies |
| E4 | V | lem:word-amalg(1): rooted universality fixing finite leaves |
| E5 | V | lem:word-amalg(2): countable extension respecting the prescribed subforest; block and sandwich argument |
| F1 | V | lem:axioms: typed approximations, A1 |
| F2 | V | lem:axioms: A2, depth/terminal-level formula |
| F3 | V | lem:axioms: closedness of the approximation image |
| F4 | V | lem:a31-a4: A3.1 |
| F5 | V | lem:a31-a4: A4 finite restriction and all extensions |
| F6 | V | prop:a32: ordinary A3.2, no weakening |
| F7 | V | thm:main: exact topological Ramsey-space theorem via abstract Ellentuck |

## Parallel work boundaries

A is independent; B uses A3–A7, C uses A1–A7 and the successor API. E1 and the
block/sandwich core of E5 can start independently of B/C/D. D1 can be developed
with word order and then joined with B/C; F1/F2 can start on the copy interface
once B fixes its representation. F3 uses E3; F4/F5 use C/D/E; F6 uses D/E.
F7 joins all F obligations. Work initially in joint commits, with no per-track
CI matrix. Do not create six expensive builds. Only promote I to V against
the actual commit and audit output.

## Adversarial review checkpoints

- Distinguish prefix partial order from coded partial order, including mixed
  length comparisons. The full ternary level is not in general compatible.
- Check M2 when the skipped level is immediately before the first image
  level, and M3 with relative (not absolute) levels. Check root preservation.
- Upstream finite theorem has a typed action; prove that it is the manuscript
  composition. Upstream fat Borel endpoint accepts Baire fibres; prove the
  pullback and neighbourhood/cone comparison, not just surjectivity.
- E2 imports a cited, modified diary construction, not a theorem already in
  Lean. Keep the leaf-only step and type bijectivity explicit.
- A3.2 proof must handle arbitrary (X\subseteq Y) with nonempty [a,X],
  not just a basic member, and preserve the exact recorded prefix tree.
- For E5, verify distinctness of block-encoded words and bounds, every
  outside word's first m+1 complete blocks, and the infinite union embedding.
- Closedness must show every surviving recorded prefix is eventually realised
  by a leaf; a naive inverse limit of finite leaf sets is insufficient.
- Initial extension uses the clipped candidate set containing 2; on the empty
  domain it picks 2, rather than the manuscript's 1. Both satisfy the
  existential theorem; no claim of identical empty-domain formula.

Initial status: implementation only, no successful build. No separate
referee agent was available; the checks above are manual review obligations.

## Second joint implementation batch

- A3: coded order, transitivity/antisymmetry, both short-word truncation equivalences.
- A4: coordinate order and compatibility/relatedness definitions.
- A5 (partial, still O): mixed transitivity and lex extension proved for the named relations; remaining compatible pair classification and exact level-order packaging.
- A6 (partial, still O): exact append-distance identity and non-expansive isometry; remaining compatible pair classification.
- B1: four diary events, prefix closure and exact-one event definition.
- C1 (partial, still O): full generic finite-root suffix forest and STree instance written; still need the equivalence with the manuscript's absolute words.
- E1 (partial, still O): the pair-of-sets type interface, actual one-point partial order, type of a point and one-point extension predicate; still need converse representation and countable generic-poset bridge.

The first full build was started on fbcd87055fd5ca2720e56e0df1ced84cfce9909b.
This batch is unverified; do not promote any proof until exact-head CI and audit.

## Third joint batch

- CI 46166446103: upstream modules built, local WordDistance failed at
  the coordinate lower bound (stuck OrderBot metavariable in Finset.le_sup).
  The finite set and coordinate function are now explicit. No axiom audit ran.
- A5–A7: LevelPairs formalizes the distance-pair classification, compatible
  pair invariants, and the pairwise iff for non-expansive appending. These
  remain open at the obligation level until the list-word/finite-level bridge,
  lex order and full boring-level definition are connected.
- C1: RootedWords now identifies the finite-root suffix forest with the
  absolute cone, preserving prefix order and relative height. Written, pending
  check.
- Synchronisation D2: its statement must allow boring source levels (the
  applications use F[E] and F[S], not just diaries). In each such interval
  the endpoint level structures agree; without a leaf or splitting, no new
  relation can appear, so no interesting level occurs. General conclusion
  is equality of relative embedding types, not the original uncompressed word.
- The full-level claim in lem:lift(2) is not an instance of its compatible
  antichain hypothesis; it is unnecessary for the stated main theorems and
  needs a separate argument or removal.
- CI caches the resolved package/build directory even after a local proof
  failure, to avoid recompiling the unchanged successor and Ramsey-space
  dependencies in every batch. No mathematical validation status upgraded.

## Fourth joint batch
- Second build (46166816052) failed on the old distance error and two
  OneTypes elaboration errors: explicit strict order and subtype coercions.
  The corrections are included here, with a finite type instance and the
  converse construction from actual one-point extensions (E1 still open
  pending the countable generic-poset/Fraisse bridge).
- B2: LevelIso, Interesting, relativeShape, shapeType and ShapePreserving
  implement the source definitions (not their later structural theorems).
- A5-A7: LevelBridge connects the finite-coordinate pair results with
  the list representation. The complete set-level boring iff still needs
  the uniqueness of finite lex-order isomorphisms.
- E5: WordBlocks proves the equal-prefix decomposition of coded order,
  the framed block order equivalence and the lower/upper sandwich.
  The countable embedding recursion is still open.
- Source manuscript correction 6d7661a6501bccfb22d56a35404bc81db1a816c0
  allows boring steps in the synchronisation lemma; its exact Lean endpoint
  must preserve the relative embedding type, not uncompressed source words.
- This batch is implementation only; no completed axiom audit yet.

## Fifth joint batch

- A6: list/tuple distance agreement, exact append-distance identity, and
  the three distance-pair cases for the actual lexicographically ordered
  compatible words. Written, pending kernel check.
- C2 (partial): `isometricMaps` is the family of upstream shape maps
  preserving the directed distance on equal relative levels. Identity,
  composition and fusion follow directly from the upstream ShapeMap API.
  Coordinate projection and truncation inequalities are also written.
  The equivalence to the insertion-defined monoid and M2/M3 remain open.
- E1/E4/E5 (partial): transport one-point types along actual order
  embeddings and construct the one-point extension with injectivity,
  both order directions and incomparability reflection.
- CI: preserve a dependency-keyed upstream cache, remove local cached
  artifacts before building, and audit every exact-head compiled module
  separately even if a different local module fails. The JSON artifact
  records declarations checked, missing outputs and unexpected axioms.
  Do not count not-built modules or missing declarations.
- Review note: the manuscript's Proposition on mixed transitivity as
  currently printed uses reflexive coded order in both displayed
  implications. For u=v and v coordinatewise below w, the first
  implication would falsely imply u coded-below w. Its valid version
  uses strict coded order in the premise and conclusion. The existing
  Lean strict mixed-transitivity lemmas have the correct form. Check
  all manuscript uses; the synchronisation argument uses strict
  comparison and only needs the strict laws.
- All local code in this batch remains unverified.

## CI follow-up (third batch)

Run 46167204811 on 44003f9f291a455019cecbe76a2a5df212911ae6 compiled WordDistance,
BoringExtension and the upstream imports, but failed on OneTypes, WordOrder
and AppendDistance. The former two strict-order/coercion corrections were
already in the fourth batch. The latter needed the constant family of the
dependent Fin.snoc API to be specified explicitly; the correction is now
applied in all three affected local modules. A1 and A2 have compilation
evidence on that earlier head, but their axiom audit did not run. Retain I
rather than V until the new per-module audit reports the declarations.

## Sixth joint batch

- Run 46167753211 at d02568b883777fd11a6157b746050fb4e35d9162 compiled
  WordOrder, DiaryEvents, WordBlocks and Shapes (in addition to the earlier
  WordDistance/BoringExtension compilation evidence). A1–A4, B1, B2 now
  have compile evidence; no module-level axiom report on this head.
- Corrected RootedTree prefix induction (shadowed hypotheses), explicit
  length of the intermediate cut, and finite-level extensionality.
- Corrected OneTypes.ofExtension to use the supplied partial order explicitly
  rather than typeclass inference for the sum's unrelated default order.
- E5: SandwichExtension implements finite control over an arbitrary old
  embedded domain. It deduces both directions of every comparison and
  freshness of the new image from finitely many constraints, using the
  one-point extension property on the finite image. The actual countable
  construction and word-specific witnesses still need to be connected.
- No new completed obligation is counted for the partial E5 implementation.
- Manuscript mixed-transitivity correction: 737df4371618481171989b62651d94f672943cb4.

## Seventh joint batch

- Exact-head audit at 16d831e6b511abfe26675c185cd4423964b9d911,
  run 46168289118: 14 local module groups plus Upstream passed. The only
  unbuilt local module was SandwichExtension; no unexpected axioms in
  audited declarations. Promote A1–A4, A6, B1–B2 and C1 to V. The
  one-point type construction and finite extension are also audited but
  E1 remains open pending the generic-poset bridge. The word-block sandwich
  and isometry M1 core are audited but E5 and C2 remain open.
- Fix the single remaining reported error in SandwichExtension by making
  the ambient-poset transitivity explicit in the subtype comparison.
- GapInsertion implements the exact change in directed distance under
  inserting a coordinate, the rooted ShapeMap which inserts a letter
  depending on a level predecessor, its isometry under non-expansiveness,
  and the one-skipped-level range. This is a shared intermediate for M2/M3;
  neither is yet counted as complete.
- The new insertion proofs are not yet audited.

## Eighth joint batch
- Run 46169858879 at c63272b30daf2ae0972b3d163cf64e0bcb374e94
  compiled and axiom-audited SandwichExtension. The finite-control
  amalgamation step is now checked. E5 still requires the word-specific
  finite set and countable recursion.
- GapInsertion was the only failing module: three elaboration/tactic
  errors (unnecessary unfolding in the supremum comparison, nil case of
  append_insertIdx, and a redundant tactic). Corrected.
- ShapeCoordinates proves root retention and copied coordinates of
  arbitrary upstream shape maps, independent of the monoid axioms.
  It supplies the missing converse of the isometric monoid description
  at the local coordinate level and the ingredients for deletion.
- GapDuplication implements the literal M3 field (C4, pending audit).
  The monoid's exact equivalence and M2 remain open.
- No new verified obligation is claimed pending the next audit.

## Ninth joint batch

- Run 46170765152 on 925da3be3498922ba5cf43cfda065580da8020d8
  passed the full local target, placeholder check, per-module axiom audit
  and combined-import audit. Promote C4 (M3) to V. Single-gap insertion,
  copied-coordinate and finite-control amalgamation helpers are audited.
- GapDeletion: delete a skipped coordinate, show the result is an
  upstream ShapeMap, and prove isometry by the two inequalities:
  deletion cannot increase distance, and a shape map copies every
  source coordinate and root, so cannot decrease distance.
- RootedMonoid: extend the removed-letter function from the image at
  the last gap using the generic non-expansive extension theorem on the
  subtype of nodes at a fixed level. The literal upstream M2 and full
  SMTree constructor are written, pending checks (C3 I). C2 remains
  open until the explicit insertion-data equivalence is proved.
- Do not count the concrete SMTree as verified until the new build and
  audit pass. No new assumption on compatibility is needed for the
  monoid construction itself.

## Tenth joint batch
- Run 46171067422 on e36df3b3e722aa8575c124d57960ab8ab01bb20c:
  GapDeletion compiled and passed its axiom audit, including
  deletion_isometric and shape_distance_ge. RootedMonoid alone failed
  on unfolding levelDist and the relative-level abbreviation at M2.
  Both corrections are included here.
- InsertionDescription gives an explicit insertion-data predicate on
  upstream ShapeMaps and proves both directions of the isometry
  equivalence. Its first-unpassed-level condition is equivalent to
  counting the earlier copied coordinates, by strict monotonicity.
  It also proves the prefix isometry at a cut after all source
  coordinates and before or at the image level (eq:F-isometry).
  C2 is implemented, not yet audited.
- No other obligation is promoted from I to V on the failing build.
- The next C5 target is a ReductionWitness for the widening of a
  composition. Upstream associatedMap_ofShapeMap alone is not enough:
  the oneLift containment must hold for every ambient node at each cut,
  not just nodes in the range of the composed map.

## Eleventh joint batch
- Run 46171961106 at f7b2fd33b0e852799ed833992b859b9c691ca56c:
  RootedMonoid compiled and passed the independent module audit, including
  factor_last_gap, isometric_m2 and isometricSMTree. Promote C3 to V.
  The concrete SMTree constructor is now verified, using the isometric
  description. InsertionDescription failed on the reserved token lambda
  (and cascading elaboration). Rename the binder to lam; no C2 promotion.
- FatRows uses the upstream tailCoordinateRow interface to merge
  intervals of rows along a strictly increasing cut selection. The
  parameter-free successor property makes the canonical extension
  on an immediate successor completely determined by its value on the
  parent and the successor letter. It gives whole-level lift containment
  and hence an actual ReductionWitness for the merged fat subtree.
- BlockInsertion extends a prescribed non-expansive finite block from
  any subset of a source level. It iterates the existing one-gap maps,
  extending each new coordinate over the whole current image level.
  It also works for an empty prescribed subset. This is the interpolation
  step needed to choose merged rows and the constant suffix maps in
  synchronisation.
- These are two separate parts of C5, awaiting kernel checks. The
  associated-map equality and Borel pullback still need to be connected.
  No completion of C5 is claimed merely from the reduction or upstream
  surjectivity.

## Twelfth joint batch
- Run 46172295788 at 4a8ebcd7fd52825bf165380f4de09b71e38b6b60:
  InsertionDescription and BlockInsertion compiled and passed the exact-head
  module audits, including isometric_iff_insertionData, image_cut_isometric,
  and exists_block_insertion. Promote C2 to V. The entire concrete monoid
  proposition is now checked. FatRows alone failed on arithmetic normalization
  of i.succ versus i+1 and reduction-witness constructor syntax.
- Fix FatRows and add FatComposition: the partial-product invariant and
  associated-map equality under aligned rows, independently of the metric.
- FatConeCover chooses these rows using intermediate-cut isometry and the
  audited finite block insertion theorem, and combines reduction with
  associated-map equality. C5 is written, pending compilation/audit.
- C6 (finite action and Borel-to-Baire transfer) remains open.

## Revised theorem organisation (manuscript 93739709e92b42595eb2c618d068469114af72ad)
- The joint manuscript now separates the rooted finite-dimensional pigeonhole
  theorem and the local metrically Souslin-measurable partition theorem
  (thm:rooted-silver) from ordinary diary A3.2.
- D3/F5: finite rooted transfer proves A4 at type-complete leaf cuts, with
  any finite number of further leaves; it does not require C5/C6 or E5/F6.
- D4/F3: obs:finite-leaf-witnesses shows that each complete approximation
  is uniformly determined by finitely many enumerated leaves, using one
  witness for every one-point type. It simplifies both continuity and
  closedness. Formalize this before the quantitative prefix-dependence
  approach previously planned.
- C6/D5: strengthen the pointwise-Borel pullback to metric Souslin
  measurability using continuity of the fat associated-map and the
  fat-tree Ellentuck theorem (abstract Silver / Baire property closure
  under the Souslin operation). This requires an explicit descriptive-set
  theoretic adapter in Lean; no such adapter is assumed verified.
- Local metric Souslin homogeneity uses rooted transfer and cone covering,
  but not E5/F6. Full Ellentuck-Baire homogeneity still requires ordinary
  A3.2 or an alternative, such as an A3.2-ideal. No ledger obligations
  promoted by these English-proof changes.

## Thirteenth joint batch: rooted pigeonhole path

- Run 46172764051 on 8c569dafd328e6c35a50aab37511dc66ca418a88:
  FatRows and its whole-level reduction witness passed the module audit.
  FatComposition failed on two occurrences of Nat.succ normalization
  in the level map arithmetic. Both are corrected by explicitly stating
  the strict inequality at r+1. FatConeCover was not built; C5 remains I.
- FiniteTransfer: actual finite successor-tree theorem for a colouring
  of total maps determined by a finite restriction, with equality of
  the colours under literal composition. The rooted finite transfer
  conclusion follows from the two explicitly stated hypotheses of
  cone containment and finite determination; neither is asserted here
  for the concrete diary space. No fat-tree or A3.2 import is used.
- FiniteLeafWitnesses: finite comparison signatures and a uniform
  finite witness bound; equality of the recorded prefix tree with
  the truncation of the finite witness set, and finite determination
  of the leaf/prefix pair. CompleteCut expresses the unique-prefix
  and length conditions; the equivalence with the manuscript's
  cardinality definition and hereditary completeness remain open.
- PrefixSynchronisation: constant-block maps give extensions of any
  node; a finite Ramsey step synchronises truncated images on all
  cones of a level. Fusion is written to obtain the two interval and
  prefix conditions of lem:sync for an injective word-valued function.
  The triple-repeat coding and the event-by-event preservation
  conclusion still remain to be joined (D1, D2).
- No new completed obligation is counted: D3/F5 still require the
  concrete rooted factorisation, and F3 needs the closedness theorem.
  New modules awaiting compilation and axiom audit.

## Fourteenth joint batch

- Run 46173723069 on b0ed05f1a04dd1a4f64ad0e4d82ac84b6f18b465:
  FiniteTransfer, FiniteLeafWitnesses, FatComposition compiled and passed
  their module audits. In particular the literal composition transfer,
  conditional rooted finite transfer, finite witness equality, and
  associatedMap_of_aligned_rows are checked. No concrete rooted pigeonhole
  theorem is claimed until the hypotheses are discharged.
- Fix FatConeCover: notation M was being parsed as the namespace's M
  field in dotted expressions; use explicit SMTree applications. Correct
  the direction of the cut length inequality.
- Fix PrefixSynchronisation: explicit bound on the supremum, explicit
  SMTree.fusion_mem, and make the stage index visible in the lower-bound
  proof before splitting on it.
- TripleRepetition: actual ambient triple map d_A, injectivity, level
  map, isometry and coded-order preservation.
- PrefixDistances: wordPrec iff some common prefix-distance pair is
  (2,0); prove both directions of prefix-distance matching for arbitrary
  rooted word pairs via image_cut_isometric. This gives preservation and
  reflection of coded strict order without a compatibility premise.
  These are partial B4/D1 results; still need lex/compatibility,
  event/shape preservation, and lifting to close those units.
- No new complete obligation counted. The two new modules and repairs
  are pending the exact-head audit.

## Fifteenth joint batch

- Run 46177267173 at 3db64dab7a24cd4500c1713e592f975de9803be0:
  PrefixSynchronisation and PrefixDistances compiled and passed their
  independent module audits, including synchronise_intervals and
  isometric_prec_iff. TripleRepetition failed on nil length arithmetic
  and injectivity coercion; FatConeCover failed on one level rewrite.
  Correct all three issues in this batch.
- MetricRelations: terminal word distances for arbitrary unequal-length
  rooted words are invariant; compatibility, lex order and prefix
  order are preserved and reflected. This reuses the audited matching
  of prefix-distance pairs and works without compatibility for the
  individual relations.
- LevelTransport: compatible leaves have compatible prefix levels.
  Construct the bijection from a source prefix level to any intermediate
  image cut and prove it is a LevelIso for all three relations.
- InterestingTransport: conjugate the two consecutive level structures
  via these isomorphisms, and account for leaf levels. Skipped levels
  are not interesting and copied levels are interesting iff their
  source levels are. No case analysis of diary events is needed here.
- B4 still requires the exact compressed-word equality from this
  interesting-level correspondence; B5 (lifting) and D2 (synchronised
  diary transition comparison) remain open. The new proofs are pending
  compilation and audit. No larger ledger obligation promoted.

## Sixteenth joint batch

- Run 46177906656 on db5125960ef398a4fcd9edd3ce4c76728ae35cc8:
  FatConeCover, MetricRelations, LevelTransport and InterestingTransport
  compiled and passed the exact-head axiom audit. The literal
  fat_cone_cover theorem has reduction and associated-map equality
  in its conclusion. Promote C5 to V. The sole failed module was
  TripleRepetition (nil case); replace the length argument by list
  cases and constructor disjointness.
- CompressionTransport: rewrite relativeShape via the ordered list of
  retained coordinate indices. The audited interesting-level
  correspondence and the unchanged root prefix show that the target
  list is the source list mapped by copiedIndex. Copied letters give
  relativeShape_isometric, the remaining exact identity of lem:lift(1).
  B4 I (pending audit).
- InsertionConstruction: a concrete ambient map from an arbitrary
  strictly increasing height function and inserted letter assignments.
  The first unpassed source level is obtained by Nat.find. Construct
  the finite output word with List.ofFn and prove the upstream
  ShapeMap fields and isometric membership.
- PartialLifting: sufficient data for extension of a partial rooted
  assignment. A pairwise non-expansiveness inequality on the inserted
  letters over common-length source prefixes ensures coherence on
  equal prefixes. Extend each assignment by the directed-distance
  extension lemma and apply InsertionConstruction. B5 is still open:
  derive those inequalities and the height/copy data from equal
  compressed diary types.
- C6 still needs the actual descriptive-set-theoretic transfer.
  The new modules await compilation/audit; D1 still needs the
  triple-repetition module to compile.

## Seventeenth joint batch

- Run 46178420784 at 1ee33e782e2c7f79e2b9c126997ec39a8c4d266e:
  CompressionTransport and TripleRepetition passed module audits
  (relativeShape_isometric, triple_mem, triple_prec_iff). Along with
  earlier verified order/compatibility transport and prefix synchronisation,
  these close B4 and D1. InsertionConstruction alone failed on two
  dependent rewriting issues; PartialLifting was not built. Repair
  both by reading ofFn through getElem? and using a separate equality
  for the child prefix instead of rewriting the child label globally.
- BoringLevels: natural parent map is the unique inverse of a level
  isomorphism at a noninteresting level. Proof via predecessor ranks
  in a finite lex order. Directed distance determined by the level
  relations for compatible words, hence unchanged at boring levels.
- CompressionDistance: equality of the compressed prefix distance
  and the actual prefix distance, and the skipped-letter inequality.
  These implement the simpler converse proof in the manuscript.
- InterestingEnumeration: pad the interesting-level predicate by all
  levels strictly above every genuine interesting level. The predicate
  is then infinite, and Mathlib Nat.nth supplies its strictly increasing
  enumeration uniformly for finite and infinite diaries.
- ConverseLifting: recover heights, copied letters, and nonexpansive
  gap inequalities from literal compressed-word equality; apply the
  partial insertion theorem to obtain the exact ambient extension
  (B5 I). The new modules are pending the next exact-head audit.
- C6 remains open; D2 still requires the exact diary-transition
  conclusion of synchronisation, and E4/F5 the rooted factorisation.

## Eighteenth joint batch

- Run 46178990321 on c55cad2600c8a0b1e9a0da75a390f0ce2d023850:
  InsertionConstruction and InterestingEnumeration compiled and passed
  the independent module audits. PartialLifting failed because the
  sufficient-data parameter P was omitted from the theorem statement;
  BoringLevels failed on a set-membership coercion in the rank proof.
  Both are repaired. CompressionDistance and ConverseLifting were not
  built; B5 remains I.
- SyncWitnesses: short witnesses for distinct siblings, a strict coded
  comparison, and a backwards unit step in a compatible ordered pair.
  All auxiliary words are in the ambient forest.
- SynchronisedLevels: formalize the selected prefix maps from the
  interval and prefix estimates. Lex comparison is by induction on
  the entire forest; the two partial orders follow from the short
  witnesses and the mixed transitivity laws. Construct actual level
  isomorphisms onto the prefix levels of any compatible family, not
  just on diary-event transitions. Connect the interface to the verified
  fusion theorem. The new level-comparison proofs await Lean checks.
- D2 remains open until the interval event-counting and exact
  compressed-word comparison are checked. No additional full obligation
  promoted. Ordinary diary A3.2 is not used.

## Nineteenth joint batch: interval accounting

- Run 46179500622 on 4c38edbba339c5202f2f9aaec1104613b5cf0c2b:
  BoringLevels compiled and passed its module audit, including
  LevelIso.distance, boring_parent_eq and boring_level_distance.
  InsertionConstruction and InterestingEnumeration remain checked.
  SyncWitnesses had a redundant omega after simp; PartialLifting had
  include P after a docstring; CompressionDistance needed a decidability
  instance in the actual statement of its append lemma. Correct these
  three errors; do not promote B5 or D2 until the dependent endpoints build.
- WordDeltaAppend extracts the common append-distance formula so event
  accounting is independent of the converse-compression proof.
- RelationEvents: use terminal words (the right boundary and the leaves
  ending before it) to track resolved pairs through an interval. Directed
  distances are monotone under prefix extension. Every relation event
  resolves a terminal pair, and no pair can resolve twice. Zero or one
  newly resolved terminal pair thus gives zero or at most one event.
- EventCardinality: prove literal cardinalities for the four event
  formulas and boring levels, identify leaf events with actual leaf
  lengths using the antichain hypothesis, and telescope the balance
  card(right)+#leaf=card(left)+#split.
- EventPairEffects: the new-perp and new-prec formulas can resolve
  only their designated ordered pair; the new-prec labels are
  monotone on old coordinatewise-ordered pairs. The side conditions
  of the two diary events are used directly.
- IntervalRelations: split and leaf steps create no newly resolved
  pair, including split siblings. Previously terminated branches
  cannot contribute a new pair. Every newly resolved terminal pair
  detects a literal relation event in a trace satisfying traceStep.
- Still to connect these interval lemmas to selectedLevelIso via the
  ancestor maps and to the subdiary representation theorem, including
  recovery of the exact compressed letters and the final leaf. D2
  remains O. All new modules and corrected endpoints await CI.
- Manual adversarial review only; no independent referee tool or
  local Lean run available. No additional completed ledger unit
  is counted in this batch.

## Twentieth joint batch

- Run 46180527624 at c5740f0e25a638006aa5dfd7afa7d99c558e8f41:
  WordDeltaAppend, PartialLifting, SyncWitnesses and RelationEvents
  compiled and passed their module audits. In particular the
  partial-insertion extension theorem, the three short witnesses,
  and the terminal-resolution witness/uniqueness are checked.
  SynchronisedLevels omitted the root-length proof from several
  theorem signatures; its field named compatible shadowed the word
  relation. Give explicit proof arguments, rename the field to
  range_compatible, and fix the rooted-to-absolute equality.
  CompressionDistance has a final True proof rather than a reflexive
  equality. EventCardinality needs typed singleton letters, one
  redundant tactic removed, and explicit source levels in no-leaf
  calls. EventPairEffects needs to split the finite letter cases
  without applying a goal tactic after a contradiction closes it.
- EndpointComparison: level isomorphisms commuting with ancestors
  carry the set of newly resolved right-boundary pairs bijectively
  onto the corresponding target set. InteriorLeavesResolved is
  the condition ruling out newly resolved pairs involving a leaf
  terminating strictly inside the interval. Transfer emptiness and
  subsingleton conditions to the full terminal-pair set.
- SourceBoundary: derive empty boundary-pair set for boring, split,
  and leaf source steps, and subsingleton/nonempty sets for relation
  source steps. The interval_relation_count theorem concludes
  precisely zero or one relation event according to the source
  step. Its ancestor and interior-leaf hypotheses are explicit.
- Still need the selected-level ancestor correspondence, the leaf
  condition from the source leaf axiom, exact event labels and the
  final compressed-word identity. No larger ledger unit promoted.
  B5 awaits the final converse-lifting build. D2 remains O.
  New endpoints await the exact-head audit; manual rather than
  independent referee review.

## Twenty-first joint batch: selected interval counts

- Run 46181077173 at 2e4be4137c8ed2225ec74930b16cd4d7a8907fc6:
  CompressionDistance, EventCardinality and EventPairEffects compiled
  and passed independent module audits. In particular, compressed
  prefix isometry, skipped-letter non-expansiveness, the interval
  cardinality balance and the uniqueness of the designated new-perp
  and new-prec pair are checked.
- SynchronisedLevels: fix the dependent rewrite of the root level
  using the equality of the natural numbers separately; normalize
  the coordinate/letter projections and finite case tactic.
- ConverseLifting: give the root-length and compressed-shape proof
  explicit parameters throughout and avoid shadowing the structure
  field height by a local notation. The final extension endpoint
  remains pending kernel verification (B5 I).
- IntervalRelations: replace dependent rewriting of a subtype's
  membership by a subset proof, and give the Nat.find invariant an
  explicit type. Apply the same subtype fix proactively to SourceBoundary.
- SynchronisedBoundaries: selected-level isomorphisms commute with
  ancestor maps at any two selected cuts; interior leaves cannot
  contribute newly resolved terminal pairs. Thus selected_relation_count
  discharges both additional geometric hypotheses of interval_relation_count.
- SelectedCardinality: exact leaf set in each selected interval, leaf
  event count and splitting event count matching the single source step.
- EventLabelTransport: transport each nonconstant event letter formula
  under a level isomorphism. TraceInteresting identifies retained
  coordinates from a trace without any additional event-count hypothesis.
- Remaining: assemble these counts with identification of the unique
  event's designated vertices, its relation kind and its letters;
  prove the trace representation bridge, final leaf and gluing. No
  full obligation promoted. All new modules await compilation and audit.
  Manual adversarial review only; no independent referee tool available.

## Twenty-second joint batch: compression and subdiary bridge

- Run 46181614838 at eebee061e14bb4a296dc4ce56d89b47fb1d1abe4:
  SynchronisedLevels was reduced to a finite-case tactic issue;
  ConverseLifting to a single cut-equality rewrite. IntervalRelations
  has a duplicated set-difference token from the last mechanical edit;
  EventLabelTransport has two dependent-if rewrites. Repair all these
  errors. The new dependent modules had not yet built. Do not claim
  B5 or D2 verified.
- UnrootedLifting: compression is injective on every prefix level
  without a compatibility premise, and on leaves by the retained
  leaf-level length formula. For a compatible family, apply the
  converse lifting theorem to its entire compressed family with
  the singleton empty root. Forward lifting on every subset gives
  shapeType Z = shapeType (shape Y '' Z). The remaining external
  premise in subdiary_of_diary_type is exactly Observation 6.5
  of the generic-poset paper, not an assumed hereditary theorem
  for arbitrary stretched diaries. Compatibility of a target of
  diary type can be derived in English by applying Observation 7.2(iv)
  to inverse compression; that cited structural result is not yet
  formalized. This is a partial B3/B6 bridge.
- IntervalTrace combines leaf, split and relation counts into the
  zero-or-one interesting level statement at each selected interval.
  It does not yet identify the two relation kinds or their designated
  vertices. TraceCompression proves the exact final compression
  equality from the matched retained letters in the selected intervals
  and no retained coordinate in the final partial interval. The latter
  follows in the intended application from the unique leaf event
  occurring at the leaf's own length (including the finite final leaf).
- Remaining D2: derive the literal trace of a stretched subdiary
  from its compressed diary, identify the unique event's kind and
  designated vertices, apply event label transport, and discharge the
  final partial-interval condition. The English manuscript now makes
  the stretched-subdiary transfer explicit.
- All new proof code awaits the exact-head build/audit; no complete
  obligation promoted. Manual adversarial review only. Independent
  referee agents and local Lean are unavailable.

## Twenty-third joint batch: literal trace representation

- Run 46182524189 at 44735147e04ada03d3398cf45f8e997441926890:
  ConverseLifting, UnrootedLifting, SynchronisedLevels, EventLabelTransport,
  IntervalRelations, EndpointComparison, SourceBoundary,
  SynchronisedBoundaries and SelectedCardinality passed their exact-head
  module audits. In particular lift_compressed is checked; promote B5
  to V. The selected-level isomorphisms, natural ancestor commutation,
  selected leaf/split/relation counts and hereditary compression
  transfer are checked. TraceInteresting alone failed on the
  Option.noConfusion tactic; use constructor cases instead.
- StepTransport expresses the literal diary formulas in terms of
  admitted child letters. A level isomorphism preserving child
  incidence transports every event, including all side conditions.
- AmbientTrace proves that at a copied coordinate the ambient
  isometric map preserves child incidence. At skipped coordinates
  the verified InterestingTransport theorem applies. This gives
  the literal trace of an ambient image.
- DiaryTrace obtains the full trace of a literal diary, including its
  finite final leaf and all empty levels beyond it. Converse lifting
  then supplies the trace of a compatible family whose compression
  is a diary. The subset version keeps the literal-diary subdiary
  theorem (Observation 6.5) as an explicit premise; no external
  axiom is declared. This is part of B6; not all of B6 is checked.
- BoringIntervals identifies the natural ancestor map with the inverse
  of the composite level isomorphism through a boring interval.
  Isolate a unique interesting step by comparing the two actual
  adjacent levels, with commuting parents, to the source step.
  The remaining local rigidity statement must recover the event kind
  and designated vertices from this diagram, and hence the letters.
- New modules await compilation/audit. D2 remains open; no complete
  unit other than B5 promoted. Manual adversarial review only,
  not independent referee or local Lean execution.

## Twenty-fourth joint batch: exact event letters and compression

- Run 46183128174 at 6651649c16bfde46e3ce7586239802e69bd8f43b: the per-module audit ran, but StepTransport (dependent substitution and inverse-image simplification), TraceInteresting (Option constructor proof syntax), and BoringIntervals (dependent endpoint equality) failed to compile. Fix all three together; dependent modules were not built. No new obligation promoted to V.
- StepRigidity: for two nonboring steps with commuting level isomorphisms, the cardinality change distinguishes leaf/split/relation. In a split, the unique parent with two children and their lexicographic order determine the letters. In a relation step the unique newly resolved pair is transported; its forward directed distance is 1 (new-perp) or 2 (new-prec). The parents then identify the designated pair and the level isomorphism transports the exact label formula. No event-label equality is assumed.
- SynchronisedCompression joins the selected interval counts, isolation of the interesting step and the local letter comparison with the generic compression theorem. Each leaf's own interval contains exactly one interesting level, its actual target leaf length; therefore its final unfinished interval contains no retained coordinate. No separate finite maximal-leaf argument is needed for this endpoint.
- The single rooted map has injectivity, exact coded-order reflection, rootwise containment in the original map and the relative-shape conclusion for all source families admitting the required traces. Target trace existence uses the external literal-diary subset theorem as an explicit premise. The manuscript's source hypotheses must still be translated into traces, compatibility must be linked to the cited diary facts, and the prefix-splicing clause must be formalized. D2 remains O in the original 36-unit ledger; the new conditional endpoint is written but not yet checked.
- Manual adversarial proof review only. Local Lean and independent referee agents are unavailable in this environment. No new axiom or proof placeholder introduced.

## Twenty-fifth joint batch: concrete approximation system and abstract Ellentuck interface

- Run 46183861805 at 8ec3d2dd141fafb141322e3c31d2b7c7adf467ac: TraceInteresting and BoringIntervals compiled and their audited declarations use only the ordinary allowed Lean axioms. The remaining three errors were StepTransport (explicit equivalence injectivity and negated equality), TraceCompression (arithmetic with selected-cut bounds and the local abbreviation r), and IntervalTrace (simplifying the literal Boolean weight). Repairs are included, no new V promotion.
- CopyApproximations defines the concrete points by strictly length-increasing enumerations, subset of the fixed base diary, and exact pointwise compression to that base. Approximation values are realized literal pairs of finite leaf set and truncated prefix tree. A.1 is written, including the uniqueness of the increasing enumeration from its first n leaves and coherence of both components.
- CopyFinitization uses simultaneous inclusion, proves finite lower cones via injection of the indexed approximations into finite pairs of subsets, order recovery, A.2.3 by monotonicity (take the upper approximation itself), and the sharper terminal-depth formula. F1 and F2 now I, pending exact-head audit; do not identify the enumerated copy space with the manuscript set presentation until B3/B6 are joined.
- CopyClosed uses the verified finite-leaf-witness argument to show that every recorded prefix in the limit really extends a leaf. It proves a shape locality lemma and the closed approximation-image criterion conditional on comparison preservation and hereditary CompleteCut. These are genuine remaining obligations, not axiom declarations. F3 remains O in the full ledger until the concrete cut hypotheses are discharged.
- CopyEllentuck uses the pinned lean-ramsey-space-todorcevic exports: AbstractRamseySpace.ofPublishedAxioms, the equivalence between closed approximation image and Tychonoff closedness, and abstractEllentuck_textbook. The full published A.3.2 is required, including arbitrary A ≤ B with nonempty [a,A]. F7 remains O pending the other obligations. No abstract proof duplicated.
- Implementation is 17/36 (47.2%), verification 15/36 (41.7%). The new A.1/A.2 proofs and the conditional closedness/endpoint are uncompiled. Manual adversarial inspection only; no independent agents or local Lean execution available. No per-lemma pushes.

## Twenty-sixth joint batch: hereditary complete cuts and shape maps

- Exact-head run 46184480718 at ae90d0faa001f24375d60f5286008be74a0e9f56: StepTransport, IntervalTrace and TraceCompression compiled and their audited declarations use only the ordinary allowed Lean axioms. In particular transport_event, selected_interesting_count and compression_of_selected_intervals passed. AmbientTrace (rewriting a cut length), StepRigidity (dependent index and coercion rewrites), and CopyApproximations (missing Shapes import) failed. All reported errors repaired in the present batch; downstream modules had not been built. No new V promotion.
- ShapeMaps derives preservation/reflection of coded order, prefix, lex order and compatibility from simultaneous unrooted lifting on compatible families; length order, injection, range uniqueness and existence from equal compression are independent of compatibility. Composition uses hereditary recompression with both relevant ranges compatible. The unrestricted compatibility assertion for arbitrary target families is not yet formalized (B3 remains open).
- CopyHereditary identifies the enumeration model with the manuscript's sets whose compression is the base diary. It derives comparison preservation, lifts all leaves simultaneously and transfers equality of prefixes at the cut after each leaf. CompleteCut, no leaves at those cuts and equality of level cardinalities follow; the comparison-signature range agrees exactly with that of the base. E3 I relative to the base type-completeness hypotheses (signature uniqueness, strict gap and compatibility). The construction of such a base and equivalence with all abstract one-point types are E1/E2, not assumed proved here.
- CopyClosed now derives all per-copy complete-cut/comparison hypotheses from the base alone; the conditional closedness proof thus matches the mathematical lemma's intended dependencies. F3 I, pending compilation and joining the base construction. CopyEllentuck uses closed_of_baseCuts; still requires all three concrete amalgamation/pigeonhole premises of the published theorem.
- 19/36 obligations implemented (52.8%), 15/36 verified (41.7%). No kernel-check claim for new code. One batched commit, no independent referee agents or local Lean available. Manual proof review only.

## Twenty-seventh joint batch: countable rooted universality and exact type-complete cuts

- Run 46185489244 at 105e0105234f78135a257b45ebd8594f87a578da: ShapeMaps, AmbientTrace and StepRigidity compiled. CopyApproximations (coercion in separated) and DiaryTrace (coercion in finite_of_bounded_lengths) failed. The axiom audit script aborted on a duplicate CopyClosed group, so no V promotion from this run even for successfully built modules. Combine the declarations in one group and let the parser merge subsequent additions safely, without weakening the allowed-axiom or missing-declaration checks. Fix both reported errors and make analogous subtype coercions explicit in dependent modules.
- CountableExtensions implements extension of order embeddings over an arbitrary countable sequence. Repeated entries do not require new images. The stagewise extension uses a finite control set and the audited bounding lemma, and the union embedding uses eventual agreement on each old point. The finite initial domain special case needs no extra controls. This discharges the general recursion for E4/E5, not the word-specific finite controls for E5.
- RootedUniversality embeds the entire countable coded-word partial order into the generic target over the fixed short leaves; uniqueness of a root type forces each root cone to be respected. E4 I, with the target one-point extension and cut hypotheses as in the mathematical statement. E5 still O.
- RootTypes constructs the actual map to OneType of the short leaves, proves surjectivity using the extension property and the short-word equivalences, and proves its bijectivity from the manuscript's cardinality definition. CopyPoset transports the one-point extension property under coded-order isomorphisms, identifies the type-complete condition with the signature-based CompleteCut interface, and proves hereditary type-completeness in the original cardinality formulation.
- The final downstream abstract Ellentuck theorem now assumes only the base's literal type-complete levels, comparison compatibility, the one-point extension property, and the three remaining concrete axioms. Closedness derives all copy hypotheses internally. The generic-poset/base-diary existence construction (E1/E2) and rooted transfer/amalgamation remain open.
- 20/36 implemented (55.6%), 15/36 verified (41.7%). New code not kernel checked; manual adversarial review only. No per-lemma Actions triggers.

## Twenty-eighth joint batch: finite controls and rooted amalgamation

- Run 46186285483 at 3b27f32657e8409786d3b068712592ecae2f9825: exact-head compilation and allowed-axiom audit passed for CopyApproximations and CopyFinitization, including approximationSystem, finitization and depth_terminal; promote F1/F2 to V. The separate representation bridge to the leaf-set presentation is still pending. ShapeMaps, AmbientTrace, DiaryTrace and StepRigidity also passed their module audits. This checks the transport of literal event traces and exact event letters, not yet the full rooted synchronization endpoint. The three failing modules were CountableExtensions (reflexive final case), CopyHereditary (coercion/rewrite, successor arithmetic and set equivalence), and SynchronisedCompression (addition associativity and redundant dsimp). Repairs included.
- ProtectedBounds constructs the finite controls for each new framed word. Keep all old words of length at most |q|+2, and all previously added words. A remaining word belongs to the protected forest and starts with b P(p) R L for a prefix p of length one more than the suffix of q. Its two bounds have length |q|+1 and |q|+2; the short-word equivalence gives the same comparisons to q. This treats all three terminal tags uniformly, including the final neutral block. Empty-prefix bounds are allowed, harmless because all bounds lie above the cut.
- RootedAmalgamation glues the protected embedding into the smaller target to the identity on short leaves; uses the countable finite-control extension, then the framed encoding of the original forest, whose order and injectivity are established separately. Uniqueness of root types forces every image into its original cone. The endpoint sends every word of the smaller rooted forest into the smaller copy. E5 I, awaiting kernel verification; its premises are exactly the extension/unique-type/no-leaf conditions (the cardinality bridge is pending).
- 21/36 implemented (58.3%), 17/36 verified (47.2%). No other promotions, no claim of a checked A.3.2 or Ellentuck theorem. One batched commit. Independent referee agents and local Lean are unavailable; manual review only.

## Twenty-ninth joint batch: prefix splicing and ordinary A.3

- Run 46186893207 at c38fffc7520f9cb2ab5a26e60f57f938445ce06b: SynchronisedCompression compiled and its audited selected_relativeShape and exists_rooted_compression use only allowed axioms. CopyHereditary also passed the exact-head audit (enumerated copy representation, comparison preservation, signature-cut inheritance and cardinalities), as did CountableExtensions, including extend_over_sequence. The only build errors were in RootedUniversality: List.LE'/List LT were selected instead of the coded order, despite a local PartialOrder. Fix by explicitly scoping all three consistent instances, with higher priority, in CodedOrder. Apply the scope only in modules concerning coded posets. No new V promotion at the coarse 36-obligation level (the literal diary/subdiary bridge, general sync hypotheses and actual abstract type/cardinality bridge still have open components).
- PrefixSplicing proves equality of all lower levels from equality of the stem and root set; upper levels depend only on the tail. The shape_split_root and splice_shape identities restore full compression from relative compression and the unchanged stem. This is independent of the generic poset.
- RootedReplacement packages the word-valued map from the already checked synchronization theorem, including preservation of root prefixes, strict length above the cut, and protection of any designated sublevel of roots. CopySplicing constructs the actual enumerated copy after replacing a tail; proves exact approximation equality and obtains the stem/root inclusions directly from finitization and matching terminal cuts.
- CopyAmalgamationAxioms implements A.3(1) at finite depth and full A.3(2) for arbitrary A <= B with [a,A] nonempty. For the latter select X in [a,A], obtain the protected replacement on B, splice the tail of B to get Z in [d,B], and prove every member of [a,Z] lies in X, hence in A. Nonemptiness uses A.3(1), not a circular application of A.3(2). Both concrete proofs take the cited literal-subdiary theorem as an explicit premise; F4/F6 I, not V; the external premise remains open B6.
- CopyPigeonhole derives uniform finite dependence of the actual recorded leaf/prefix approximation from finite dependence of individual leaves and hereditary cuts. The already checked finite successor Ramsey theorem then gives A.4 from a ConcreteTransfer with the full cone-containment conclusion. That transfer has not yet been constructed (F5 O). The downstream abstract Ellentuck endpoint ellentuck_from_pigeonhole takes A.4 as its only remaining concrete axiom, besides the explicit base and cited subdiary premises. No duplication of the abstract theorem.
- 23/36 implemented (63.9%), 17/36 verified (47.2%). New code is pending a kernel build. No claims of A.3/A.4 or Ellentuck verification. Local Lean unavailable; manual adversarial review only, not independent referee review. One large joint push.

## Thirtieth joint batch: normalized tails, full cone factorization and A.4

- Run 46187796859 at 37af7149c53e1acb5a32d3cb5164d818634f82ff: CodedOrder, RootedUniversality (including universal_fixing_shortLeaves and rooted_universality), RootTypes, and ProtectedBounds compiled and passed the exact-head allowed-axiom audit. Promote E4 to V. ProtectedBounds is the specific finite-control argument for E5, but RootedAmalgamation remains unbuilt. CopyPoset failed two order-iso coercion/simp goals; PrefixSplicing failed one shape/relativeShape simplification. Repair these without modifying the proved statements.
- NormalizedTails uses simultaneous converse lifting to normalize any compatible rooted family, keeping each actual root and deleting its boring suffix coordinates. Injectivity is obtained from full shape injection after compressing the root. The normalized family has identity relative compression, and its compatibility and prefix antichain property are inherited by reflection from the lifting map.
- TailAgreement proves that equal recorded approximations force the same normalized tail leaf by leaf. The compressed cut has length equal to the base cut (the last leaf coordinate is retained); the common recorded lower tree determines compression on the root level and injectivity there identifies the roots. The remaining suffix is exactly the suffix of the base leaf. This replaces the separate lexicographic rebasing and event transport argument in rooted transfer.
- CopyPullback pulls arbitrary subcopies back through a map between two copies using hereditary recompression, not merely the coded-order embedding. Pullback preserves the smaller approximation under pointwise root retention and stem fixation. NormalizedAction proves the intermediate ambient image has the same relative shape, same roots and same compressed type. Thus the intermediate tail has the required trace by the explicit subdiary premise, even if it is outside the target. TransferCopies uses the single actual tail map to construct the enumerated copy and exact finite stem.
- TransferConstruction constructs ConcreteTransfer for any finite depth: use a reference X in [a,Y]; normalize its tail; map it by F and the replacement. For the large cone use F acting on the actual tail of Y (compose with a lift of Y's normalized tail). Pull any member of that cone back to Y, preserve its approximation, and lift the common normalized tail by G. Then its image is exactly the parameter copy for F composed with G. LeafFinitary follows by one evaluation at the fixed normalized node for each reference leaf. The existing finite Ramsey transfer yields concrete_pigeonhole; F5 I, pending checks and the cited premise. CopyEllentuck now has an endpoint taking only DiaryBase and LiteralSubdiary, no A.3 or A.4 premises. F7 not credited until the existence and subdiary obligations are discharged. D2 remains open for exact manuscript source hypotheses and B6.
- 24/36 implemented (66.7%), 18/36 verified (50.0%). New code awaits kernel checking; no claim of a fully checked Ellentuck theorem. No independent referee agents or local compilation available. Manual adversarial inspection only. One larger joint push.

## Thirty-first joint batch: countable generic poset, doubled coding, and subdiary restriction

- Run 46188608934 at 3bec8e4fbe1fae7ee1117b8e793fc877deff8181: CopyPoset (including copy_typeComplete) and PrefixSplicing (including splice_shape) compiled and passed the exact-head allowed-axiom audit. Promote E3 to V. CopyClosed failed on unfolding the limit enumeration in StrictMono; RootedAmalgamation failed on enumeration simp, implicit root parameters and encodeForest_append simp. Repair all reported errors. Downstream normalized-tail and axiom modules were unbuilt, so no promotions for them.
- AllTypeExtension realizes every one-point type at once, comparing two new distinct points only by forced comparison through an old point. Extend types from a subset by downward/upward closure. GenericPoset iterates finite labelled stages, retaining all old labels and their order, and takes the induced order on a separate wrapper of Nat. The finite-subset argument realizes any type in the next stage. E1 I; no kernel-check claim. This avoids assuming existence of a countable generic poset or importing an unproved Fraisse-limit existence theorem.
- DoubledCode and DoubledTypes implement the initial coding of the enumerated poset (cited Proposition 5.1), including compatibility, antichain, exact order and the active even-level prefix/type bijection used in the modified Theorem 5.2. The full event-by-event refinement into a diary, with explicit leaf-removal levels, remains E2 O. No assertion that the doubled code itself is a diary or already type-complete.
- TraceCompressionDiary supplies the compression part of Observation 6.5: reverse transport at retained levels using the lifted ambient map, all levels below a leaf of the compressed family are retained, and the last finite level is singleton. Distinguish the two relation-event kinds by the directed distance of their unique newly resolved pair. StepRigidity now exports a stronger witness returning its actual kind; the old Nonempty interface is a wrapper, not a duplicate proof.
- RestrictTrace proves a parent-bijection step with no new resolved pairs is boring. Restriction of a leaf/split/relatedness event either preserves the corresponding event or becomes boring. Thus a subset of a compatible literal diary compresses to a diary. The unrestricted compatibility assertion of Prop. 4.1 remains unproved; however the applications of the subdiary lemma all use compatible compressed source families, as derived by shapeType_pairwiseCompatible. Narrow the explicit LiteralSubdiary premise accordingly, and supply it via compatible_subdiary in ellentuck_of_compatible_base. This removes that premise at the new endpoint, pending compilation; B6 remains O for the broader cited structural claims and D2 for the exact hypotheses.
- 25/36 implemented (69.4%), 19/36 verified (52.8%). New code is not kernel checked; F7 O until the base-diary existence and actual endpoint are verified. Manual review, no independent referees or local Lean. One large commit.

## Thirty-second joint batch: finite diary refinement

- Run 46190500857 at 444712e4840df357e617ff777837b3636d2bdab4: CopyClosed (closed_of_typeCompleteBase) and RootedAmalgamation (rooted_amalgamation) compiled and passed exact-head allowed-axiom audit. Promote F3 and E5 to V. AllTypeExtension failed at Sum.noConfusion, TraceCompressionDiary at event-kind case simplification, and RootedReplacement at dependent coercions of absolute_surjective. Fix these, and reuse the word-valued absolute_of_cone interface in downstream normalization. No other promotions.
- RefinementSelection formalizes the finite step of the original poset-diary construction (Theorem 5.2, arXiv:2303.10088v5 / Trans. AMS 379). State carries actual common word length, weak lexicographic monotonicity, and upper bounds on every directed distance by the corresponding target distance. Thus the image is compatible. Choose shortest missing perpendicularity and longest missing strict comparison (after all perpendicularities are settled); the two side conditions follow from coordinatewise transitivity and the mixed wordPrec/coordLE laws.
- RefinementSteps shows that appending letters respecting the target distance bounds preserves State, and uses the sum over all ordered pairs as a bounded strictly increasing potential. Splitting any ordered collision at its first chosen endpoint is a literal split event and increases this potential. RefinementRelations proves the analogous distance-bound preservation for both relation events. Generalize the existing perpLetter_new_pair lemma to coordinatewise ordered pairs, leaving the original lemma as a wrapper. No new relation on a previously incompatible target pair is allowed.
- RefinementTermination derives a finite path ending in a LevelIso by induction on the deficit between the target and current scores. parentState starts from the preceding level map (possibly noninjective when seen on children); refine_next_level applies the same termination argument. LeafRefinement gives the exact leaf-removal stage before refining the next level, with its range explicitly the neutral extensions of all other vertices. This is the finite construction needed in the modified Theorem 5.2. It is not yet the global coherent union on the doubled tree; E2 remains O until that assembly, type-completeness and actual base point are established.
- 25/36 implemented (69.4%), 21/36 verified (58.3%). New code awaits kernel and axiom checks; manual proof review only, no independent referees or local Lean. Single batched push.

## Thirty-third joint batch: coherent diary assembly and existence endpoint

- Run 46191438765 at d71b2ada98284365d0924d1531240a973945920b: RootedReplacement, TraceCompressionDiary and RefinementSelection compiled and passed the exact-head audit. AllTypeExtension (nested refine syntax), RefinementSteps (finite product instance and argument order), RestrictTrace (dependent coercions), and CopySplicing (implicit nil_prefix) failed. Repair those errors in one batch; no promotions of whole obligations. Downstream modules remain unbuilt.
- RefinementSchedule packages a complete frame at each source level and a finite path on the next level. If the source has a leaf, the first step is the explicit leaf removal; otherwise start with the parent range. Heights are weakly increasing and strictly increasing at every source leaf, hence unbounded. The construction uses classical choice of each finite refinement; there is no assumed infinite path.
- AssembledDiary maps every source leaf to its frame image. Ancestor coherence follows by induction on source levels. The actual target prefix level at each frame height is exactly its range, and inside each interval after any leaf removal it is exactly the truncation range of the next frame. Consequently every actual step is a literal diary event, the full shape fixes every leaf, and comparison distances and lexicographic order are preserved. This verifies the intended construction at the level of proof code, not a kernel result.
- TypeCompleteBase applies the assembly to the doubled coding of any countably enumerated generic poset. Transfer its extension property through the coded order isomorphism. Repeated realization of a type over earlier points (realize the type over the finite set including the point itself) prevents a leaf immediately after a leaf. The doubled-row identity and neutral append after a leaf give uniqueness of prefix signatures. Derive the cardinality definition via the existing root-type bijection. This implements E2. The base point is obtained from the fixed-shape property. The existential endpoint exists_poset_diary_ramsey_space applies ellentuck_of_compatible_base, without assuming a base, subdiary theorem or any of the concrete axioms. DiaryBase is a Prop because all its fields are proofs. F7 I, not V.
- 27/36 implemented (75.0%), 21/36 verified (58.3%). This is the first end-to-end code for the existential main theorem; it remains unchecked and does not close the separate finite/infinite-dimensional unrooted theorem. Independent referee agents and local Lean not available. Manual adversarial review only; one joint push.

## Thirty-fourth joint batch: independent finite and Souslin transfer

- Run 46194953723 at 4b50136389575026665cda5107888a07efda26d8: AllTypeExtension, RestrictTrace (compatible_subdiary), RefinementSteps/Relations/Termination (finite_refinement), LeafRefinement (refine_after_leaf), RefinementSchedule, and CopySplicing (splice_copy) passed the exact-head audit. The three failing modules were GenericPoset (reserved identifier include, countability constructor, finite supremum and dependent order-instance mismatch), AssembledDiary (missing BoringIntervals import and explicit coercions), and CopyAmalgamationAxioms (cut equality in protected root membership). Repairs included. No promotion of whole obligations because base existence, unrestricted diary interface and remaining downstream axioms are still unbuilt.
- SouslinTransfer gives the exact generated field, minimality, continuous pullback, and Ramsey closure in the Ellentuck topology using RamseySpace.TwoSorted.CombinatorialForcing.isRamsey_souslin on the diagonal. The finite colour-fibre argument uses Ramsey sets directly. FatTransfer.associatedMap_continuous identifies equality of finite fat initial segments with agreement on the corresponding source levels. Apply the unconditional fat-tree abstract Ramsey space and fusion completeness. RootedWord.souslinMonoidColouring then uses the already checked fat_cone_cover, with no new regularity premise or diary A.3(2).
- UnrootedRamsey implements the literal shape-function type and its pointwise topology. Use one synchronized replacement into an arbitrary compatible target of diary type with the one-point extension property. Parameterize by the ambient word action; for a subcopy pull back its shape map through the reference image using hereditary recompression, then lift via the verified simultaneous converse lifting theorem. The finite parameter uses one evaluation per source leaf; finite sources have a common bounded level. Thus finite_diary_ramsey and souslin_diary_ramsey cover the compatible diary versions of the two main unrooted assertions. D3/D4/D5 I (the general literal-diary compatibility result remains B6 O).
- DiaryRamseyTransfer packages the rooted parameter and its actual relative-domain colouring. Continuous pullback to fat trees uses finite determination of the recorded approximations, not the diary Ellentuck topology. The local finite endpoint colours the set r_m[[a,Y]]; the local infinite endpoint colours [a,Y] in its subspace approximation topology. The finite and infinite parts do not use ordinary diary A.3(2). C6 I, new topology and Souslin interfaces await compilation. D2 remains O for the exact manuscript source event/boring and compatibility hypotheses.
- 31/36 implemented (86.1%), 21/36 verified (58.3%). These are proof-code completions at the stated compatible interfaces, not kernel results for the main theorems. Manual adversarial review only; no independent referees/local Lean. One batched push.

## Thirty-fifth joint batch: literal diary compatibility and exact interfaces

- Run 46196489627 at c8956ff4a2e072b91d31d0babdff278e442e75e8: CopyAmalgamationAxioms, including ordinary amalgamation_nonempty and amalgamation_refine, passed the exact-head allowed-axiom audit. The compatible_subdiary premise also passed at this head; promote F4/F6 (relative to DiaryBase, whose existence is tracked separately). AssembledDiary, including actual_event, imageLeaf_diary and imageLeaf_fixed, passed. Four errors remain: GenericPoset dependent order transport, SouslinTransfer namespace qualification, CopyPigeonhole explicit typed approximation coercions, NormalizedTails projection and normalization rewrites. Repair them in this batch. No further V promotions.
- DiaryCompatibility proves local compatibility of each diary event. For new-perp only the designated ordered pair may be inverted among coordinatewise ordered parents; those endpoints are unrelated, not already strictly ordered. For new-prec, the extreme letters lie in the coordinatewise lower/upper cones of the endpoints, and monotonicity holds on coordinatewise ordered pairs. Split and leaf preserve compatibility by direct append bounds. Induction from the empty root gives compatibility of the whole diary.
- CompressionReflection strengthens LevelIso.distance to distance_pair and proves lex orientation at arbitrary common prefix cuts. When the compressed family is compatible, induction on each pair of prefixes gives both distance equalities and compatibility: at a skipped coordinate use the exact boring parent isomorphism and the exclusion of new incompatibility; at a retained coordinate both pairs append the same letters. Compatibility and the antichain property therefore follow from diary type. This supplies the formerly cited compatibility/representation bridge and general subdiary assertion for diary types; B6 I. The general composition theorem on arbitrary incompatible families remains B3 O; the compatible restriction and uniqueness interfaces were previously proved.
- LevelStructure packages the two level partial orders, lex totality and extensions, mixed laws via the existing WordOrder lemmas, and the three disjoint compatible cases (A5 I). It proves the literal set-level boring-extension criterion (A7 I), the equivalence with polymorphisms of the directed reflexive path, and the full-level converse: each coordinatewise unit-step pair is compatible, and boring preserves its two distances, forcing preservation of the path. Conversely non-expansive append preserves all relations and compatibility for arbitrary pairs, including incompatible pairs, by retaining any old witness of strict comparison and reflecting a new terminal extreme witness to an old coordinate.
- RootedTraceSource derives compatibility and the literal trace from the manuscript's source conditions, including the last singleton and empty levels. rooted_synchronisation has the actual target diary-type and root hypotheses, no extra compatibility premise. splice_full_conclusion derives all lower prefix levels, fixed short leaves, absence of a leaf at the cut, the interesting-level decomposition, and exact full shape type after replacing the tail. D2 I. The unrooted Ramsey endpoints now have the literal diary assumptions. Same-target replacement calls rooted_universality directly, so the independent rooted Ramsey proof does not even use the protected word amalgamation construction in the identical-target case.
- 35/36 implemented (97.2%), 23/36 verified (63.9%). These are proof code counts, not full kernel verification; the new interfaces are uncompiled. The remaining open implementation is general shape preservation/composition for arbitrary incompatible word families. Manual adversarial review only, no independent referee agents/local Lean. One joint push.

## Thirty-sixth joint batch: unrestricted compression and general shape maps

- Run 46197787525 at d0bfc36b5daa3c93a68672838a5bdd55ffd6b8f7: GenericPoset, DoubledCode, DoubledTypes, DiaryCompatibility and SouslinTransfer compiled and passed their exact-head allowed-axiom checks. GenericPoset.extensionProperty proves the countable generic poset without an additional existence premise; promote E1. The doubled coding and even-level cardinalities, compatibility of literal diaries, and fat-tree continuity/Souslin homogeneity are checked, but their complete downstream obligations E2/B6/C6 remain pending. Four failing modules: CompressionReflection (explicit symm-equivalence projections and incorrect namespace), UnrootedRamsey (three redundant rfl and one missing rfl), CopyPigeonhole (explicit contradiction after simp), NormalizedTails (typed projection of normalized node). Repairs included.
- GeneralPairCompression proves the exact relation invariant at every common prefix cut, even on incompatible pairs. Strict order after appending is old strict order or a new extreme with coordinatewise ordered parents. The compatible case recovers both distances from the invariant; in the incompatible case incompatibility persists under prefix extension. BoringPairRelations separates the natural parent isomorphism consequences from the diary-specific compatibility result. CompressionReflection uses the new general pair lemma as a short corollary, removing its duplicated inductive argument.
- GeneralRecompression counts retained levels before each cut, identifies the exact image of every restricted prefix level, gives the corresponding LevelIso and shows a skipped level of the original family remains skipped in any subfamily. At retained levels both level isomorphisms and new incompatibility (using the actual parent map), as well as leaf occurrence, agree. An induction on the prefix length yields general_shape_subset_transfer. GeneralShapeMaps proves the prefix, lex, strict coded-order, and oriented compatibility equivalences at arbitrary word lengths, and general_comp for unrestricted shape maps. The existing injectivity, length and unique-range theorems complete B3 at the proof-code level. B3 I; no new V until kernel checks.
- TypeCompleteBase is decoupled from the final Ellentuck proof; MainTheorem imports the existence construction and CopyEllentuck and retains the same public existential endpoint name. This makes E2 build independently of remaining A4 elaboration work. README and audit grouping updated.
- CI audit overhead: the previous workflow started Lean once per compiled module (over 100). The batched audit starts one invocation per 12, parses each expected declaration and checks the unchanged allowed axiom set; any error, missing name or disallowed axiom triggers isolated per-module retries. Modules with #check are always isolated. No relaxation of the clean local build or placeholder check. This implementation has not yet run on CI.
- 36/36 implemented (100%), 24/36 verified (66.7%). The last implementation milestone is complete at the source-code level, not a theorem-verification claim. There are 12 unverified obligations and potential elaboration failures in the new proofs. Manual review only; independent referees/local Lean unavailable. One large joint commit.

## Thirty-seventh joint batch: unblock the base and transfer tracks

- Run 46198895494 at b8a819c58f024bb015ade3a3b1fdddfb3a2df4d3: exact-head batched audit passed for all compiled modules; new successes include NormalizedTails (lift_normalized, normalized_fixed), UnrootedRamsey (parameter_cone, finite_diary_ramsey), and CopyPigeonhole (pigeonhole_of_transfer). These are meaningful intermediate checks, but the exact diary-type hypotheses, concrete all-copy transfer and A4 remain unbuilt, so D3/F5 are not yet promoted. Only three failed module targets: BoringPairRelations (missing lexLT_snoc_same import), TypeCompleteBase (explicit length equality and zero-cut arithmetic), TailAgreement (rewriting a set expression underneath aboveCut and dependent cut/level inference). Fix each reported failure; use the fixed-domain equality under relativeShape rather than rewriting the set globally. No change to mathematical statements.
- Extract MonoidSouslin, UnrootedSouslin and ExactUnrootedRamsey from DiaryRamseyTransfer. Monoid homogeneity now depends solely on the already checked fat-tree topology and cone-cover results. The compatible unrooted theorem uses the previously checked finite/shape factorization, without importing any rooted transfer construction. The exact unrooted wrappers depend on CompressionReflection, not on copy-space A4. This avoids delaying C6/D3–D5 while debugging rooted normalized tails. Adjust audit groups to the new defining modules.
- GeneralShapeMaps: explicit common-cut compatibility lemma removes an ambiguous four-distance rewrite (which used the wrong orientation); compose the two common-cut iff statements with the pair relation iff. GeneralRecompression: use explicit composition of the parent equalities in the boring-subset proof. These proactive repairs are pending kernel checks.
- Independent finite enumeration, not a formal proof: every subset of the 13 words of length at most two (8192 families), and every nested pair Z subset S (1594323 pairs), passed the general compression checks (injectivity, lex/strict-order/compatibility/prefix reflection, restriction of boring steps, hereditary recompression). Reproducible optional script added; no independent referee-agent claim. The test uses the actual definition of Interesting including the new-incompatibility disjunct, and tests arbitrary families, not just antichains. It does not replace Lean checking.
- The batched audit passed its first run; elapsed overall CI runtime was 4m17s versus 9m34s on the previous run. These totals include builds, so they do not isolate audit savings. No changes to the allowed axiom set or clean-build policy.
- 36/36 implemented (100%), 24/36 verified (66.7%); no whole-obligation promotion on this run. All fixes and new module boundaries await the next exact-head audit. Local Lean unavailable; manual adversarial inspection and finite regression testing only. Single batched push.

## Thirty-eighth joint batch: exact unrooted theorems and base verified

- Exact head 51f3c87160dc0a68f458605bcb080f82496119fd, run 46199588517: the target build failed in only GeneralRecompression, LevelStructure and NormalizedAction; the exact-head audit of the compiled modules succeeded. Promote E2: TypeCompleteBase (refinedOrderIso, refined_gap, refined_signature_cut, refined_typeComplete, refined_base, exists_typeComplete_base) compiled and audited with only propext, Classical.choice, Quot.sound. The base existence is independent of A4.
- Promote B6: literal diary compatibility, compressed_relations_at_cut, shapeType_compatible_iff, diaryType_antichain, subdiary_of_type and the literal trace of a diary-type family are all checked. The arbitrary-family composition obligation B3 is distinct and remains pending. Promote C6: finiteMonoidColouring and souslinMonoidColouring audited, using the fat-tree Souslin closure, associatedMap_continuous and fat_cone_cover. Promote D3/D4/D5 for the unrooted assertions: finite_diary_ramsey_exact and souslin_diary_ramsey_exact, with parameter_cone and parameter_continuous, compiled and passed audit. In particular, the exact unrooted Ramsey theorems do not import the rooted copy-space transfer or A.3(2). The relative-domain rooted endpoints are still pending under F5/F7; the exact general source synchronization interface D2 still awaits checking.
- TailAgreement.normalized_tail_eq_of_approx and CopyPullback.pullback_copy/pullback_approx also passed. Fix the next blocker NormalizedAction: give the absolute image of tailNodes an explicit typed equality, package the action on absolute words in hval, fix the indentation of the membership proof and use hval in the image and root equations. These repairs retain the original theorem statements. GeneralRecompression: use a typed calc for monotonicity and strict increase, transport a membership by the set equality without rewriting the subtype, give the four if guards explicitly, and use congrArg on the induction hypothesis rather than rewriting through shape/relativeShape aliases. LevelStructure: remove two redundant rfl after getElem_ofFn. Proactively make the terminal empty-level argument in RootedTraceSource use an explicit length bound. No claim of validation of these fixes until the next build.
- 36/36 implemented (100%); 30/36 verified (83.3%). The six remaining obligations are A5/A7, B3, D2, F5/F7. In particular the main diary Ellentuck endpoint and rooted relative-domain Ramsey theorem are not yet kernel verified, even though the base and independent unrooted theorems are. Manual inspection only; no independent referee agents or local Lean. One batch.

## Thirty-ninth joint batch: level structure verified, cone construction repairs and presentation bridge

- Exact head fbb7cb38d1aa259e2dd981f27699cec919416308, run 46202854124: LevelStructure (lexWordOrder, coordinateWordOrder, coded_le_lex, coordinate_le_lex, coded_le_coordinate, compatible_order_cases, boring_extension_iff, nonexpansive_iff_preservesPath, nonexpansive_full_levelIso and full_boring_iff_nonexpansive) passed. The mixed transitivity laws in WordOrder were already checked. Promote A5/A7. GeneralRecompression passed (including general_shape_subset_transfer), but B3 still needs the GeneralShapeMaps endpoint. NormalizedAction and TransferCopies passed (normalizedAction_family, normalized_then_replace, exists_transferCopy, transferCopy_spec). No promotion of F5/F7.
- Three failing module targets: GeneralShapeMaps (projection name shadowing raw compatible in PairRelations namespace, irreflexivity rather than Iff.rfl for a pair of equal leaves), RootedTraceSource (unfold membership in the short-length predicate), TransferConstruction (MMap.map/mem are the actual upstream fields, not val/property; explicit approximation equality before rewriting HasDepth). Repair all reported errors. Use the same explicit equality in DiaryRamseyTransfer to avoid the same downstream error, and simp only for the two stem/tail splice cases. Statements unchanged.
- CopyTopology and CopyPresentation make explicit the presentation equivalence already used in the manuscript. SetCopies is the literal family of subsets with the prescribed compressed type, with range bijection and preservation of reduction. The shape-copy equivalence and topology bridge use exactly the existing finite-witness theorem: each recorded approximation depends on finitely many leaf evaluations, and each leaf depends on its next approximation. The two topologies are therefore homeomorphic. This additional presentation code awaits compilation and is independent of A4. No new obligation is counted for this refinement of the existing representation interface.
- 36/36 implemented (100%); 32/36 verified (88.9%). Four obligations remain B3, D2, F5, F7. All new edits and the final rooted Ramsey endpoints await kernel verification. No independent referee agents or local Lean available; manual inspection only. One joint push.

## Fortieth joint batch: main theorem kernel-verified

- Exact head 446ed704ef6a58a8b0b6dbd4e2e7649c9a1332e0, run 46203448175, job 141160629992: compiled `GeneralShapeMaps`, `RootedTraceSource`, `TransferConstruction`, `CopyEllentuck` and `MainTheorem`. The exact-head per-module axiom audit succeeded, and the proof-placeholder check succeeded. In particular `ShapePreserving.general_comp`, `RootedWord.rooted_synchronisation`, `CodedPoset.splice_full_conclusion`, `CopySpace.concreteTransfer_of_replacement`, `CopySpace.concrete_pigeonhole`, `CopySpace.ellentuck_of_compatible_base`, and `DoubledCode.exists_poset_diary_ramsey_space` depend only on propext, Classical.choice and Quot.sound. Promote B3/D2/F5/F7. All 36 original obligations are verified (100%); implementation is also 100%. This is the main theorem, not merely a version conditional on A4, subdiary, or base existence.
- The overall run was RED: the two additional modules `CopyPresentation` and `DiaryRamseyTransfer` did not compile, so the aggregate-import audit was skipped. These are additional presentation and local Ramsey endpoints, not dependencies of the verified main theorem. Do not claim the full target is green, or the independent rooted finite/Souslin theorem checked, until the next audit. The exact independent *unrooted* finite/Souslin theorem has already passed.
- Fix CopyPresentation: make the product-map continuity and evaluation types explicit, type the equality of recorded leaf approximations before applying leafApprox_eq_values, and install the two topologies locally before constructing the Homeomorph. Fix DiaryRamseyTransfer: change the coordinate-continuity goal to its explicit fat-tree/approximation topology and apply continuous_def.mpr instead of rewriting a dependent product composition. These repairs await CI. No change to the kernel-verified main theorem dependency path. Defer deduplicating the same-target rooted transfer construction until the whole target is green, to preserve the audited proof path in this batch.
- Additional endpoints tracked separately from the fixed 36-unit baseline: `CopySpace.shapeCopyHomeomorph`, `CopySpace.rooted_finite_ramsey_local`, `CopySpace.rooted_souslin_ramsey_local` are implemented, but not yet kernel-audited. The full-target combined import and no-placeholder audit remains a release gate. Manual adversarial inspection only; independent referee agents and local Lean compilation unavailable.

### Complete baseline audit and strengthened characterization

- Exact head `c67bd3414a29e5e8bede2767acbe821c8c96cd48`, [run 46204041449](https://github.com/janhubicka/lean-all-those-big-Ramsey-degrees/actions/runs/46204041449), is green, including full build, placeholder check, exact-head allowed-axiom audit and combined imports. This verifies the additional `CopySpace.shapeCopyHomeomorph`, `CopySpace.copy_approx_finiteDetermination`, `CopySpace.setCopyEquiv`, `CopySpace.rooted_finite_ramsey_local` and `CopySpace.rooted_souslin_ramsey_local` interfaces. All baseline release gates are closed at that revision.
- The new characterization batch `fc1a6dc5f720a548f61af4f36aee97e292c45c7c` pins the abstract library to `7441b5c1da410d3c2e5bffcf275d3864e3b4ab01`, whose [full CI](https://github.com/janhubicka/lean-ramsey-space-todorcevic/actions/runs/46238772571) is green. Its textbook regression checks prove both equivalences for arbitrary sets. The additional application obligation is the two concrete characterization endpoints in CopyEllentuck and MainTheorem, including their transitive axiom audit. Implemented and kernel-verified, including the full target build, placeholder rejection, per-module and combined-import axiom audits, in [run 46238857590](https://github.com/janhubicka/lean-all-those-big-Ramsey-degrees/actions/runs/46238857590). Keep this strengthening separate from the 36 verified baseline units rather than retroactively changing the denominator.

**Final characterization milestone:** Both `CopySpace.ellentuck_characterization_of_compatible_base` and `DoubledCode.exists_poset_diary_ellentuck_characterization` use exactly `propext`, `Classical.choice`, and `Quot.sound`, as checked in job 141270874258 at exact source revision `fc1a6dc5f720a548f61af4f36aee97e292c45c7c`. Original 36/36 obligations verified; additional presentation, rooted transfer, and full Ellentuck characterization gates verified. All proof obligations in this ledger are closed. The manuscript's main characterization marker is pinned to this revision.
