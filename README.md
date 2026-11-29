# Poset-diaries and fat trees — Lean validation

Dedicated branch `poset-diaries-fat-trees` of All those big Ramsey degrees.
The source is [poset-diaries-fat-trees.tex](https://github.com/janhubicka/All-those-big-Ramsey-degrees/blob/main/poset-diaries-fat-trees.tex), initially audited at `43c862790a9cea38717f1e59fa4230b325a1a19e`. All older source files remain in Git, but this branch's Lake target and CI are isolated.

## Build and review

Use Lean `v4.35.0-rc3`. Run `lake update` on a fresh checkout without a lockfile, `lake exe cache get`, then `lake build PosetDiariesFatTrees`.
The root target imports the relevant external theorem modules via `PosetDiariesFatTrees.Upstream` so the same cached build compiles them. Then run `lake env lean PosetDiariesChecks.lean`.
CI uses a single job and cached mathlib; do not push per lemma. See [validation ledger](POSET-VALIDATION.md) for individual obligations, percentages and dependency risks.

## Interface index

| Module | Interface |
|---|---|
| `PosetDiariesFatTrees.WordDistance` | `Letter`, `LevelWord`, `delta`, `delta_self`, `delta_triangle`, `delta_zero_iff`, `Nonexpansive` |
| `PosetDiariesFatTrees.BoringExtension` | `extensionNat`, `extensionNat_agrees`, `extensionNat_nonexpansive`, `exists_nonexpansive_extension` |
| `PosetDiariesFatTrees.Upstream` | targeted imports of the external finite/Borel successor and abstract Ellentuck theorems and mathlib order-language API |
| `PosetDiariesChecks.lean` | source and upstream declaration dependency audit |
| `WordOrder` | `Word`, `wordPrec`, `wordLE`, `codedWordOrder`, `wordPrec_take_right/left`, `coordLE`, `compatible`, `lexLT` |
| `ShapeCoordinates` | root retention, copied coordinates, non-expansiveness of suffix projections |
| `GapDuplication` | `RootedWord.duplicate`, `isometric_m3` (audited) |
| `GapDeletion` | `deletionMap`, `shape_distance_ge`, `deletion_isometric` |
| `FatComposition` | `compositionBase`, `aligned_partialMap`, `associatedMap_of_aligned_rows` |
| `FatConeCover` | `exists_composition_row`, `fat_cone_cover` (pending check) |
| `FatRows` | `rowExtension_child`, `mergeRows`, `mergeRows_reduces` (pending check) |
| `BlockInsertion` | `extend_image_letter`, `exists_block_insertion` (audited) |
| `InsertionDescription` | `HasInsertionData`, `isometric_iff_insertionData`, `image_cut_isometric` |
| `RootedMonoid` | `factor_last_gap`, `isometric_m2`, `isometricSMTree` (audited) |
| `GapInsertion` | `wordDelta_insert`, `RootedWord.gapMap`, `gap_isometric`, `gap_skipsOnly` (pending check) |
| `WordMetric` | list/tuple distance agreement, projection, `compatible_lex_pair_cases`, and identity/composition/fusion of `RootedWord.isometricMaps` |
| `SandwichExtension` | `OneType.HasBounds`, `relations_from_bounds`, `fresh_from_bounds`, `realize_over_bounded_domain` (finite control of infinite domain) |
| `TypeTransfer` | `OneType.imageType`, `realize_over_embedding`, `extend_finite_embedding` |
| `LevelBridge` | finite-coordinate/list comparison and `boring_word_pair_iff` |
| `WordBlocks` | `wordPrec_append_iff`, `rooted_framed_prec_iff`, `block_sandwich` |
| `LevelPairs` | `levelCompatible_iff_delta`, `compatible_pair_cases`, `compatible_pair_invariants`, `boring_pair_iff` |
| `RootedWords` | `rootedConeEquiv`, `RootedWord.absolute_prefix`, absolute-word length |
| `AppendDistance` | `delta_snoc`, `delta_snoc_eq_iff`, `delta_snoc_nonexpansive` |
| `DiaryEvents` | `prefixClosure`, `level`, four event predicates, `IsDiary` |
| `RootedTree` | `RootedWord`, prefix partial order, `LevelTree`, `sTree` |
| `OneTypes` | `OneType`, `extensionOrder`, `ofPoint`, `Realizes`, `OnePointExtensionProperty` |
| `Shapes` | `LevelIso`, `Interesting`, `relativeShape`, `shapeType`, `ShapePreserving`; lifting remains open |
| Planned RootedMonoid / Synchronisation | concrete `STree`, `SMTree`, lifting and rooted synchronisation |
| Planned TypeComplete / RootedAmalgamation | finite types, existence and hereditary completeness, bounding words |
| Planned CopySpace / Ramsey | concrete approximations, A1–A4, closedness, finite/Borel and Ellentuck endpoints |

## Reused libraries (pinned)

* mathlib `5bd58ac291422a21f412ae354c91e7d172255a2c`: `Mathlib.ModelTheory.Order`, `Fraisse`, `Basic`, `PartialEquiv`; use order embeddings for combinatorial posets, connect them to `Language.order` for age/homogeneity. No duplicate first-order language API.
* lean-successors `3f5cbbb7342ba884420199737c431d57e0748df8`: `LevelTree`, `STree`, `ShapeMap`, `SMTree`; `shapePreservingRamsey`, `FatTree.associatedMap_ofShapeMap`, `fatImageHomogeneous_of_BaireFibres`. The last needs the concrete Borel-to-Baire pullback.
* lean-ramsey-space-todorcevic `bb29d1f3f36ff37a35857247ca9fae581fa1fa43`: same revision as the successor dependency; `ApproximationSystem`, `Finitization`, `AbstractRamseySpace.ofPublishedAxioms`, `abstractEllentuck_textbook`.

The per-module CI audit generates `poset-diaries-audit.json`. It checks only modules built from the exact checkout, even when another module fails. Only exact-statement, successful kernel-checked and dependency-audited results receive a verified manuscript marker. A relative proof explicitly lists its premises. The audit on 16d831e6b511abfe26675c185cd4423964b9d911 (run 46168289118) verifies the first eight ledger obligations. The remaining local proof error and new gap insertion proofs are not yet checked.

The revised manuscript isolates `lem:rooted-transfer` and `thm:rooted-silver` from the diary amalgamation axiom. See `POSET-VALIDATION.md` for the finite-leaf-witness continuity/closedness shortcut and the new metric Souslin transfer obligation.

### Rooted pigeonhole path

| Module | Interface |
|---|---|
| `FiniteTransfer` | `finiteSubspaceColouring`, `finiteMonoidColouring`, `rootedFiniteTransfer` (conditional transfer) |
| `FiniteLeafWitnesses` | `CompleteCut`, `finite_leaf_witnesses`, `leafApprox_finiteDetermination` |
| `PrefixSynchronisation` | `exists_cone_extension`, `prefix_pigeonhole`, `synchronise_intervals` |

`FiniteTransfer` and `FiniteLeafWitnesses` passed the audit on b0ed05f1a04dd1a4f64ad0e4d82ac84b6f18b465; `PrefixSynchronisation` is being repaired. Concrete diary factorisation is not yet established.

| Module | Interface |
|---|---|
| `TripleRepetition` | `RootedWord.tripleMap`, `triple_mem`, `triple_prec_iff` |
| `PrefixDistances` | `wordPrec_iff_prefixDistances`, `source_prefixDistances`, `target_prefixDistances`, `isometric_prec_iff` |

`PrefixDistances` and `PrefixSynchronisation` passed the audit at 3db64dab7a24cd4500c1713e592f975de9803be0. `TripleRepetition` has two local errors corrected, pending the next build.

| Module | Interface |
|---|---|
| `MetricRelations` | `isometric_lex_iff`, `isometric_wordDelta`, `isometric_compatible_iff` |
| `LevelTransport` | `absoluteLevelEquiv`, `cutLevelMap_bijective`, `cutLevelIso` |
| `InterestingTransport` | `skipped_not_interesting`, `copied_interesting_iff`, `interesting_image_iff` |

`MetricRelations`, `LevelTransport`, `InterestingTransport` and `FatConeCover` passed the audit at db5125960ef398a4fcd9edd3ce4c76728ae35cc8.

| Module | Interface |
|---|---|
| `CompressionTransport` | `relativeShape_retained`, `retained_image`, `relativeShape_isometric` |
| `InsertionConstruction` | `InsertionScheme.toShapeMap`, `toShapeMap_mem` |
| `PartialLifting` | `PartialInsertion.exists_gap_extension`, `exists_isometric_extension` |

New declarations await compilation and audit. `PartialInsertion` is the sufficient-data interface; deriving it from compressed diary equality remains open.

### Converse lifting

The compression identity and triple repetition passed the audit at
`1ee33e782e2c7f79e2b9c126997ec39a8c4d266e`.

| Module | Main interface |
|---|---|
| BoringLevels | `boring_parent_eq`, `boring_level_distance` |
| CompressionDistance | `compressed_prefix_isometry`, `skipped_letter_nonexpansive` |
| InterestingEnumeration | `interestingHeight`, `compression_at_interesting_cut` |
| ConverseLifting | `RootedWord.lift_compressed` |

The converse-lifting endpoint is written and pending compilation/audit.

### Selected levels of synchronised trees

| Module | Main interface |
|---|---|
| SyncWitnesses | `sibling_witness`, `comparison_witness`, `inversion_witness` |
| SynchronisedLevels | `Synchronised`, `exists_synchronised`, `selectedLevelIso` |

The new selected-level comparison proofs are pending compilation and
audit. The interval event-counting argument is separate.

### Interval accounting

`BoringLevels` passed the audit at `4c38edbba339c5202f2f9aaec1104613b5cf0c2b`.

| Module | Main interface |
|---|---|
| WordDeltaAppend | `wordDelta_append_letter` |
| RelationEvents | `Resolved`, `newlyResolvedPairs`, `event_newlyResolved`, `relation_unique_of_subsingleton_newlyResolved` |
| EventCardinality | `traceStep`, `traceStep_leaf_iff`, `interval_card_balance` |
| EventPairEffects | `newPerp_pair_unique`, `newPrec_pair_unique` |
| IntervalRelations | `splitEvent_no_new`, `traceStep_no_new`, `newlyResolved_detects_event` |

The new interval proof code is pending compilation and audit. The
selected-level/terminal-pair comparison and exact shape endpoint
remain to be joined.

### Endpoint transport

`PartialLifting`, `SyncWitnesses`, `WordDeltaAppend`, and
`RelationEvents` passed their audits at
`c5740f0e25a638006aa5dfd7afa7d99c558e8f41`.

| Module | Main interface |
|---|---|
| EndpointComparison | `levelAncestor`, `boundaryNew_equiv`, `InteriorLeavesResolved`, `newlyResolved_boundary` |
| SourceBoundary | `boundaryNew_empty_nonrelation`, `boundaryNew_perp_subsingleton`, `boundaryNew_prec_subsingleton`, `interval_relation_count` |

The interval-count endpoint is conditional on the ancestor and
interior-leaf comparison, and awaits compilation/audit.

### Selected interval counts

`CompressionDistance`, `EventCardinality` and `EventPairEffects`
passed exact-head audits at `2e4be4137c8ed2225ec74930b16cd4d7a8907fc6`.

| Module | Main interface |
|---|---|
| SynchronisedBoundaries | `selectedLevelIso_ancestor`, `selectedInteriorLeavesResolved`, `selected_relation_count` |
| SelectedCardinality | `selectedLeafSet_eq`, `selected_leaf_count`, `selected_split_count` |
| EventLabelTransport | `LevelIso.splitLetter_eq`, `perpLetter_eq`, `precLetter_eq` |
| TraceInteresting | `traceStep_interesting_iff`, `traceStep_retains` |

These new modules await Lean checks. The final exact synchronisation
statement is not yet established.

### Compression and the subdiary bridge

| Module | Main interface |
|---|---|
| UnrootedLifting | `compression_level_injOn`, `compression_injOn`, `exists_unrooted_lift`, `shapeType_subset_transfer`, `subdiary_of_diary_type` |
| IntervalTrace | `interval_nonboring_count`, `selected_interesting_count` |
| TraceCompression | `compression_constant_interval`, `compression_one_interval`, `compression_of_selected_intervals` |

New modules await CI. The subdiary bridge explicitly depends on the
literal-diary subdiary theorem; the interval compression theorem
explicitly requires equality of retained letters and the final cut
condition. These are not yet the completed concrete synchronisation.

### Literal traces and isolation of the interesting step

The converse lift, compression subset transfer, selected-level
isomorphisms and all three selected event counts passed the audit
at `44735147e04ada03d3398cf45f8e997441926890`.

| Module | Main interface |
|---|---|
| StepTransport | `LevelIso.RespectsChildren`, `LevelIso.transport_event` |
| AmbientTrace | `copied_child_prefix_iff`, `copied_event`, `exists_image_trace` |
| DiaryTrace | `exists_literal_trace`, `exists_trace_of_diary_type`, `exists_trace_of_subset_diary_type` |
| BoringIntervals | `boring_interval_iso`, `isolate_interesting_step` |

The new modules await verification. The external literal subdiary
theorem is a premise of the subset endpoint, not an axiom.

### Exact letters and relative compression

| Module | Main interface |
|---|---|
| `StepRigidity` | `split_step_letters`, `RelationStepData`, `relation_step_letters`, `diary_step_letters` |
| `SynchronisedCompression` | `Synchronised.J_injective`, `selected_interval_letter`, `selected_relativeShape`, `exists_rooted_compression` |

The new endpoint recovers exact relative shapes for a single rooted map, uniformly over source families with literal traces. The external literal-diary subset theorem is an explicit premise of `exists_rooted_compression`. Source trace construction from the manuscript's hypotheses and the prefix-splicing conclusion still have to be connected. All new declarations await kernel checks. The three failures from run 46183128174 are repaired in the same batch.

### Concrete Ellentuck instantiation

| Module | Main interface |
|---|---|
| `CopyApproximations` | `Copy`, `Approx`, `approximationSystem` (literal recorded leaf/prefix pairs, A.1) |
| `CopyFinitization` | `finitePair`, `finitization`, `depth_terminal` (A.2) |
| `CopyClosed` | `shape_eq_of_approx`, `closed_of_completeCuts` (conditional on hereditary complete cuts and comparison preservation) |
| `CopyEllentuck` | `ellentuck_of_concrete_axioms` (pinned `RamseySpace.abstractEllentuck_textbook`, with exact A.3.1, A.3.2, A.4 premises) |

The source of truth for the abstract theorem is the pinned `lean-ramsey-space-todorcevic`; no duplicate Ellentuck proof. Copy points use the length-increasing enumeration with exact pointwise compression to the fixed diary. Connecting these enumerated points to the manuscript's set-of-leaves presentation and proving the complete-cut hypotheses remain explicit obligations. A.1/A.2 implementations await checks; the closedness and final endpoint are conditional, not credited as finished. The previous exact-head audit checked TraceInteresting and BoringIntervals; StepTransport, IntervalTrace and TraceCompression have local repairs in this batch.

### Shape maps and hereditary type-completeness

| Module | Main interface |
|---|---|
| `ShapeMaps` | `shape_prec_iff`, `shape_length_lt_iff`, `ShapePreserving.unique_of_range`, `exists_of_shapeType_eq`, `comp` (compatible ranges) |
| `CopyHereditary` | `exists_copy_of_shapeType`, `copy_range_injective`, `copy_preservesPrec`, `completeCut_copy`, `copy_leaf_gap`, `completeCut_card` |
| `CopyClosed` | `closed_of_baseCuts` (derives the hypotheses on every copy from the base alone) |

The concrete endpoint now takes the base's complete comparison-signature cuts, rather than requiring hereditary completeness as a premise. The equality of the enumerated and set-of-leaves presentations is implemented. The base type construction and identification of signatures with all abstract one-point types remain to be joined. The new modules and repaired downstream CI errors await compilation. B3 remains open for the broader assertion on arbitrary (not assumed compatible) target families.

### Countable extension and the actual type-complete level

| Module | Main interface |
|---|---|
| `CountableExtensions` | `extend_bounded_embedding`, `extend_over_sequence`, `extend_finite_over_sequence` |
| `RootedUniversality` | `universal_fixing_shortLeaves`, `rooted_universality` |
| `RootTypes` | `rootType_surjective`, `rootType_bijective_of_card`, `uniqueRootTypes_iff_card` |
| `CopyPoset` | `copy_orderIso_exists`, `copy_extensionProperty`, `copy_typeComplete`, `completeCut_of_typeComplete` |
| `CopyClosed` | `closed_of_typeCompleteBase` (actual type-complete cardinality hypothesis) |

The finite-control extension recursion now works over an infinite initial domain, with repeated enumeration entries harmless. The remaining E5-specific task is the finite bounding set for the framed words. Rooted universality extends the identity on short leaves to the whole coded word poset, and uniqueness of the root type forces cone preservation. The abstract Ellentuck endpoint uses the manuscript's literal type-complete level condition and one-point extension property, with A.3.1, A.3.2, A.4 still explicit premises. The abstract generic-poset construction and type-complete base diary remain open. New proofs await compilation and the fixed per-module audit.

### Rooted amalgamation

| Module | Main interface |
|---|---|
| `ProtectedBounds` | `protected_long_form`, `protected_bounds`, `CodedPoset.protected_stageControls` |
| `RootedAmalgamation` | `embed_protected`, `extend_protected`, `fixed_embedding_root`, `encodeForest_prec_iff`, `rooted_amalgamation` |

The finite control set contains every old word of length at most two more than the new framed word, and every previously added word. The new endpoint fixes the short leaves, respects all large root cones, and sends the smaller rooted forest into the prescribed smaller target. Its hypotheses are the one-point extension properties and unique root types/no leaves at the cut; joining the exact type-complete base and ordinary A.3.2 remains separate. The new modules await audit. The A.1 and A.2 modules passed their exact-head audits on 3b27f32657e8409786d3b068712592ecae2f9825, as did the event-letter and literal trace modules. The three failing downstream modules have repairs in this batch.

### Concrete amalgamation axioms and finite pigeonhole interface

| Module | Main interface |
|---|---|
| `CodedOrder` | scoped coded-word `LE`, `LT`, `PartialOrder`; `le_def`, `lt_def` |
| `PrefixSplicing` | `splice_level_below`, `shape_split_root`, `splice_shape` |
| `RootedReplacement` | `RootedReplacement`, `exists_replacement` (protected root cones) |
| `CopySplicing` | `splice_copy`, `splice_approx`, `stem_cones_of_leFin` |
| `CopyAmalgamationAxioms` | `DiaryBase`, `LiteralSubdiary`, `replacement_between`, `amalgamation_nonempty`, `amalgamation_refine` |
| `CopyPigeonhole` | `LeafFinitary`, `ConcreteTransfer`, `finite_approx_dependence`, `pigeonhole_of_transfer` |
| `CopyEllentuck` | `ellentuck_from_pigeonhole` (concrete A.3 supplied; A.4 still a premise) |

The coded-poset scope is deliberately not global: the list order and the rooted prefix order are different relations. The latest completed audit checked the exact rooted relative-compression endpoint, the countable extension recursion, and the enumerated copy representation/hereditary comparison signatures. Its only reported build errors were coded-order instance mismatches in RootedUniversality; all dependent files were consequently unbuilt. The new splicing and A.3 proofs are conditional on the explicit literal-subdiary premise, with the actual base type-completeness hypotheses. The remaining concrete A.4 task is constructing the transfer and proving its all-copy cone containment. These interfaces are pending compilation and axiom audit.

### Normalized tails and concrete rooted transfer

| Module | Main interface |
|---|---|
| `NormalizedTails` | `normalizedNode`, `lift_normalized`, `normalized_fixed` |
| `TailAgreement` | `compressed_cut_length`, `normalized_tail_eq_of_approx` |
| `CopyPullback` | `pullback_copy`, `pullback_approx` |
| `NormalizedAction` | `normNode_lift`, `normalizedAction_family`, `normalized_then_replace` |
| `TransferCopies` | `splice_copy_from_relative`, `transferCopy`, `transferCopy_spec` |
| `TransferConstruction` | `concreteTransfer_of_replacement`, `concrete_pigeonhole` |
| `CopyEllentuck` | `ellentuck_of_diaryBase` (base existence data and literal subdiary premise) |

Normalize the reference tail by retaining its actual root and compressing the suffix. Every pullback of a subcopy in the cone with the smaller stem has exactly the same normalized tail, so one ambient rooted map lifts it, giving the required factorization. No lexicographic rebasing map is needed. The pointwise parameter map uses a single evaluation of the monoid map per leaf, and the full approximation's finite dependence follows from finite leaf witnesses. The complete A.4 code is new and uncompiled. The endpoint still assumes the explicit literal-subdiary result and type-complete base data, not their existence proofs. In the preceding CI, the coded-order scope fixed RootedUniversality and RootTypes, and ProtectedBounds passed. E4 is now verified; the CopyPoset isomorphism coercions and PrefixSplicing final simplification are repaired here.

### Generic poset, doubled coding and subdiary restriction

| Module | Main interface |
|---|---|
| `AllTypeExtension` | `allExtensionOrder`, `extendType`, `allExtension_realizes_subtype` |
| `GenericPoset` | `stage`, `stageEmbedding`, `extensionProperty`, `enumeration` |
| `DoubledCode` | `code_prec_iff`, `code_prefixAntichain`, `code_compatible`, `activeRows_level` |
| `DoubledTypes` | `activeType_bijective`, `even_level_without_leaf`, `code_related_to_active`, `even_level_card` |
| `TraceCompressionDiary` | `event_kind_unique`, `trace_compression`, `shapeType_diary_of_trace` |
| `RestrictTrace` | `boring_of_parent_bijective`, `restrict_trace`, `compatible_subdiary` |
| `CopyEllentuck` | `ellentuck_of_compatible_base` (only the actual base existence data) |

A concrete countable poset is constructed by iterating simultaneous realization of all one-point types over finite labelled stages. The doubled coding preserves and reflects the poset, is a compatible antichain, and at each even level the remaining prefixes after the unique leaf is removed are bijective with all abstract one-point types. The subsequent event refinement to the type-complete diary is not yet formalized. Subdiary restriction is implemented on compatible literal diaries; the needed compatibility of the compressed source family follows by ambient lifting. All downstream subdiary hypotheses have been narrowed to this version, so the new Ellentuck endpoint needs only DiaryBase and a point of the copy space. The stronger general claim that every literal diary is compatible remains separate (B6 open). The new modules are pending CI.

### Finite diary refinement

| Module | Main interface |
|---|---|
| `RefinementSelection` | `State`, `rank_lt`, `least_missing_perp_side`, `greatest_missing_prec_side` |
| `RefinementSteps` | `State.extend`, `State.score`, `Step`, `split_step` |
| `RefinementRelations` | `perp_step`, `prec_step` (distance bounds maintained) |
| `RefinementTermination` | `Complete`, `Path`, `finite_refinement`, `refine_next_level` |
| `LeafRefinement` | `leaf_parentState_range`, `refine_after_leaf` |

The finite refinement in Theorem 5.2 of the original diary paper now has proof code: split collisions, then resolve all missing perpendicularities (shortest lexicographic interval), then strict comparisons (longest interval). Each state maintains weak lex order and pointwise directed-distance upper bounds, and every step increases the sum of current distances. The path ends in an isomorphic level. At a leaf level the explicit neutral append on the surviving parents precedes the path, preserving its cardinality. The global assembly of these paths on the doubled tree and exact type-complete diary existence theorem remain open (E2). The preceding run verified closedness and rooted amalgamation; three downstream module errors are repaired in this batch.

### Coherent assembly and the existence endpoint

| Module | Main interface |
|---|---|
| `RefinementSchedule` | `Source`, `Frame`, `Bridge`, `frames`, `Path.event_at`, `exists_height_interval` |
| `AssembledDiary` | `imageLeaf`, `frame_level`, `intermediate_level`, `postLeaf_take`, `actual_event`, `imageLeaf_diary` |
| `TypeCompleteBase` | `refinedOrderIso`, `refined_gap`, `refined_typeComplete`, `exists_typeComplete_base`, `exists_poset_diary_ramsey_space` |

Consecutive source levels may refine to the same height. Leaf removal alone gives strict growth at source leaf levels, hence the heights are unbounded. The actual tree of the constructed leaves is identified with frame ranges and with truncations of the next frame inside each interval. The post-leaf prefix is exactly the earlier frame's image of the source prefix followed by X. Repeating a type over the preceding points, by realizing the type over the finite set including the point itself, proves there is no leaf at the cut immediately after the previous leaf. Equality of signatures implies equality of the source doubled rows and hence equality of refined prefixes at the cut. This gives the literal type-complete base and the existential Ellentuck endpoint, with no extra combinatorial premise. `DiaryBase` is now a proposition (all fields are propositions). Both endpoints are newly implemented, not yet verified. The independent unrooted finite/infinite transfer remains open.

### Independent finite and Souslin Ramsey transfer

| Module | Main interface |
|---|---|
| `SouslinTransfer` | `SouslinMeasurable`, `souslinMeasurable_isRamsey`, `FatTransfer.associatedMap_continuous`, `FatTransfer.fatSouslinHomogeneous` |
| `UnrootedRamsey` | `ShapeInto`, `parameter`, `pullback_shapeInto`, `parameter_cone`, `finite_diary_ramsey` |
| `DiaryRamseyTransfer` | `RootedWord.souslinMonoidColouring`, `UnrootedRamsey.souslin_diary_ramsey`, `CopySpace.rooted_finite_ramsey_local`, `CopySpace.rooted_souslin_ramsey_local` |

Souslin measurable sets are generated by opens, complement, countable unions and the Souslin operation. Continuous pullback preserves them. The upstream two-sorted Souslin theorem on the diagonal of the fat-tree approximation system gives Ramsey fibres. First rows determine carried-map evaluations, proving continuity from the fat Ellentuck topology to the pointwise monoid topology. The verified fat cone cover gives full monoid-cone homogeneity. The unrooted endpoints use compatible literal source diaries and a compatible target of diary type with the one-point extension property. The actual relative-domain rooted endpoints colour the neighborhood or its set of recorded finite approximations, not a larger domain. Neither transfer uses A.3(2) or the diary-space Ellentuck endpoint. The stronger unrestricted diary compatibility and exact source event/boring equivalence remain separate. These new modules are pending kernel verification. Latest completed audit passed compatible_subdiary, finite_refinement, refine_after_leaf and splice_copy. Repairs to GenericPoset, AssembledDiary and CopyAmalgamationAxioms are included.

### Literal diary compatibility, full levels and exact synchronization

| Module | Main interface |
|---|---|
| `DiaryCompatibility` | `diaryEvent_compatible`, `diary_level_compatible`, `diary_compatible` |
| `CompressionReflection` | `boring_pair_preserved`, `compressed_lex_at_cut`, `compressed_cut_reflect`, `shapeType_compatible_iff`, `diaryType_antichain`, `subdiary_of_type` |
| `LevelStructure` | `lexWordOrder`, `coordinateWordOrder`, `compatible_order_cases`, `boring_extension_iff`, `nonexpansive_iff_preservesPath`, `full_boring_iff_nonexpansive` |
| `RootedTraceSource` | `RootedTraceSource`, `trace`, `RootedWord.rooted_synchronisation`, `CodedPoset.splice_full_conclusion` |
| `CopyAmalgamationAxioms` | `replacement_self` (rooted universality, no protected amalgamation) |
| `DiaryRamseyTransfer` | `finite_diary_ramsey_exact`, `souslin_diary_ramsey_exact` |

Each literal event preserves pair compatibility on its next level. Compression reflects compatibility by induction up to each common prefix cut; at skipped levels the natural parent is the level isomorphism, and the definition excludes newly incompatible pairs. This removes the explicit compatibility and antichain assumptions from the unrooted target of diary type. Boring appendings on compatible levels and on the full ternary level are characterized by non-expansiveness; on the full level the directed path test uses two monotone unit steps. The exact rooted source permits events or non-expansive one-child steps only above the cut, and includes the finite last-leaf case. Prefix splicing gives the whole interesting-level decomposition. All these new interfaces await kernel checks. The remaining general shape-map composition/representation obligation concerns arbitrary incompatible families; no claim of full completion there. The same-target replacement now uses only rooted universality, even at the dependency level. Previous CI verified concrete A.3(1), A.3(2) and the global infinite diary assembly. Four failing modules repaired.

### General shape maps and independent base existence

| Module | Main interface |
|---|---|
| `CompatibilityBasics` | `compatible_of_commonCut`, `family_compatible_of_levels` |
| `BoringPairRelations` | `boring_pair_preserved`, `boring_pair_distance` |
| `GeneralPairCompression` | `PairRelations`, `compressed_relations_at_cut`, `compressed_level_relations` |
| `GeneralRecompression` | `compressionHeight`, `compressedLevelIso`, `boring_subset`, `interesting_at_compressionHeight`, `general_shape_subset_transfer` |
| `GeneralShapeMaps` | `shape_general_*_iff`, `ShapePreserving.general_comp` |
| `TypeCompleteBase` | `exists_typeComplete_base`, independent of the final Ellentuck invocation |
| `MainTheorem` | `DoubledCode.exists_poset_diary_ramsey_space` |

On an arbitrary incompatible family compression need not preserve the two directed distances. Instead preserve the two lex/strict/coordinate relations and the symmetric oriented compatibility test at every common prefix. At a retained level compatible old pairs have equal distances, and incompatible pairs remain incompatible under extension; at a skipped level use the natural parent isomorphism. This proves the general relation preservation and reflection. The compressed level of a subfamily is exactly the image of its level, with the compressed height counted before the original cut. Boring steps of the larger family restrict to boring steps of the smaller family. The compatibility disjunct at a retained step is transported with the actual parents. Hence the hereditary recompression identity and general composition follow. CompatibilityReflection is now a short corollary of the general pair theorem, not a second induction. All new proofs await kernel verification. The base existence file no longer depends on the downstream Ramsey endpoints. The audit script groups 12 compiled modules per invocation, checking every original axiom directive and falling back to isolated checks on any failure; #check modules remain isolated. Prior CI verified the countable generic poset and doubled coding, literal diary compatibility, and the fat-tree Souslin adapter. Four reported failing modules repaired. No changes to the allowed axiom set or clean-build policy.

### Independent Ramsey endpoints and finite regression test

| Module | Main interface |
|---|---|
| `MonoidSouslin` | `RootedWord.souslinMonoidColouring`, independent of diary-space axioms |
| `UnrootedSouslin` | `UnrootedRamsey.parameter_continuous`, `souslin_diary_ramsey` |
| `ExactUnrootedRamsey` | `finite_diary_ramsey_exact`, `souslin_diary_ramsey_exact` (literal diary hypotheses) |
| `DiaryRamseyTransfer` | Rooted finite and Souslin transfer only |

The finite compatible-diary Ramsey theorem, the normalized-tail lifting and the finite pigeonhole theorem conditional on a concrete transfer passed the exact-head axiom audit on b8a819c. The unrooted Souslin theorem and its literal-diary wrappers are now independent of the construction of the rooted copy-space transfer, allowing separate verification of C6 and D3–D5. The optional Python regression test `scripts/poset_diaries_shape_regression.py` checks every family of words of length at most two, all nested pairs, and the general compression assertions. It is a finite mathematical sanity check, not a kernel proof, and is not part of CI.

### Verification milestone (batch 38)

At exact head `51f3c87160dc0a68f458605bcb080f82496119fd` (run 46199588517), the batched audit passed `DoubledCode.exists_typeComplete_base`, `UnrootedRamsey.finite_diary_ramsey_exact`, `UnrootedRamsey.souslin_diary_ramsey_exact`, `RootedWord.souslinMonoidColouring`, the general common-prefix relation invariant, diary-type compatibility/reflection and subdiary restriction, and the normalized-tail agreement and pullback lemmas. The existential base theorem and both exact unrooted Ramsey theorems are verified independently of the final diary Ellentuck endpoint. The relative-domain rooted transfer and A4 still await checking. See the validation ledger for the six remaining obligations. Batch 38 repairs all reported errors without weakening statements.

### Set presentation and approximation topology

| Module | Main interface |
|---|---|
| `CopyTopology` | `CopySpace.approximationTopology`, shared by the rooted Ramsey theorem and the presentation bridge |
| `CopyPresentation` | `SetCopies`, `setCopyEquiv`, `shapeCopyEquiv`, `copy_approx_finiteDetermination`, `shapeCopyHomeomorph` |

The set presentation is explicitly equivalent to the unique length-increasing enumeration and the inclusion order is preserved. The shape-map presentation has the same topology: finite leaf determination makes every recorded approximation continuous in the pointwise topology, and each leaf is determined by its next recorded approximation. These new interfaces are pending CI. The homeomorphism is independent of the remaining concrete A4 proof. Exact head fbb7cb3 checked the level-order and full boring-extension interfaces, unrestricted hereditary recompression, normalized action and the construction of parameter copies. The latest repairs address only local elaboration issues in GeneralShapeMaps, RootedTraceSource and TransferConstruction. The shared approximation topology is now defined once.

### Main theorem validation milestone (batch 40)

At exact head [`446ed704ef6a58a8b0b6dbd4e2e7649c9a1332e0`](https://github.com/janhubicka/lean-all-those-big-Ramsey-degrees/commit/446ed704ef6a58a8b0b6dbd4e2e7649c9a1332e0), run [46203448175](https://github.com/janhubicka/lean-all-those-big-Ramsey-degrees/actions/runs/46203448175), the exact-head kernel and allowed-axiom audit verified `DoubledCode.exists_poset_diary_ramsey_space` (MainTheorem.lean) and all four concrete axioms, general shape-map composition, and exact rooted synchronisation. All 36 original ledger obligations are verified. The only axioms of the existential endpoint are `propext`, `Classical.choice`, `Quot.sound`. **The overall run is still red** because the additional presentation homeomorphism and independent relative-domain Ramsey transfer modules have local topology elaboration errors; their repairs are in batch 40, not yet checked. The exact unrooted finite and Souslin endpoints are already verified. Track the three extra endpoints and a green combined-import check as separate release gates, not by redefining the original 36-unit denominator. The main theorem proof path was not modified in batch 40.

### Full Ellentuck characterization

| Module | Main interface |
|---|---|
| `CopyEllentuck` | `CopySpace.ellentuck_characterization_of_compatible_base` |
| `MainTheorem` | `DoubledCode.exists_poset_diary_ellentuck_characterization` |

The pinned abstract Ramsey-space library now supplies the converse implications without any additional amalgamation or fusion arguments. The new endpoints give Ramsey iff Ellentuck Baire and Ramsey null iff Ellentuck meagre for every subset, in the Ellentuck topology (not the approximation topology). The previous endpoints remain intact. Both new endpoints and the upstream characterization/converse interfaces are included in the exact-head axiom audit; validation of this batch is pending.

### Complete baseline audit and strengthened characterization

- Exact head `c67bd3414a29e5e8bede2767acbe821c8c96cd48`, [run 46204041449](https://github.com/janhubicka/lean-all-those-big-Ramsey-degrees/actions/runs/46204041449), is green, including full build, placeholder check, exact-head allowed-axiom audit and combined imports. This verifies the additional `CopySpace.shapeCopyHomeomorph`, `CopySpace.copy_approx_finiteDetermination`, `CopySpace.setCopyEquiv`, `CopySpace.rooted_finite_ramsey_local` and `CopySpace.rooted_souslin_ramsey_local` interfaces. All baseline release gates are closed at that revision.
- The new characterization batch `fc1a6dc5f720a548f61af4f36aee97e292c45c7c` pins the abstract library to `7441b5c1da410d3c2e5bffcf275d3864e3b4ab01`, whose [full CI](https://github.com/janhubicka/lean-ramsey-space-todorcevic/actions/runs/46238772571) is green. Its textbook regression checks prove both equivalences for arbitrary sets. The additional application obligation is the two concrete characterization endpoints in CopyEllentuck and MainTheorem, including their transitive axiom audit. Implemented and kernel-verified, including the full target build, placeholder rejection, per-module and combined-import axiom audits, in [run 46238857590](https://github.com/janhubicka/lean-all-those-big-Ramsey-degrees/actions/runs/46238857590). Keep this strengthening separate from the 36 verified baseline units rather than retroactively changing the denominator.

**Final characterization milestone:** Both `CopySpace.ellentuck_characterization_of_compatible_base` and `DoubledCode.exists_poset_diary_ellentuck_characterization` use exactly `propext`, `Classical.choice`, and `Quot.sound`, as checked in job 141270874258 at exact source revision `fc1a6dc5f720a548f61af4f36aee97e292c45c7c`. Original 36/36 obligations verified; additional presentation, rooted transfer, and full Ellentuck characterization gates verified. All proof obligations in this ledger are closed. The manuscript's main characterization marker is pinned to this revision.
