import PosetDiariesFatTrees

-- audit-module: PosetDiariesFatTrees.WordDistance
#print axioms PosetDiariesFatTrees.coordinate_le_delta
#print axioms PosetDiariesFatTrees.delta_self
#print axioms PosetDiariesFatTrees.delta_le_two
#print axioms PosetDiariesFatTrees.delta_triangle
#print axioms PosetDiariesFatTrees.delta_zero_iff

-- audit-module: PosetDiariesFatTrees.BoringExtension
#print axioms PosetDiariesFatTrees.extensionNat_agrees
#print axioms PosetDiariesFatTrees.extensionNat_nonexpansive
#print axioms PosetDiariesFatTrees.exists_nonexpansive_extension

-- audit-module: PosetDiariesFatTrees.WordOrder
#print axioms PosetDiariesFatTrees.wordPrec_trans
#print axioms PosetDiariesFatTrees.wordLE_antisymm
#print axioms PosetDiariesFatTrees.codedWordOrder
#print axioms PosetDiariesFatTrees.wordPrec_take_right
#print axioms PosetDiariesFatTrees.wordPrec_take_left
#print axioms PosetDiariesFatTrees.coordLE_antisymm
#print axioms PosetDiariesFatTrees.wordPrec_coordLE_trans
#print axioms PosetDiariesFatTrees.coordLE_wordPrec_trans
#print axioms PosetDiariesFatTrees.wordPrec_lexLT
#print axioms PosetDiariesFatTrees.coordLE_lex_or_eq
#print axioms PosetDiariesFatTrees.compatible_prec_coordLE

-- audit-module: PosetDiariesFatTrees.AppendDistance
#print axioms PosetDiariesFatTrees.delta_snoc
#print axioms PosetDiariesFatTrees.delta_snoc_nonexpansive

-- audit-module: PosetDiariesFatTrees.DiaryEvents
#print axioms PosetDiariesFatTrees.IsDiary

-- audit-module: PosetDiariesFatTrees.RootedTree
#print axioms PosetDiariesFatTrees.RootedWord.sTree

-- audit-module: PosetDiariesFatTrees.OneTypes
#print axioms PosetDiariesFatTrees.OneType.extensionOrder
#print axioms PosetDiariesFatTrees.OneType.ofPoint
#print axioms PosetDiariesFatTrees.OneType.ofExtension_extension
#print axioms PosetDiariesFatTrees.OneType.extension_ofExtension

-- audit-module: PosetDiariesFatTrees.LevelPairs
#print axioms PosetDiariesFatTrees.delta_eq_two_iff
#print axioms PosetDiariesFatTrees.levelCompatible_iff_delta
#print axioms PosetDiariesFatTrees.levelPrec_iff_delta
#print axioms PosetDiariesFatTrees.compatible_pair_cases
#print axioms PosetDiariesFatTrees.compatible_pair_invariants
#print axioms PosetDiariesFatTrees.boring_pair_iff

-- audit-module: PosetDiariesFatTrees.RootedWords
#print axioms PosetDiariesFatTrees.RootedWord.absolute_prefix
#print axioms PosetDiariesFatTrees.rootedConeEquiv

-- audit-module: PosetDiariesFatTrees.WordBlocks
#print axioms PosetDiariesFatTrees.wordPrec_append_iff
#print axioms PosetDiariesFatTrees.rooted_framed_prec_iff
#print axioms PosetDiariesFatTrees.block_sandwich

-- audit-module: PosetDiariesFatTrees.LevelBridge
#print axioms PosetDiariesFatTrees.boring_word_pair_iff

-- audit-module: PosetDiariesFatTrees.Shapes
#print axioms PosetDiariesFatTrees.relativeShape
#print axioms PosetDiariesFatTrees.leaf_interesting

-- audit-module: PosetDiariesFatTrees.WordMetric
#print axioms PosetDiariesFatTrees.wordDelta_ofFn
#print axioms PosetDiariesFatTrees.delta_project
#print axioms PosetDiariesFatTrees.projection_nonexpansive
#print axioms PosetDiariesFatTrees.wordDelta_take_le
#print axioms PosetDiariesFatTrees.compatible_lex_pair_cases
#print axioms PosetDiariesFatTrees.RootedWord.isometric_id
#print axioms PosetDiariesFatTrees.RootedWord.isometric_comp
#print axioms PosetDiariesFatTrees.RootedWord.isometric_fusion

-- audit-module: PosetDiariesFatTrees.TypeTransfer
#print axioms PosetDiariesFatTrees.OneType.imageType_lower
#print axioms PosetDiariesFatTrees.OneType.imageType_upper
#print axioms PosetDiariesFatTrees.OneType.realize_over_embedding
#print axioms PosetDiariesFatTrees.OneType.extend_finite_embedding

-- audit-module: PosetDiariesFatTrees.Upstream
#print axioms SuccessorTree.SMTree.shapePreservingRamsey
#print axioms SuccessorTree.SMTree.FatTree.associatedMap_ofShapeMap
#print axioms SuccessorTree.SMTree.FatTree.fatImageHomogeneous_of_BaireFibres
#print axioms RamseySpace.abstractEllentuck_textbook
#print axioms RamseySpace.abstractEllentuck_characterization
#print axioms RamseySpace.baireMeasurableSet_ellentuck_of_isRamseyOnBasicNeighborhoods
#print axioms RamseySpace.isNowhereDense_ellentuck_of_isRamseyNullOnBasicNeighborhoods
#check RamseySpace.AbstractRamseySpace.ofPublishedAxioms
#check FirstOrder.Language.order
#check FirstOrder.Language.partialOrderTheory
#check FirstOrder.Language.IsFraisseLimit
#check FirstOrder.Language.IsUltrahomogeneous.extend_embedding

-- audit-module: PosetDiariesFatTrees.SandwichExtension
#print axioms PosetDiariesFatTrees.OneType.relations_from_bounds
#print axioms PosetDiariesFatTrees.OneType.fresh_from_bounds
#print axioms PosetDiariesFatTrees.OneType.realize_over_bounded_domain

-- audit-module: PosetDiariesFatTrees.GapInsertion
#print axioms PosetDiariesFatTrees.wordDelta_insert
#print axioms PosetDiariesFatTrees.RootedWord.gapMap
#print axioms PosetDiariesFatTrees.RootedWord.gap_isometric
#print axioms PosetDiariesFatTrees.RootedWord.gap_skipsOnly

-- audit-module: PosetDiariesFatTrees.ShapeCoordinates
#print axioms PosetDiariesFatTrees.RootedWord.shape_root
#print axioms PosetDiariesFatTrees.RootedWord.shape_copied
#print axioms PosetDiariesFatTrees.RootedWord.shape_copy_coord
#print axioms PosetDiariesFatTrees.RootedWord.suffix_projection_nonexpansive

-- audit-module: PosetDiariesFatTrees.GapDuplication
#print axioms PosetDiariesFatTrees.RootedWord.isometric_m3

-- audit-module: PosetDiariesFatTrees.GapDeletion
#print axioms PosetDiariesFatTrees.wordDelta_erase_le
#print axioms PosetDiariesFatTrees.insert_erase_restore
#print axioms PosetDiariesFatTrees.RootedWord.deletionMap
#print axioms PosetDiariesFatTrees.RootedWord.shape_distance_ge
#print axioms PosetDiariesFatTrees.RootedWord.deletion_isometric

-- audit-module: PosetDiariesFatTrees.RootedMonoid
#print axioms PosetDiariesFatTrees.wordDelta_triangle
#print axioms PosetDiariesFatTrees.RootedWord.factor_last_gap
#print axioms PosetDiariesFatTrees.RootedWord.isometric_m2
#print axioms PosetDiariesFatTrees.RootedWord.isometricSMTree

-- audit-module: PosetDiariesFatTrees.InsertionDescription
#print axioms PosetDiariesFatTrees.RootedWord.imageHeight_mono
#print axioms PosetDiariesFatTrees.RootedWord.HasInsertionData
#print axioms PosetDiariesFatTrees.RootedWord.isometric_iff_insertionData
#print axioms PosetDiariesFatTrees.RootedWord.image_cut_isometric

-- audit-module: PosetDiariesFatTrees.FatRows
#print axioms PosetDiariesFatTrees.RootedWord.rowExtension_child
#print axioms PosetDiariesFatTrees.RootedWord.mergeRows
#print axioms PosetDiariesFatTrees.RootedWord.mergeRows_reduces

-- audit-module: PosetDiariesFatTrees.BlockInsertion
#print axioms PosetDiariesFatTrees.RootedWord.extend_image_letter
#print axioms PosetDiariesFatTrees.RootedWord.exists_block_insertion

-- audit-module: PosetDiariesFatTrees.FatComposition
#print axioms PosetDiariesFatTrees.RootedWord.partialMap_interval
#print axioms PosetDiariesFatTrees.RootedWord.compositionCuts_strict
#print axioms PosetDiariesFatTrees.RootedWord.compositionBase_level
#print axioms PosetDiariesFatTrees.RootedWord.aligned_partialMap
#print axioms PosetDiariesFatTrees.RootedWord.associatedMap_of_aligned_rows

-- audit-module: PosetDiariesFatTrees.FatConeCover
#print axioms PosetDiariesFatTrees.RootedWord.compositionBase_isometric
#print axioms PosetDiariesFatTrees.RootedWord.exists_composition_row
#print axioms PosetDiariesFatTrees.RootedWord.fat_cone_cover

-- audit-module: PosetDiariesFatTrees.FiniteTransfer
#print axioms PosetDiariesFatTrees.finiteSubspaceColouring
#print axioms PosetDiariesFatTrees.finiteMonoidColouring
#print axioms PosetDiariesFatTrees.rootedFiniteTransfer

-- audit-module: PosetDiariesFatTrees.FiniteLeafWitnesses
#print axioms PosetDiariesFatTrees.finite_tail_witnesses
#print axioms PosetDiariesFatTrees.leafSignature_transport
#print axioms PosetDiariesFatTrees.prefix_of_type
#print axioms PosetDiariesFatTrees.finite_leaf_witnesses
#print axioms PosetDiariesFatTrees.leafApprox_finiteDetermination

-- audit-module: PosetDiariesFatTrees.PrefixSynchronisation
#print axioms PosetDiariesFatTrees.RootedWord.exists_cone_extension
#print axioms PosetDiariesFatTrees.RootedWord.prefix_pigeonhole
#print axioms PosetDiariesFatTrees.RootedWord.sync_prefix_persists
#print axioms PosetDiariesFatTrees.RootedWord.synchronise_intervals

-- audit-module: PosetDiariesFatTrees.TripleRepetition
#print axioms PosetDiariesFatTrees.repeatThree_delta
#print axioms PosetDiariesFatTrees.repeatThree_prec
#print axioms PosetDiariesFatTrees.RootedWord.tripleMap
#print axioms PosetDiariesFatTrees.RootedWord.triple_mem
#print axioms PosetDiariesFatTrees.RootedWord.triple_prec_iff

-- audit-module: PosetDiariesFatTrees.PrefixDistances
#print axioms PosetDiariesFatTrees.wordPrec_iff_prefixDistances
#print axioms PosetDiariesFatTrees.RootedWord.cut_pair_distances
#print axioms PosetDiariesFatTrees.RootedWord.source_prefixDistances
#print axioms PosetDiariesFatTrees.RootedWord.target_prefixDistances
#print axioms PosetDiariesFatTrees.RootedWord.isometric_prec_iff

-- audit-module: PosetDiariesFatTrees.MetricRelations
#print axioms PosetDiariesFatTrees.compatible_iff_wordDelta
#print axioms PosetDiariesFatTrees.lexLT_iff_prefixDistances
#print axioms PosetDiariesFatTrees.RootedWord.shape_reflect_prefix
#print axioms PosetDiariesFatTrees.RootedWord.isometric_lex_iff
#print axioms PosetDiariesFatTrees.RootedWord.isometric_wordDelta
#print axioms PosetDiariesFatTrees.RootedWord.isometric_compatible_iff

-- audit-module: PosetDiariesFatTrees.LevelTransport
#print axioms PosetDiariesFatTrees.compatible_level
#print axioms PosetDiariesFatTrees.RootedWord.absoluteLevelEquiv
#print axioms PosetDiariesFatTrees.RootedWord.cutLevelMap_bijective
#print axioms PosetDiariesFatTrees.RootedWord.cutLevelIso

-- audit-module: PosetDiariesFatTrees.InterestingTransport
#print axioms PosetDiariesFatTrees.interesting_iff_of_compatible
#print axioms PosetDiariesFatTrees.RootedWord.skipped_not_interesting
#print axioms PosetDiariesFatTrees.RootedWord.copied_interesting_iff
#print axioms PosetDiariesFatTrees.RootedWord.interesting_image_iff

-- audit-module: PosetDiariesFatTrees.CompressionTransport
#print axioms PosetDiariesFatTrees.relativeShape_retained
#print axioms PosetDiariesFatTrees.RootedWord.copiedIndex_letter
#print axioms PosetDiariesFatTrees.RootedWord.retained_image
#print axioms PosetDiariesFatTrees.RootedWord.relativeShape_isometric

-- audit-module: PosetDiariesFatTrees.InsertionConstruction
#print axioms PosetDiariesFatTrees.RootedWord.InsertionScheme.toShapeMap
#print axioms PosetDiariesFatTrees.RootedWord.InsertionScheme.toShapeMap_mem

-- audit-module: PosetDiariesFatTrees.PartialLifting
#print axioms PosetDiariesFatTrees.RootedWord.PartialInsertion.exists_gap_extension
#print axioms PosetDiariesFatTrees.RootedWord.PartialInsertion.exists_isometric_extension

-- audit-module: PosetDiariesFatTrees.BoringLevels
#print axioms PosetDiariesFatTrees.lex_permutation_eq_id
#print axioms PosetDiariesFatTrees.LevelIso.distance_pair
#print axioms PosetDiariesFatTrees.LevelIso.distance
#print axioms PosetDiariesFatTrees.boring_parent_eq
#print axioms PosetDiariesFatTrees.boring_level_distance

-- audit-module: PosetDiariesFatTrees.CompressionDistance
#print axioms PosetDiariesFatTrees.compressed_prefix_isometry
#print axioms PosetDiariesFatTrees.skipped_letter_nonexpansive

-- audit-module: PosetDiariesFatTrees.InterestingEnumeration
#print axioms PosetDiariesFatTrees.paddedPred_infinite
#print axioms PosetDiariesFatTrees.interestingHeight_strict
#print axioms PosetDiariesFatTrees.retained_at_interesting_cut
#print axioms PosetDiariesFatTrees.compression_at_interesting_cut

-- audit-module: PosetDiariesFatTrees.ConverseLifting
#print axioms PosetDiariesFatTrees.RootedWord.compressed_height
#print axioms PosetDiariesFatTrees.RootedWord.compressed_gap_inequality
#print axioms PosetDiariesFatTrees.RootedWord.lift_compressed

-- audit-module: PosetDiariesFatTrees.SyncWitnesses
#print axioms PosetDiariesFatTrees.RootedWord.sibling_witness
#print axioms PosetDiariesFatTrees.RootedWord.comparison_witness
#print axioms PosetDiariesFatTrees.RootedWord.inversion_witness

-- audit-module: PosetDiariesFatTrees.SynchronisedLevels
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.mu_prec_iff
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.mu_lex_iff
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.mu_coord_iff
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.selectedLevelIso
#print axioms PosetDiariesFatTrees.RootedWord.exists_synchronised

-- audit-module: PosetDiariesFatTrees.WordDeltaAppend
#print axioms PosetDiariesFatTrees.wordDelta_append_letter

-- audit-module: PosetDiariesFatTrees.RelationEvents
#print axioms PosetDiariesFatTrees.resolved_prefix_mono
#print axioms PosetDiariesFatTrees.resolved_iff_related_distinct
#print axioms PosetDiariesFatTrees.new_relation_children
#print axioms PosetDiariesFatTrees.terminal_resolution_witness
#print axioms PosetDiariesFatTrees.event_newlyResolved
#print axioms PosetDiariesFatTrees.no_relation_of_empty_newlyResolved
#print axioms PosetDiariesFatTrees.relation_unique_of_subsingleton_newlyResolved

-- audit-module: PosetDiariesFatTrees.EventCardinality
#print axioms PosetDiariesFatTrees.leafEvent_card
#print axioms PosetDiariesFatTrees.splitEvent_card
#print axioms PosetDiariesFatTrees.newPerpEvent_card
#print axioms PosetDiariesFatTrees.newPrecEvent_card
#print axioms PosetDiariesFatTrees.traceStep_leaf_iff
#print axioms PosetDiariesFatTrees.interval_card_balance

-- audit-module: PosetDiariesFatTrees.EventPairEffects
#print axioms PosetDiariesFatTrees.resolved_append_unrelated_iff
#print axioms PosetDiariesFatTrees.perpLetter_new_pair_of_coord
#print axioms PosetDiariesFatTrees.perpLetter_new_pair
#print axioms PosetDiariesFatTrees.precLetter_monotone_pair
#print axioms PosetDiariesFatTrees.newPerp_pair_unique
#print axioms PosetDiariesFatTrees.newPrec_pair_unique

-- audit-module: PosetDiariesFatTrees.IntervalRelations
#print axioms PosetDiariesFatTrees.newlyResolved_long
#print axioms PosetDiariesFatTrees.splitEvent_no_new
#print axioms PosetDiariesFatTrees.leafEvent_no_new
#print axioms PosetDiariesFatTrees.traceStep_no_new
#print axioms PosetDiariesFatTrees.newlyResolved_detects_event

-- audit-module: PosetDiariesFatTrees.EndpointComparison
#print axioms PosetDiariesFatTrees.boundaryNew_equiv
#print axioms PosetDiariesFatTrees.boundaryNew_empty_transfer
#print axioms PosetDiariesFatTrees.boundaryNew_subsingleton_transfer
#print axioms PosetDiariesFatTrees.newlyResolved_boundary
#print axioms PosetDiariesFatTrees.newlyResolved_subsingleton_of_boundary

-- audit-module: PosetDiariesFatTrees.SourceBoundary
#print axioms PosetDiariesFatTrees.boundaryNew_empty_nonrelation
#print axioms PosetDiariesFatTrees.boundaryNew_perp_subsingleton
#print axioms PosetDiariesFatTrees.boundaryNew_prec_subsingleton
#print axioms PosetDiariesFatTrees.interval_relation_count

-- audit-module: PosetDiariesFatTrees.SynchronisedBoundaries
#print axioms PosetDiariesFatTrees.leafEvent_resolved
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.selectedLevelIso_ancestor
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.J_in_interval_iff
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.selectedInteriorLeavesResolved
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.selected_relation_count

-- audit-module: PosetDiariesFatTrees.EventLabelTransport
#print axioms PosetDiariesFatTrees.LevelIso.splitLetter_eq
#print axioms PosetDiariesFatTrees.LevelIso.perpLetter_eq
#print axioms PosetDiariesFatTrees.LevelIso.precLetter_eq

-- audit-module: PosetDiariesFatTrees.SelectedCardinality
#print axioms PosetDiariesFatTrees.countEvents_one_of
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.selectedLeafSet_eq
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.selected_leaf_count
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.selected_split_count

-- audit-module: PosetDiariesFatTrees.TraceInteresting
#print axioms PosetDiariesFatTrees.traceStep_interesting_iff
#print axioms PosetDiariesFatTrees.traceStep_retains

-- audit-module: PosetDiariesFatTrees.UnrootedLifting
#print axioms PosetDiariesFatTrees.compression_length_at_leaf
#print axioms PosetDiariesFatTrees.compression_level_injOn
#print axioms PosetDiariesFatTrees.compression_injOn
#print axioms PosetDiariesFatTrees.RootedWord.exists_unrooted_lift
#print axioms PosetDiariesFatTrees.shape_subset_transfer
#print axioms PosetDiariesFatTrees.shapeType_subset_transfer
#print axioms PosetDiariesFatTrees.shapeType_pairwiseCompatible
#print axioms PosetDiariesFatTrees.subdiary_of_diary_type

-- audit-module: PosetDiariesFatTrees.IntervalTrace
#print axioms PosetDiariesFatTrees.countEvents_unique_of_one
#print axioms PosetDiariesFatTrees.interval_nonboring_count
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.selected_interesting_count

-- audit-module: PosetDiariesFatTrees.TraceCompression
#print axioms PosetDiariesFatTrees.compression_constant_interval
#print axioms PosetDiariesFatTrees.compression_one_interval
#print axioms PosetDiariesFatTrees.compression_of_selected_intervals

-- audit-module: PosetDiariesFatTrees.StepTransport
#print axioms PosetDiariesFatTrees.childrenBy_mem
#print axioms PosetDiariesFatTrees.LevelIso.transport_event

-- audit-module: PosetDiariesFatTrees.AmbientTrace
#print axioms PosetDiariesFatTrees.RootedWord.copied_child_prefix_iff
#print axioms PosetDiariesFatTrees.RootedWord.copiedLevelIso_respectsChildren
#print axioms PosetDiariesFatTrees.RootedWord.copied_event
#print axioms PosetDiariesFatTrees.RootedWord.exists_image_trace

-- audit-module: PosetDiariesFatTrees.DiaryTrace
#print axioms PosetDiariesFatTrees.diary_final_leaf
#print axioms PosetDiariesFatTrees.exists_literal_trace
#print axioms PosetDiariesFatTrees.exists_trace_of_diary_type
#print axioms PosetDiariesFatTrees.exists_trace_of_subset_diary_type

-- audit-module: PosetDiariesFatTrees.BoringIntervals
#print axioms PosetDiariesFatTrees.boring_interval_iso
#print axioms PosetDiariesFatTrees.isolate_interesting_step

-- audit-module: PosetDiariesFatTrees.StepRigidity
#print axioms PosetDiariesFatTrees.split_step_letters
#print axioms PosetDiariesFatTrees.relationStepData_of_labels_kind
#print axioms PosetDiariesFatTrees.relationStepData_of_event
#print axioms PosetDiariesFatTrees.relation_step_letters
#print axioms PosetDiariesFatTrees.diary_step_letters

-- audit-module: PosetDiariesFatTrees.SynchronisedCompression
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.J_injective
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.selected_interval_letter
#print axioms PosetDiariesFatTrees.RootedWord.Synchronised.selected_relativeShape
#print axioms PosetDiariesFatTrees.RootedWord.exists_rooted_compression

-- audit-module: PosetDiariesFatTrees.CopyApproximations
#print axioms PosetDiariesFatTrees.CopySpace.firstLeaves_eq_values
#print axioms PosetDiariesFatTrees.CopySpace.leafApprox_coherent
#print axioms PosetDiariesFatTrees.CopySpace.approximationSystem

-- audit-module: PosetDiariesFatTrees.CopyFinitization
#print axioms PosetDiariesFatTrees.CopySpace.finitePair_injective
#print axioms PosetDiariesFatTrees.CopySpace.lowerFinite
#print axioms PosetDiariesFatTrees.CopySpace.finitization
#print axioms PosetDiariesFatTrees.CopySpace.depth_terminal

-- audit-module: PosetDiariesFatTrees.CopyClosed
#print axioms PosetDiariesFatTrees.CopySpace.shape_eq_of_approx
#print axioms PosetDiariesFatTrees.CopySpace.closed_of_completeCuts
#print axioms PosetDiariesFatTrees.CopySpace.closed_of_baseCuts
#print axioms PosetDiariesFatTrees.CopySpace.closed_of_typeCompleteBase

-- audit-module: PosetDiariesFatTrees.CopyEllentuck
#print axioms PosetDiariesFatTrees.CopySpace.ellentuck_of_concrete_axioms
#print axioms PosetDiariesFatTrees.CopySpace.ellentuck_from_pigeonhole
#print axioms PosetDiariesFatTrees.CopySpace.ellentuck_of_diaryBase
#print axioms PosetDiariesFatTrees.CopySpace.ellentuck_of_compatible_base
#print axioms PosetDiariesFatTrees.CopySpace.ellentuck_characterization_of_compatible_base

-- audit-module: PosetDiariesFatTrees.ShapeMaps
#print axioms PosetDiariesFatTrees.shape_prec_iff
#print axioms PosetDiariesFatTrees.shape_prefix_iff
#print axioms PosetDiariesFatTrees.shape_length_lt_iff
#print axioms PosetDiariesFatTrees.ShapePreserving.injective
#print axioms PosetDiariesFatTrees.ShapePreserving.prec_iff
#print axioms PosetDiariesFatTrees.ShapePreserving.unique_of_range
#print axioms PosetDiariesFatTrees.ShapePreserving.exists_of_shapeType_eq
#print axioms PosetDiariesFatTrees.ShapePreserving.comp

-- audit-module: PosetDiariesFatTrees.CopyHereditary
#print axioms PosetDiariesFatTrees.CopySpace.exists_copy_of_shapeType
#print axioms PosetDiariesFatTrees.CopySpace.copy_range_injective
#print axioms PosetDiariesFatTrees.CopySpace.copy_preservesPrec
#print axioms PosetDiariesFatTrees.CopySpace.completeCut_copy
#print axioms PosetDiariesFatTrees.CopySpace.copy_leaf_gap
#print axioms PosetDiariesFatTrees.CopySpace.copy_root_no_leaf
#print axioms PosetDiariesFatTrees.CopySpace.completeCut_card


-- audit-module: PosetDiariesFatTrees.CountableExtensions
#print axioms PosetDiariesFatTrees.OneType.extend_bounded_embedding
#print axioms PosetDiariesFatTrees.OneType.extend_over_sequence
#print axioms PosetDiariesFatTrees.OneType.extend_finite_over_sequence

-- audit-module: PosetDiariesFatTrees.RootedUniversality
#print axioms PosetDiariesFatTrees.CodedPoset.universal_fixing_shortLeaves
#print axioms PosetDiariesFatTrees.CodedPoset.rooted_universality

-- audit-module: PosetDiariesFatTrees.RootTypes
#print axioms PosetDiariesFatTrees.CodedPoset.rootType_surjective
#print axioms PosetDiariesFatTrees.CodedPoset.rootType_bijective_of_card
#print axioms PosetDiariesFatTrees.CodedPoset.uniqueRootTypes_iff_card

-- audit-module: PosetDiariesFatTrees.CopyPoset
#print axioms PosetDiariesFatTrees.OneType.extensionProperty_of_orderIso
#print axioms PosetDiariesFatTrees.CodedPoset.completeCut_of_typeComplete
#print axioms PosetDiariesFatTrees.CodedPoset.copy_orderIso_exists
#print axioms PosetDiariesFatTrees.CodedPoset.copy_extensionProperty
#print axioms PosetDiariesFatTrees.CodedPoset.copy_typeComplete

-- audit-module: PosetDiariesFatTrees.ProtectedBounds
#print axioms PosetDiariesFatTrees.protected_long_form
#print axioms PosetDiariesFatTrees.protected_bounds
#print axioms PosetDiariesFatTrees.CodedPoset.protected_stageControls

-- audit-module: PosetDiariesFatTrees.RootedAmalgamation
#print axioms PosetDiariesFatTrees.CodedPoset.embed_protected
#print axioms PosetDiariesFatTrees.CodedPoset.fixed_embedding_root
#print axioms PosetDiariesFatTrees.CodedPoset.extend_protected
#print axioms PosetDiariesFatTrees.CodedPoset.encodeForest_injOn
#print axioms PosetDiariesFatTrees.CodedPoset.encodeForest_prec_iff
#print axioms PosetDiariesFatTrees.CodedPoset.rooted_amalgamation

-- audit-module: PosetDiariesFatTrees.CodedOrder
#print axioms PosetDiariesFatTrees.CodedOrder.le_def
#print axioms PosetDiariesFatTrees.CodedOrder.lt_def

-- audit-module: PosetDiariesFatTrees.PrefixSplicing
#print axioms PosetDiariesFatTrees.splice_level_below
#print axioms PosetDiariesFatTrees.splice_interesting_below
#print axioms PosetDiariesFatTrees.splice_interesting_above
#print axioms PosetDiariesFatTrees.shape_split_root
#print axioms PosetDiariesFatTrees.splice_shape
#print axioms PosetDiariesFatTrees.image_roots_eq

-- audit-module: PosetDiariesFatTrees.RootedReplacement
#print axioms PosetDiariesFatTrees.CodedPoset.onCones_absolute
#print axioms PosetDiariesFatTrees.CodedPoset.exists_replacement

-- audit-module: PosetDiariesFatTrees.CopySplicing
#print axioms PosetDiariesFatTrees.CopySpace.splice_copy
#print axioms PosetDiariesFatTrees.CopySpace.splice_approx_eq
#print axioms PosetDiariesFatTrees.CopySpace.splice_approx
#print axioms PosetDiariesFatTrees.CopySpace.stem_cones_of_leFin

-- audit-module: PosetDiariesFatTrees.CopyAmalgamationAxioms
#print axioms PosetDiariesFatTrees.CopySpace.replacement_between
#print axioms PosetDiariesFatTrees.CopySpace.replacement_self
#print axioms PosetDiariesFatTrees.CopySpace.depth_cut_eq
#print axioms PosetDiariesFatTrees.CopySpace.exists_in_neighborhood_at_depth
#print axioms PosetDiariesFatTrees.CopySpace.amalgamation_nonempty
#print axioms PosetDiariesFatTrees.CopySpace.protected_neighborhood_subset
#print axioms PosetDiariesFatTrees.CopySpace.amalgamation_refine

-- audit-module: PosetDiariesFatTrees.CopyPigeonhole
#print axioms PosetDiariesFatTrees.CopySpace.finite_leaf_dependence
#print axioms PosetDiariesFatTrees.CopySpace.finite_approx_dependence
#print axioms PosetDiariesFatTrees.CopySpace.finite_colouring_of_transfer
#print axioms PosetDiariesFatTrees.CopySpace.pigeonhole_of_transfer

-- audit-module: PosetDiariesFatTrees.NormalizedTails
#print axioms PosetDiariesFatTrees.RootedWord.normalized_absolute
#print axioms PosetDiariesFatTrees.RootedWord.lift_normalized
#print axioms PosetDiariesFatTrees.RootedWord.normalized_fixed
#print axioms PosetDiariesFatTrees.RootedWord.ambient_image_antichain

-- audit-module: PosetDiariesFatTrees.TailAgreement
#print axioms PosetDiariesFatTrees.CopySpace.compressed_cut_length
#print axioms PosetDiariesFatTrees.CopySpace.compressed_root_and_suffix
#print axioms PosetDiariesFatTrees.CopySpace.roots_of_equal_approx
#print axioms PosetDiariesFatTrees.CopySpace.normalized_tail_eq_of_approx

-- audit-module: PosetDiariesFatTrees.CopyPullback
#print axioms PosetDiariesFatTrees.CopySpace.pullback_copy
#print axioms PosetDiariesFatTrees.CopySpace.pullback_approx

-- audit-module: PosetDiariesFatTrees.NormalizedAction
#print axioms PosetDiariesFatTrees.CopySpace.normNode_lift
#print axioms PosetDiariesFatTrees.CopySpace.normalizedAction_family
#print axioms PosetDiariesFatTrees.CopySpace.normalized_then_replace

-- audit-module: PosetDiariesFatTrees.TransferCopies
#print axioms PosetDiariesFatTrees.CopySpace.splice_copy_from_relative
#print axioms PosetDiariesFatTrees.CopySpace.exists_transferCopy
#print axioms PosetDiariesFatTrees.CopySpace.transferCopy_spec

-- audit-module: PosetDiariesFatTrees.TransferConstruction
#print axioms PosetDiariesFatTrees.CopySpace.normNode_eq_of_approx
#print axioms PosetDiariesFatTrees.CopySpace.concreteTransfer_of_replacement
#print axioms PosetDiariesFatTrees.CopySpace.concrete_pigeonhole

-- audit-module: PosetDiariesFatTrees.AllTypeExtension
#print axioms PosetDiariesFatTrees.OneType.forcedLT_trans
#print axioms PosetDiariesFatTrees.OneType.allExtensionOrder
#print axioms PosetDiariesFatTrees.OneType.extendType_lower
#print axioms PosetDiariesFatTrees.OneType.extendType_upper
#print axioms PosetDiariesFatTrees.OneType.allExtension_realizes_subtype

-- audit-module: PosetDiariesFatTrees.GenericPoset
#print axioms PosetDiariesFatTrees.GenericPoset.stage_size_strict
#print axioms PosetDiariesFatTrees.GenericPoset.stage_le_iff
#print axioms PosetDiariesFatTrees.GenericPoset.limitLE_at
#print axioms PosetDiariesFatTrees.GenericPoset.stageEmbedding
#print axioms PosetDiariesFatTrees.GenericPoset.extensionProperty

-- audit-module: PosetDiariesFatTrees.DoubledCode
#print axioms PosetDiariesFatTrees.DoubledCode.code_prec_iff
#print axioms PosetDiariesFatTrees.DoubledCode.code_prefixAntichain
#print axioms PosetDiariesFatTrees.DoubledCode.code_compatible
#print axioms PosetDiariesFatTrees.DoubledCode.activeRows_level

-- audit-module: PosetDiariesFatTrees.DoubledTypes
#print axioms PosetDiariesFatTrees.DoubledCode.activeType_bijective
#print axioms PosetDiariesFatTrees.DoubledCode.even_level_without_leaf
#print axioms PosetDiariesFatTrees.DoubledCode.code_related_to_active
#print axioms PosetDiariesFatTrees.DoubledCode.even_level_card

-- audit-module: PosetDiariesFatTrees.TraceCompressionDiary
#print axioms PosetDiariesFatTrees.relation_kinds_disjoint
#print axioms PosetDiariesFatTrees.event_kind_unique
#print axioms PosetDiariesFatTrees.trace_compression
#print axioms PosetDiariesFatTrees.diary_of_fixed_trace
#print axioms PosetDiariesFatTrees.shapeType_diary_of_trace

-- audit-module: PosetDiariesFatTrees.RestrictTrace
#print axioms PosetDiariesFatTrees.boring_of_parent_bijective
#print axioms PosetDiariesFatTrees.restricted_boring
#print axioms PosetDiariesFatTrees.restricted_leaf_step
#print axioms PosetDiariesFatTrees.restricted_relation_step
#print axioms PosetDiariesFatTrees.restricted_split_step
#print axioms PosetDiariesFatTrees.restrict_trace
#print axioms PosetDiariesFatTrees.compatible_subdiary

-- audit-module: PosetDiariesFatTrees.RefinementSelection
#print axioms PosetDiariesFatTrees.LevelRefinement.State.compatible_image
#print axioms PosetDiariesFatTrees.LevelRefinement.State.prec_reflect
#print axioms PosetDiariesFatTrees.LevelRefinement.rank_lt
#print axioms PosetDiariesFatTrees.LevelRefinement.least_missing_perp
#print axioms PosetDiariesFatTrees.LevelRefinement.greatest_missing_prec
#print axioms PosetDiariesFatTrees.LevelRefinement.least_missing_perp_side
#print axioms PosetDiariesFatTrees.LevelRefinement.coord_complete
#print axioms PosetDiariesFatTrees.LevelRefinement.greatest_missing_prec_side

-- audit-module: PosetDiariesFatTrees.RefinementSteps
#print axioms PosetDiariesFatTrees.LevelRefinement.State.extend_dist
#print axioms PosetDiariesFatTrees.LevelRefinement.State.score_le
#print axioms PosetDiariesFatTrees.LevelRefinement.State.score_lt
#print axioms PosetDiariesFatTrees.LevelRefinement.split_step

-- audit-module: PosetDiariesFatTrees.RefinementRelations
#print axioms PosetDiariesFatTrees.LevelRefinement.State.coord_preserve
#print axioms PosetDiariesFatTrees.LevelRefinement.missingPerp_unrelated
#print axioms PosetDiariesFatTrees.LevelRefinement.missingPrec_unrelated
#print axioms PosetDiariesFatTrees.LevelRefinement.perp_step
#print axioms PosetDiariesFatTrees.LevelRefinement.prec_step

-- audit-module: PosetDiariesFatTrees.RefinementTermination
#print axioms PosetDiariesFatTrees.LevelRefinement.complete_or_step
#print axioms PosetDiariesFatTrees.LevelRefinement.State.levelIso
#print axioms PosetDiariesFatTrees.LevelRefinement.finite_refinement
#print axioms PosetDiariesFatTrees.LevelRefinement.refine_next_level

-- audit-module: PosetDiariesFatTrees.LeafRefinement
#print axioms PosetDiariesFatTrees.LevelRefinement.parent_range_without_leaf
#print axioms PosetDiariesFatTrees.LevelRefinement.leaf_parentState_range
#print axioms PosetDiariesFatTrees.LevelRefinement.refine_after_leaf

-- audit-module: PosetDiariesFatTrees.RefinementSchedule
#print axioms PosetDiariesFatTrees.LevelRefinement.Path.event_at
#print axioms PosetDiariesFatTrees.LevelRefinement.Frame.distance
#print axioms PosetDiariesFatTrees.LevelRefinement.exists_bridge
#print axioms PosetDiariesFatTrees.LevelRefinement.height_leaves_strict
#print axioms PosetDiariesFatTrees.LevelRefinement.exists_height_interval

-- audit-module: PosetDiariesFatTrees.AssembledDiary
#print axioms PosetDiariesFatTrees.LevelRefinement.frame_ancestor_prefix
#print axioms PosetDiariesFatTrees.LevelRefinement.frame_level
#print axioms PosetDiariesFatTrees.LevelRefinement.intermediate_level
#print axioms PosetDiariesFatTrees.LevelRefinement.postLeaf_take
#print axioms PosetDiariesFatTrees.LevelRefinement.actual_event
#print axioms PosetDiariesFatTrees.LevelRefinement.imageLeaf_distance
#print axioms PosetDiariesFatTrees.LevelRefinement.imageLeaf_prefixAntichain
#print axioms PosetDiariesFatTrees.LevelRefinement.imageLeaf_prec
#print axioms PosetDiariesFatTrees.LevelRefinement.imageLeaf_diary
#print axioms PosetDiariesFatTrees.LevelRefinement.imageLeaf_fixed

-- audit-module: PosetDiariesFatTrees.TypeCompleteBase
#print axioms PosetDiariesFatTrees.DoubledCode.doubled_source
#print axioms PosetDiariesFatTrees.DoubledCode.refinedOrderIso
#print axioms PosetDiariesFatTrees.DoubledCode.refined_extension
#print axioms PosetDiariesFatTrees.DoubledCode.refined_postLeaf_prefix_eq
#print axioms PosetDiariesFatTrees.DoubledCode.repeat_type
#print axioms PosetDiariesFatTrees.DoubledCode.refined_gap
#print axioms PosetDiariesFatTrees.DoubledCode.refined_signature_cut
#print axioms PosetDiariesFatTrees.DoubledCode.refined_typeComplete
#print axioms PosetDiariesFatTrees.DoubledCode.refined_base
#print axioms PosetDiariesFatTrees.DoubledCode.exists_typeComplete_base

-- audit-module: PosetDiariesFatTrees.SouslinTransfer
#print axioms PosetDiariesFatTrees.SouslinMeasurable.minimal
#print axioms PosetDiariesFatTrees.SouslinMeasurable.preimage
#print axioms PosetDiariesFatTrees.souslinMeasurable_isRamsey
#print axioms PosetDiariesFatTrees.finiteRamseyFibres
#print axioms PosetDiariesFatTrees.FatTransfer.partialMap_eq_of_initialSegment
#print axioms PosetDiariesFatTrees.FatTransfer.associatedMap_continuous
#print axioms PosetDiariesFatTrees.FatTransfer.fatSouslinHomogeneous

-- audit-module: PosetDiariesFatTrees.UnrootedRamsey
#print axioms PosetDiariesFatTrees.UnrootedRamsey.fixed_of_diary
#print axioms PosetDiariesFatTrees.UnrootedRamsey.unrooted_replacement
#print axioms PosetDiariesFatTrees.UnrootedRamsey.parameter_apply
#print axioms PosetDiariesFatTrees.UnrootedRamsey.pullback_shapeInto
#print axioms PosetDiariesFatTrees.UnrootedRamsey.lift_shapeInto
#print axioms PosetDiariesFatTrees.UnrootedRamsey.parameter_cone
#print axioms PosetDiariesFatTrees.UnrootedRamsey.finite_parameter_dependence
#print axioms PosetDiariesFatTrees.UnrootedRamsey.finite_diary_ramsey

-- audit-module: PosetDiariesFatTrees.DiaryRamseyTransfer
#print axioms PosetDiariesFatTrees.CopySpace.transfer_fat_continuous
#print axioms PosetDiariesFatTrees.CopySpace.fat_parameter_homogeneous
#print axioms PosetDiariesFatTrees.CopySpace.rooted_transfer_exists
#print axioms PosetDiariesFatTrees.CopySpace.rooted_finite_ramsey_local
#print axioms PosetDiariesFatTrees.CopySpace.rooted_souslin_ramsey_local

-- audit-module: PosetDiariesFatTrees.DiaryCompatibility
#print axioms PosetDiariesFatTrees.compatible_append_of_conditions
#print axioms PosetDiariesFatTrees.leafEvent_compatible
#print axioms PosetDiariesFatTrees.splitEvent_compatible
#print axioms PosetDiariesFatTrees.newPerpEvent_compatible
#print axioms PosetDiariesFatTrees.newPrecEvent_compatible
#print axioms PosetDiariesFatTrees.diary_level_compatible
#print axioms PosetDiariesFatTrees.diary_compatible

-- audit-module: PosetDiariesFatTrees.CompressionReflection
#print axioms PosetDiariesFatTrees.compressed_lex_at_cut
#print axioms PosetDiariesFatTrees.compressed_cut_reflect
#print axioms PosetDiariesFatTrees.shapeType_compatible_iff
#print axioms PosetDiariesFatTrees.diaryType_compatible
#print axioms PosetDiariesFatTrees.diaryType_antichain
#print axioms PosetDiariesFatTrees.subdiary_of_type

-- audit-module: PosetDiariesFatTrees.LevelStructure
#print axioms PosetDiariesFatTrees.lexWordOrder
#print axioms PosetDiariesFatTrees.coordinateWordOrder
#print axioms PosetDiariesFatTrees.coded_le_lex
#print axioms PosetDiariesFatTrees.coordinate_le_lex
#print axioms PosetDiariesFatTrees.coded_le_coordinate
#print axioms PosetDiariesFatTrees.compatible_order_cases
#print axioms PosetDiariesFatTrees.boring_extension_iff
#print axioms PosetDiariesFatTrees.nonexpansive_iff_preservesPath
#print axioms PosetDiariesFatTrees.prec_append_iff_of_distance
#print axioms PosetDiariesFatTrees.nonexpansive_full_levelIso
#print axioms PosetDiariesFatTrees.full_boring_iff_nonexpansive

-- audit-module: PosetDiariesFatTrees.RootedTraceSource
#print axioms PosetDiariesFatTrees.RootedTraceSource.compatible
#print axioms PosetDiariesFatTrees.RootedTraceSource.trace
#print axioms PosetDiariesFatTrees.RootedWord.rooted_synchronisation
#print axioms PosetDiariesFatTrees.CodedPoset.splice_type_of_relative
#print axioms PosetDiariesFatTrees.CodedPoset.splice_full_conclusion

-- audit-module: PosetDiariesFatTrees.CompatibilityBasics
#print axioms PosetDiariesFatTrees.compatible_self
#print axioms PosetDiariesFatTrees.compatible_of_commonCut
#print axioms PosetDiariesFatTrees.family_compatible_of_levels

-- audit-module: PosetDiariesFatTrees.BoringPairRelations
#print axioms PosetDiariesFatTrees.boring_pair_preserved
#print axioms PosetDiariesFatTrees.boring_pair_distance

-- audit-module: PosetDiariesFatTrees.GeneralPairCompression
#print axioms PosetDiariesFatTrees.PairRelations.distance
#print axioms PosetDiariesFatTrees.PairRelations.append
#print axioms PosetDiariesFatTrees.boring_relations
#print axioms PosetDiariesFatTrees.compressed_relations_at_cut
#print axioms PosetDiariesFatTrees.compressed_level_relations

-- audit-module: PosetDiariesFatTrees.GeneralRecompression
#print axioms PosetDiariesFatTrees.shape_length_eq_height
#print axioms PosetDiariesFatTrees.level_compression_image
#print axioms PosetDiariesFatTrees.compressedLevelIso
#print axioms PosetDiariesFatTrees.boring_subset
#print axioms PosetDiariesFatTrees.interesting_at_compressionHeight
#print axioms PosetDiariesFatTrees.general_shape_subset_transfer

-- audit-module: PosetDiariesFatTrees.GeneralShapeMaps
#print axioms PosetDiariesFatTrees.compatible_common_cut_iff
#print axioms PosetDiariesFatTrees.compatible_take_longer
#print axioms PosetDiariesFatTrees.compatible_take_longer_rev
#print axioms PosetDiariesFatTrees.shape_general_prefix_iff
#print axioms PosetDiariesFatTrees.shape_general_prec_iff
#print axioms PosetDiariesFatTrees.shape_general_compatible_iff
#print axioms PosetDiariesFatTrees.shape_general_lex_iff
#print axioms PosetDiariesFatTrees.ShapePreserving.general_prec_iff
#print axioms PosetDiariesFatTrees.ShapePreserving.general_prefix_iff
#print axioms PosetDiariesFatTrees.ShapePreserving.general_lex_iff
#print axioms PosetDiariesFatTrees.ShapePreserving.general_compatible_iff
#print axioms PosetDiariesFatTrees.ShapePreserving.general_comp

-- audit-module: PosetDiariesFatTrees.MainTheorem
#print axioms PosetDiariesFatTrees.DoubledCode.exists_poset_diary_ramsey_space
#print axioms PosetDiariesFatTrees.DoubledCode.exists_poset_diary_ellentuck_characterization

-- audit-module: PosetDiariesFatTrees.MonoidSouslin
#print axioms PosetDiariesFatTrees.RootedWord.souslinMonoidColouring

-- audit-module: PosetDiariesFatTrees.UnrootedSouslin
#print axioms PosetDiariesFatTrees.UnrootedRamsey.parameter_continuous
#print axioms PosetDiariesFatTrees.UnrootedRamsey.souslin_diary_ramsey

-- audit-module: PosetDiariesFatTrees.ExactUnrootedRamsey
#print axioms PosetDiariesFatTrees.UnrootedRamsey.finite_diary_ramsey_exact
#print axioms PosetDiariesFatTrees.UnrootedRamsey.souslin_diary_ramsey_exact

-- audit-module: PosetDiariesFatTrees.CopyPresentation
#print axioms PosetDiariesFatTrees.CopySpace.setCopyEquiv
#print axioms PosetDiariesFatTrees.CopySpace.setCopyEquiv_reduction
#print axioms PosetDiariesFatTrees.CopySpace.shapeCopyEquiv
#print axioms PosetDiariesFatTrees.CopySpace.copy_approx_finiteDetermination
#print axioms PosetDiariesFatTrees.CopySpace.shapeCopyEquiv_continuous
#print axioms PosetDiariesFatTrees.CopySpace.shapeCopyEquiv_symm_continuous
#print axioms PosetDiariesFatTrees.CopySpace.shapeCopyHomeomorph
