import PosetDiariesFatTrees.GeneralPairCompression
import PosetDiariesFatTrees.DiaryCompatibility

/-! Reflection of compatibility and diary type follows from the
general pair-relation theorem. No second induction is necessary. -/
namespace PosetDiariesFatTrees

theorem compressed_lex_at_cut {S : Set Word} (l : Nat)
    {u v : Word} (hu : u ∈ S) (hv : v ∈ S)
    (k : Nat) (hku : k ≤ u.length) (hkv : k ≤ v.length) :
    lexLT (relativeShape S l (u.take k)) (relativeShape S l (v.take k)) ↔
      lexLT (u.take k) (v.take k) :=
  (compressed_relations_at_cut l hu hv k hku hkv).lex.symm

theorem compressed_cut_reflect {S : Set Word} (hc : PairwiseCompatible (shapeType S))
    {u v : Word} (hu : u ∈ S) (hv : v ∈ S)
    (k : Nat) (hku : k ≤ u.length) (hkv : k ≤ v.length) :
    CompatiblePair (u.take k) (v.take k) ∧
      wordDelta (shape S (u.take k)) (shape S (v.take k)) = wordDelta (u.take k) (v.take k) ∧
      wordDelta (shape S (v.take k)) (shape S (u.take k)) = wordDelta (v.take k) (u.take k) := by
  have hlen : (u.take k).length = (v.take k).length := by simp [hku,hkv]
  have hclen := relativeShape_equal_lengths S 0 hlen
  have h := compressed_relations_at_cut 0 hu hv k hku hkv
  have hc' : CompatiblePair (shape S (u.take k)) (shape S (v.take k)) :=
    compatiblePair_common_prefix
      (compatiblePair_of_family hc ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩) hclen
      (relativeShape_prefix (List.take_prefix _ _)) (relativeShape_prefix (List.take_prefix _ _))
  have hp := h.compatible.mpr hc'
  exact ⟨hp,(h.distance hlen hclen hp).symm,
    (h.swap.distance hlen.symm hclen.symm (compatiblePair_symm.mp hp)).symm⟩

theorem shapeType_compatible_iff (S : Set Word) :
    PairwiseCompatible (shapeType S) ↔ PairwiseCompatible S := by
  refine ⟨?_,shapeType_pairwiseCompatible S⟩
  intro h u hu v hv hlex
  exact compatible_of_commonCut hlex
    (compressed_cut_reflect h hu hv _ (min_le_left _ _) (min_le_right _ _)).1

theorem diaryType_compatible {S : Set Word} (h : IsDiary (shapeType S)) :
    PairwiseCompatible S :=
  (shapeType_compatible_iff S).mp (diary_compatible h)

theorem diaryType_antichain {S : Set Word} (h : IsDiary (shapeType S)) :
    PrefixAntichain S := by
  intro u hu v hv hp
  have hc := diaryType_compatible h
  apply compression_injOn S hu hv
  exact h.1 _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ ((shape_prefix_iff hc hu hv).mpr hp)

theorem subdiary {S Z : Set Word} (hD : IsDiary S) (hZ : Z ⊆ S) :
    IsDiary (shapeType Z) :=
  compatible_subdiary (diary_compatible hD) hD hZ

theorem subdiary_of_type {S Z : Set Word} (hD : IsDiary (shapeType S)) (hZ : Z ⊆ S) :
    IsDiary (shapeType Z) :=
  subdiary_of_diary_type (fun D hc hd E hE => compatible_subdiary hc hd hE)
    (diaryType_compatible hD) hD hZ

end PosetDiariesFatTrees
