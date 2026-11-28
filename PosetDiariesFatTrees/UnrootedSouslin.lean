import PosetDiariesFatTrees.MonoidSouslin
import PosetDiariesFatTrees.UnrootedRamsey

/-! Independent unrooted Souslin transfer. -/
namespace PosetDiariesFatTrees

open SuccessorTree SuccessorTree.SMTree RamseySpace RootedWord

namespace UnrootedRamsey

open CodedPoset
open scoped PosetDiariesFatTrees.CodedOrder
local notation "M" => isometricSMTree emptyRoots_length

theorem parameter_continuous {E Y : Set Word}
    (hc : PairwiseCompatible E) (ha : PrefixAntichain E) (hd : IsDiary (shapeType E))
    (R : RootedReplacement emptyRoots 0 Y) :
    @Continuous (MMap M) (ShapeInto E Y)
      (FatTransfer.pointwiseTopology M) (shapeTopology E Y)
      (fun F => parameter hc ha hd R F.map F.mem) := by
  letI : TopologicalSpace (RootedWord emptyRoots) := ⊥
  letI : DiscreteTopology (RootedWord emptyRoots) := ⟨rfl⟩
  letI : TopologicalSpace Word := ⊥
  letI : DiscreteTopology Word := ⟨rfl⟩
  letI : TopologicalSpace (MMap M) := FatTransfer.pointwiseTopology M
  letI : TopologicalSpace (ShapeInto E Y) := shapeTopology E Y
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  have he : Continuous (fun F : MMap M => F (unrootedNode x.val)) :=
    (continuous_apply (unrootedNode x.val)).comp continuous_induced_dom
  have hR : Continuous (fun z : RootedWord emptyRoots => R.map z.absolute) :=
    continuous_of_discreteTopology
  exact hR.comp he

theorem souslin_diary_ramsey {S Y : Set Word}
    (hcS : PairwiseCompatible S) (hdS : IsDiary S)
    (hcY : PairwiseCompatible Y) (haY : PrefixAntichain Y)
    (hdY : IsDiary (shapeType Y)) (hY : OneType.OnePointExtensionProperty Y)
    {κ : Type*} [Fintype κ] (colour : ShapeInto S Y → κ)
    (hcolour : ∀ c, SouslinMeasurable (shapeTopology S Y) {h | colour h = c}) :
    ∃ h : ShapeInto S Y, ∀ q q' : ShapeInto S (Set.range h.val),
      colour (widenTarget (range_subset h) q) =
        colour (widenTarget (range_subset h) q') := by
  have hs : IsDiary (shapeType S) := by rwa [shapeType_eq_of_diary hcS hdS]
  obtain ⟨R⟩ := unrooted_replacement Y hcY haY hdY hY
  let π (F : MMap M) := parameter hcS hdS.1 hs R F.map F.mem
  letI : TopologicalSpace (MMap M) := FatTransfer.pointwiseTopology M
  letI : TopologicalSpace (ShapeInto S Y) := shapeTopology S Y
  have hπ : Continuous π := parameter_continuous hcS hdS.1 hs R
  have hf (c : κ) : SouslinMeasurable (FatTransfer.pointwiseTopology M)
      {F | colour (π F) = c} := (hcolour c).preimage hπ
  obtain ⟨F,hF⟩ := souslinMonoidColouring emptyRoots_length (fun G => colour (π G)) hf
  let h := π F
  refine ⟨h,?_⟩
  intro q q'
  obtain ⟨G,hG⟩ := parameter_cone hcS hdS.1 hs (fixed_of_diary hcS hdS)
    hcS hdS.1 hs hcY R F q
  obtain ⟨G',hG'⟩ := parameter_cone hcS hdS.1 hs (fixed_of_diary hcS hdS)
    hcS hdS.1 hs hcY R F q'
  have he : π (MMap.comp M F G) = widenTarget (range_subset h) q :=
    Subtype.ext (funext hG)
  have he' : π (MMap.comp M F G') = widenTarget (range_subset h) q' :=
    Subtype.ext (funext hG')
  rw [← he,← he']
  exact hF G G'

end UnrootedRamsey

end PosetDiariesFatTrees
