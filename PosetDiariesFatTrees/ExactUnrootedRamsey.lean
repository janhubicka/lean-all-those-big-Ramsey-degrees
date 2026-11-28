import PosetDiariesFatTrees.UnrootedSouslin
import PosetDiariesFatTrees.CompressionReflection

/-! Unrooted Ramsey theorems with the literal diary hypotheses. -/
namespace PosetDiariesFatTrees

open SuccessorTree SuccessorTree.SMTree RamseySpace RootedWord

namespace UnrootedRamsey

open CodedPoset
open scoped PosetDiariesFatTrees.CodedOrder

theorem finite_diary_ramsey_exact {E S Y : Set Word} [Finite E]
    (hdE : IsDiary E) (hdS : IsDiary S)
    (hdY : IsDiary (shapeType Y)) (hY : OneType.OnePointExtensionProperty Y)
    {κ : Type*} [Fintype κ] (colour : ShapeInto E Y → κ) :
    ∃ h : ShapeInto S Y, ∀ q q' : ShapeInto E (Set.range h.val),
      colour (widenTarget (range_subset h) q) =
        colour (widenTarget (range_subset h) q') :=
  finite_diary_ramsey (diary_compatible hdE) hdE (diary_compatible hdS) hdS
    (diaryType_compatible hdY) hdY (diaryType_antichain hdY) hY colour

theorem souslin_diary_ramsey_exact {S Y : Set Word}
    (hdS : IsDiary S) (hdY : IsDiary (shapeType Y)) (hY : OneType.OnePointExtensionProperty Y)
    {κ : Type*} [Fintype κ] (colour : ShapeInto S Y → κ)
    (hcolour : ∀ c, SouslinMeasurable (shapeTopology S Y) {h | colour h = c}) :
    ∃ h : ShapeInto S Y, ∀ q q' : ShapeInto S (Set.range h.val),
      colour (widenTarget (range_subset h) q) =
        colour (widenTarget (range_subset h) q') :=
  souslin_diary_ramsey (diary_compatible hdS) hdS (diaryType_compatible hdY)
    (diaryType_antichain hdY) hdY hY colour hcolour

end UnrootedRamsey
end PosetDiariesFatTrees
