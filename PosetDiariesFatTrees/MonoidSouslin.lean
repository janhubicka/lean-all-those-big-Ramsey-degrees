import PosetDiariesFatTrees.SouslinTransfer
import PosetDiariesFatTrees.FatConeCover

/-! Monoid Souslin homogeneity, independent of diary spaces. -/
namespace PosetDiariesFatTrees

open SuccessorTree SuccessorTree.SMTree RamseySpace RootedWord

namespace RootedWord

theorem souslinMonoidColouring {A : Set Word} [Finite A] [Nonempty A]
    {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    {κ : Type*} [Fintype κ]
    (colour : MMap (isometricSMTree hl) → κ)
    (h : ∀ c, SouslinMeasurable (FatTransfer.pointwiseTopology (isometricSMTree hl))
      {F | colour F = c}) :
    ∃ F : MMap (isometricSMTree hl), ∀ G G' : MMap (isometricSMTree hl),
      colour (MMap.comp (isometricSMTree hl) F G) =
      colour (MMap.comp (isometricSMTree hl) F G') := by
  let H := isometricSMTree hl
  obtain ⟨U,hU⟩ := FatTransfer.fatSouslinHomogeneous H colour h
  refine ⟨FatTree.associatedMap H U,?_⟩
  intro G G'
  obtain ⟨V,hV,he⟩ := fat_cone_cover hl U G
  obtain ⟨W,hW,he'⟩ := fat_cone_cover hl U G'
  rw [← he,← he']
  exact (hU V hV).trans (hU W hW).symm

end RootedWord

end PosetDiariesFatTrees
