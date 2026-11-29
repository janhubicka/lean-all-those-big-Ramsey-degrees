import PosetDiariesFatTrees.TypeCompleteBase
import PosetDiariesFatTrees.CopyEllentuck

namespace PosetDiariesFatTrees.DoubledCode

open CopySpace

/-- End-to-end existence version of the manuscript's main theorem.
This depends only on the concrete construction and the imported
abstract Ellentuck theorem. -/
theorem exists_poset_diary_ramsey_space :
    ∃ s : Nat → Word, ∃ X₀ : Copy s,
      DiaryBase s ∧ RamseySpace.IsTopologicalRamseySpaceTextbook (S := Sys X₀) := by
  obtain ⟨s,X₀,h⟩ := exists_typeComplete_base
  exact ⟨s,X₀,h,ellentuck_of_compatible_base X₀ h⟩

/-- The existential main theorem with the full Ellentuck characterization:
Ramsey iff Ellentuck Baire, and Ramsey null iff Ellentuck meagre. -/
theorem exists_poset_diary_ellentuck_characterization :
    ∃ s : Nat → Word, ∃ X₀ : Copy s,
      DiaryBase s ∧ RamseySpace.IsEllentuckCharacterization (S := Sys X₀) := by
  obtain ⟨s, X₀, h⟩ := exists_typeComplete_base
  exact ⟨s, X₀, h, ellentuck_characterization_of_compatible_base X₀ h⟩

end PosetDiariesFatTrees.DoubledCode
