import PosetDiariesFatTrees.TransferConstruction
import PosetDiariesFatTrees.RestrictTrace

/-! The downstream endpoint uses the pinned abstract Ellentuck
theorem exactly once. These hypotheses are the remaining concrete
poset-diary obligations, not a new abstract Ramsey theorem. -/
namespace PosetDiariesFatTrees.CopySpace

open RamseySpace
open scoped PosetDiariesFatTrees.CodedOrder
variable {s : Nat → Word} (X₀ : Copy s)

/-- The literal textbook theorem for the concrete approximation
system, conditional on the remaining concrete axioms. In particular
A.3(2) is not replaced by the basic-member special case. -/
theorem ellentuck_of_concrete_axioms
    (hs : StrictMono (fun i => (s i).length))
    (hc : PairwiseCompatible (Set.range s))
    (hP : OneType.OnePointExtensionProperty (Set.range s))
    (hbase : ∀ n, CodedPoset.TypeComplete (Set.range s) (leafCut s n))
    (h31 : ∀ {n : Nat} (a : (Sys X₀).Approx n) (B : (Sys X₀).Point) {d : Nat},
      (finitization X₀).HasDepth a B d →
      ∀ ⦃A : (Sys X₀).Point⦄, A ∈ (Sys X₀).levelNeighborhood d B →
        ((Sys X₀).neighborhood a A).Nonempty)
    (h32 : ∀ {n : Nat} (a : (Sys X₀).Approx n) (B : (Sys X₀).Point) {d : Nat},
      (finitization X₀).HasDepth a B d →
      ∀ {A : (Sys X₀).Point}, (Sys X₀).le A B →
        ((Sys X₀).neighborhood a A).Nonempty →
        ∃ A', A' ∈ (Sys X₀).levelNeighborhood d B ∧
          ((Sys X₀).neighborhood a A').Nonempty ∧
          (Sys X₀).neighborhood a A' ⊆ (Sys X₀).neighborhood a A)
    (h4 : ∀ {n : Nat} (a : (Sys X₀).Approx n) (B : (Sys X₀).Point) {d : Nat},
      (finitization X₀).HasDepth a B d →
      ∀ O : Set ((Sys X₀).Approx (n+1)),
        ∃ A, A ∈ (Sys X₀).levelNeighborhood d B ∧
          ((Sys X₀).oneStepApproximations a A ⊆ O ∨
            Disjoint ((Sys X₀).oneStepApproximations a A) O)) :
    IsTopologicalRamseySpaceTextbook (S := Sys X₀) := by
  let R := AbstractRamseySpace.ofPublishedAxioms (finitization X₀) h31 h32 h4
  exact abstractEllentuck_textbook R
    ((Sys X₀).isTychonoffClosed_iff_isClosedApproximationImage.mpr
      (closed_of_typeCompleteBase X₀ hs hc hP hbase))


/-- The remaining axiom is precisely A.4. Both amalgamation axioms
and closedness now follow from the same concrete base hypotheses
and the explicit cited subdiary result. -/
theorem ellentuck_from_pigeonhole
    (P : DiaryBase s) (hsub : LiteralSubdiary)
    (h4 : ∀ {n : Nat} (a : (Sys X₀).Approx n) (B : (Sys X₀).Point) {d : Nat},
      (finitization X₀).HasDepth a B d →
      ∀ O : Set ((Sys X₀).Approx (n+1)),
        ∃ A, A ∈ (Sys X₀).levelNeighborhood d B ∧
          ((Sys X₀).oneStepApproximations a A ⊆ O ∨
            Disjoint ((Sys X₀).oneStepApproximations a A) O)) :
    IsTopologicalRamseySpaceTextbook (S := Sys X₀) := by
  apply ellentuck_of_concrete_axioms X₀ P.strictLength P.compatible
    P.extension P.cuts _ _ h4
  · intro n a B d hd A hA
    exact amalgamation_nonempty X₀ P hsub a B hd hA
  · intro n a B d hd A hAB hne
    exact amalgamation_refine X₀ P hsub a B hd hAB hne


/-- The concrete Ellentuck theorem conditional only on the existence
data of the type-complete base and the cited literal-subdiary result.
All four concrete axioms are derived in the application. -/
theorem ellentuck_of_diaryBase
    (P : DiaryBase s) (hsub : LiteralSubdiary) :
    IsTopologicalRamseySpaceTextbook (S := Sys X₀) := by
  apply ellentuck_from_pigeonhole X₀ P hsub
  intro n a B d hd O
  exact concrete_pigeonhole X₀ P hsub a B hd O

/-- All applications of the cited subdiary assertion have compatible
source families. The restriction theorem supplies exactly that
version, so no external subdiary premise remains at this endpoint. -/
theorem ellentuck_of_compatible_base
    (P : DiaryBase s) :
    IsTopologicalRamseySpaceTextbook (S := Sys X₀) :=
  ellentuck_of_diaryBase X₀ P (fun D hc hD Z hZ => compatible_subdiary hc hD hZ)

/-- The full Ellentuck characterization for a type-complete diary base,
including both converse implications from the abstract library. -/
theorem ellentuck_characterization_of_compatible_base
    (P : DiaryBase s) : IsEllentuckCharacterization (S := Sys X₀) :=
  isEllentuckCharacterization_of_textbook
    (ellentuck_of_compatible_base X₀ P)

end PosetDiariesFatTrees.CopySpace
