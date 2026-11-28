import PosetDiariesFatTrees.CopyClosed

/-! The downstream endpoint uses the pinned abstract Ellentuck
theorem exactly once. These hypotheses are the remaining concrete
poset-diary obligations, not a new abstract Ramsey theorem. -/
namespace PosetDiariesFatTrees.CopySpace

open RamseySpace
variable {s : Nat → Word} (X₀ : Copy s)

/-- The literal textbook theorem for the concrete approximation
system, conditional on the remaining concrete axioms. In particular
A.3(2) is not replaced by the basic-member special case. -/
theorem ellentuck_of_concrete_axioms
    (hprec : ∀ X : Copy s, PreservesLeafPrec s X.val)
    (hcomplete : ∀ (X : Copy s) (n : Nat), n ≠ 0 →
      CompleteCut X.val n (leafCut X.val n))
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
      (closed_of_completeCuts X₀ hprec hcomplete))

end PosetDiariesFatTrees.CopySpace
