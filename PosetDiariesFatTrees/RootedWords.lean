import PosetDiariesFatTrees.RootedTree

/-! Identify the abstract finite-root forest with the manuscript's absolute
words extending one of the given roots. -/
namespace PosetDiariesFatTrees

def RootCone (A : Set Word) := {w : Word // ∃ a ∈ A, a <+: w}

def RootedWord.absolute {A : Set Word} (x : RootedWord A) : Word :=
  x.root.val ++ x.tail

theorem RootedWord.absolute_length {A : Set Word} {l : Nat}
    (hl : ∀ a ∈ A, a.length = l) (x : RootedWord A) :
    x.absolute.length = l + x.tail.length := by
  simp [RootedWord.absolute, hl x.root.val x.root.property]

theorem RootedWord.absolute_injective {A : Set Word} {l : Nat}
    (hl : ∀ a ∈ A, a.length = l) :
    Function.Injective (RootedWord.absolute (A := A)) := by
  intro x y h
  have hlen : x.root.val.length = y.root.val.length :=
    (hl x.root.val x.root.property).trans (hl y.root.val y.root.property).symm
  obtain ⟨hr, ht⟩ := List.append_inj h hlen
  exact RootedWord.ext (Subtype.ext hr) ht

theorem RootedWord.absolute_mem {A : Set Word} (x : RootedWord A) :
    x.absolute ∈ {w : Word | ∃ a ∈ A, a <+: w} :=
  ⟨x.root.val, x.root.property, List.prefix_append _ _⟩

theorem RootedWord.absolute_surjective {A : Set Word} (w : RootCone A) :
    ∃ x : RootedWord A, x.absolute = w.val := by
  obtain ⟨a, ha, t, ht⟩ := w.property
  exact ⟨⟨⟨a, ha⟩, t⟩, ht⟩

theorem RootedWord.absolute_prefix {A : Set Word} {l : Nat}
    (hl : ∀ a ∈ A, a.length = l) (x y : RootedWord A) :
    x ≤ y ↔ x.absolute <+: y.absolute := by
  constructor
  · rintro ⟨h, t, ht⟩
    refine ⟨t, ?_⟩
    simp [RootedWord.absolute, h, ht, List.append_assoc]
  · intro h
    have hp : x.root.val <+: y.absolute :=
      (List.prefix_append x.root.val x.tail).trans h
    have hq : y.root.val <+: y.absolute :=
      List.prefix_append y.root.val y.tail
    have hlxy : x.root.val.length = y.root.val.length :=
      (hl x.root.val x.root.property).trans (hl y.root.val y.root.property).symm
    have he : x.root.val = y.root.val :=
      (List.prefix_of_prefix_length_le hp hq hlxy.le).eq_of_length hlxy
    refine ⟨Subtype.ext he, ?_⟩
    change x.root.val ++ x.tail <+: y.root.val ++ y.tail at h
    rw [he, List.prefix_append_right_inj] at h
    exact h

noncomputable def rootedConeEquiv {A : Set Word} {l : Nat}
    (hl : ∀ a ∈ A, a.length = l) : RootedWord A ≃ RootCone A :=
  Equiv.ofBijective (fun x => ⟨x.absolute, x.absolute_mem⟩)
    ⟨fun _ _ h => RootedWord.absolute_injective hl (congrArg Subtype.val h),
      fun w => by
        obtain ⟨x, hx⟩ := RootedWord.absolute_surjective w
        exact ⟨x, Subtype.ext hx⟩⟩

end PosetDiariesFatTrees
