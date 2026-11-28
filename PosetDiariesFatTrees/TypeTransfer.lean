import PosetDiariesFatTrees.OneTypes
import Mathlib.Order.Hom.Basic

/-! Transport a one-point type to the range of an order embedding.
This supplies the one-step extension used in the rooted amalgamation
recursion; the infinitary amalgamation and cone-control arguments are
separate. -/
namespace PosetDiariesFatTrees.OneType

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

def imageType (t : OneType P) (f : P ↪o Q) : OneType (Set.range f) where
  lower := {x | ∃ a ∈ t.lower, f a = x.val}
  upper := {x | ∃ a ∈ t.upper, f a = x.val}
  lower_closed := by
    intro a b hab hb
    obtain ⟨p, hp⟩ := a.property
    obtain ⟨q, hq, hfq⟩ := hb
    refine ⟨p, t.lower_closed ?_ hq, hp⟩
    apply f.le_iff_le.mp
    rw [hp, hfq]
    exact hab
  upper_closed := by
    intro a b hab ha
    obtain ⟨q, hq⟩ := b.property
    obtain ⟨p, hp, hfp⟩ := ha
    refine ⟨q, t.upper_closed ?_ hp, hq⟩
    apply f.le_iff_le.mp
    rw [hfp, hq]
    exact hab
  cross := by
    intro a ha b hb
    obtain ⟨p, hp, hfp⟩ := ha
    obtain ⟨q, hq, hfq⟩ := hb
    change a.val < b.val
    rw [← hfp, ← hfq]
    exact f.lt_iff_lt.mpr (t.cross p hp q hq)

theorem imageType_lower (t : OneType P) (f : P ↪o Q) (a : P) :
    (⟨f a, ⟨a,rfl⟩⟩ : Set.range f) ∈ (imageType t f).lower ↔ a ∈ t.lower := by
  constructor
  · rintro ⟨b, hb, he⟩
    have h : b = a := f.injective he
    simpa [h] using hb
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem imageType_upper (t : OneType P) (f : P ↪o Q) (a : P) :
    (⟨f a, ⟨a,rfl⟩⟩ : Set.range f) ∈ (imageType t f).upper ↔ a ∈ t.upper := by
  constructor
  · rintro ⟨b, hb, he⟩
    have h : b = a := f.injective he
    simpa [h] using hb
  · intro ha
    exact ⟨a,ha,rfl⟩

/-- A finite embedded poset can be extended by one arbitrary new type in
any poset with the one-point extension property. -/
theorem realize_over_embedding [Finite P] (hQ : OnePointExtensionProperty Q)
    (t : OneType P) (f : P ↪o Q) :
    ∃ y : Q, y ∉ Set.range f ∧
      ∀ a : P, (a ∈ t.lower ↔ f a < y) ∧ (a ∈ t.upper ↔ y < f a) := by
  obtain ⟨y, hfresh, hy⟩ := hQ (Set.range f) (Set.finite_range f) (imageType t f)
  refine ⟨y, hfresh, ?_⟩
  intro a
  have h := hy ⟨f a, ⟨a,rfl⟩⟩
  exact ⟨(imageType_lower t f a).symm.trans h.1,
    (imageType_upper t f a).symm.trans h.2⟩

/-- This is the actual finite-extension relation, including injectivity
through freshness. It also reflects incomparability. -/
theorem extend_finite_embedding [Finite P] (hQ : OnePointExtensionProperty Q)
    (t : OneType P) (f : P ↪o Q) :
    ∃ g : P ⊕ Unit → Q, Function.Injective g ∧
      (∀ a : P, g (.inl a) = f a) ∧
      ∀ a b : P ⊕ Unit, g a ≤ g b ↔ t.extensionLE a b := by
  obtain ⟨y, hy, h⟩ := realize_over_embedding hQ t f
  have hne (a : P) : f a ≠ y := fun he => hy ⟨a,he⟩
  let g : P ⊕ Unit → Q := fun s => Sum.elim f (fun _ => y) s
  refine ⟨g, ?_, fun _ => rfl, ?_⟩
  · intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (f.injective he)
      | inr b => exact False.elim (hne a he)
    | inr a =>
      cases b with
      | inl b => exact False.elim (hne b he.symm)
      | inr b => exact congrArg Sum.inr (Subsingleton.elim a b)
  · intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact f.le_iff_le
      | inr b =>
        change f a ≤ y ↔ a ∈ t.lower
        exact ⟨fun hh => (h a).1.mpr (lt_of_le_of_ne hh (hne a)),
          fun hh => ((h a).1.mp hh).le⟩
    | inr a =>
      cases b with
      | inl b =>
        change y ≤ f b ↔ b ∈ t.upper
        exact ⟨fun hh => (h b).2.mpr (lt_of_le_of_ne hh (hne b).symm),
          fun hh => ((h b).2.mp hh).le⟩
      | inr b =>
        change y ≤ y ↔ True
        simp

end PosetDiariesFatTrees.OneType
