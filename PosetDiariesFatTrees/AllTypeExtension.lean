import PosetDiariesFatTrees.OneTypes
import Mathlib.Order.Hom.Basic

/-! A finite poset extension realizing all one-point types over its
old part. Distinct new points are compared only when a comparison
is forced through an old point. This is the finite step of the
generic-poset construction; no Fraïssé existence theorem is assumed. -/
namespace PosetDiariesFatTrees.OneType

variable {P : Type*} [PartialOrder P]

def forcedLT (s t : OneType P) : Prop :=
  ∃ x : P, x ∈ s.upper ∧ x ∈ t.lower

theorem forcedLT_irrefl (t : OneType P) : ¬ forcedLT t t := by
  rintro ⟨x,hx,hy⟩
  exact t.disjoint x ⟨hy,hx⟩

theorem forcedLT_trans {s t u : OneType P}
    (h : forcedLT s t) (h' : forcedLT t u) : forcedLT s u := by
  obtain ⟨x,hx,htx⟩ := h
  obtain ⟨y,hty,hy⟩ := h'
  exact ⟨y,s.upper_closed (t.cross x htx y hty).le hx,hy⟩

def allExtensionLE : P ⊕ OneType P → P ⊕ OneType P → Prop
  | .inl a, .inl b => a ≤ b
  | .inl a, .inr t => a ∈ t.lower
  | .inr t, .inl a => a ∈ t.upper
  | .inr s, .inr t => s = t ∨ forcedLT s t

def allExtensionOrder : PartialOrder (P ⊕ OneType P) where
  le := allExtensionLE
  lt a b := allExtensionLE a b ∧ ¬ allExtensionLE b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a := by
    cases a with
    | inl a => exact le_rfl
    | inr t => exact Or.inl rfl
  le_trans a b c hab hbc := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        cases c with
        | inl c => exact le_trans hab hbc
        | inr t => exact t.lower_closed hab hbc
      | inr t =>
        cases c with
        | inl c => exact (t.cross a hab c hbc).le
        | inr u =>
          rcases hbc with he | ⟨x,hx,hy⟩
          · subst u
            exact hab
          · exact u.lower_closed (t.cross a hab x hx).le hy
    | inr s =>
      cases b with
      | inl b =>
        cases c with
        | inl c => exact s.upper_closed hbc hab
        | inr t => exact Or.inr ⟨b,hab,hbc⟩
      | inr t =>
        cases c with
        | inl c =>
          rcases hab with he | ⟨x,hx,hy⟩
          · subst t
            exact hbc
          · exact s.upper_closed (t.cross x hy c hbc).le hx
        | inr u =>
          rcases hab with he | hab
          · subst t
            exact hbc
          · rcases hbc with he | hbc
            · subst u
              exact Or.inr hab
            · exact Or.inr (forcedLT_trans hab hbc)
  le_antisymm a b hab hba := by
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (le_antisymm hab hba)
      | inr t => exact False.elim (t.disjoint a ⟨hab,hba⟩)
    | inr s =>
      cases b with
      | inl b => exact False.elim (s.disjoint b ⟨hba,hab⟩)
      | inr t =>
        rcases hab with he | hab
        · exact congrArg Sum.inr he
        · rcases hba with he | hba
          · exact congrArg Sum.inr he.symm
          · exact False.elim (forcedLT_irrefl s (forcedLT_trans hab hba))

theorem allExtension_old (a b : P) :
    allExtensionLE (.inl a) (.inl b) ↔ a ≤ b := Iff.rfl

theorem allExtension_lower (a : P) (t : OneType P) :
    @LT.lt _ allExtensionOrder.toPreorder.toLT (.inl a) (.inr t) ↔ a ∈ t.lower := by
  change (a ∈ t.lower ∧ a ∉ t.upper) ↔ a ∈ t.lower
  exact ⟨And.left,fun h => ⟨h,fun h' => t.disjoint a ⟨h,h'⟩⟩⟩

theorem allExtension_upper (a : P) (t : OneType P) :
    @LT.lt _ allExtensionOrder.toPreorder.toLT (.inr t) (.inl a) ↔ a ∈ t.upper := by
  change (a ∈ t.upper ∧ a ∉ t.lower) ↔ a ∈ t.upper
  exact ⟨And.left,fun h => ⟨h,fun h' => t.disjoint a ⟨h',h⟩⟩⟩

/-- Extend a non-algebraic type over an arbitrary induced
subposet by taking the down- and up-closures in the old poset.
In particular this works over any finite subset of an old stage. -/
def extendType {W : Set P} (t : OneType W) : OneType P where
  lower := {x | ∃ a ∈ t.lower, x ≤ a.val}
  upper := {x | ∃ a ∈ t.upper, a.val ≤ x}
  lower_closed := by
    intro a b hab hb
    obtain ⟨z,hz,hbz⟩ := hb
    exact ⟨z,hz,hab.trans hbz⟩
  upper_closed := by
    intro a b hab ha
    obtain ⟨z,hz,hza⟩ := ha
    exact ⟨z,hz,hza.trans hab⟩
  cross := by
    intro a ha b hb
    obtain ⟨x,hx,hax⟩ := ha
    obtain ⟨y,hy,hyb⟩ := hb
    exact lt_of_le_of_lt hax (lt_of_lt_of_le (show x.val < y.val from t.cross x hx y hy) hyb)

theorem extendType_lower {W : Set P} (t : OneType W) (a : W) :
    a.val ∈ (extendType t).lower ↔ a ∈ t.lower := by
  constructor
  · rintro ⟨b,hb,hab⟩
    exact t.lower_closed (show a ≤ b from hab) hb
  · intro h
    exact ⟨a,h,le_rfl⟩

theorem extendType_upper {W : Set P} (t : OneType W) (a : W) :
    a.val ∈ (extendType t).upper ↔ a ∈ t.upper := by
  constructor
  · rintro ⟨b,hb,hba⟩
    exact t.upper_closed (show b ≤ a from hba) hb
  · intro h
    exact ⟨a,h,le_rfl⟩

theorem allExtension_realizes_subtype {W : Set P} (t : OneType W) :
    ∃ z : P ⊕ OneType P,
      (∀ x : P, z ≠ Sum.inl x) ∧
      ∀ a : W,
        (a ∈ t.lower ↔ @LT.lt _ allExtensionOrder.toPreorder.toLT (.inl a.val) z) ∧
        (a ∈ t.upper ↔ @LT.lt _ allExtensionOrder.toPreorder.toLT z (.inl a.val)) := by
  refine ⟨Sum.inr (extendType t),?_,?_⟩
  · intro x h
    cases h
  · intro a
    exact ⟨(extendType_lower t a).symm.trans (allExtension_lower a.val _).symm,
      (extendType_upper t a).symm.trans (allExtension_upper a.val _).symm⟩

end PosetDiariesFatTrees.OneType
