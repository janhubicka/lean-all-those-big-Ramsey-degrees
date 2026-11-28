import Mathlib.Order.Defs.PartialOrder
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-! A non-algebraic one-point type over a poset is a down-set and an up-set
with every lower point strictly below every upper point. The actual new
point is represented by the right summand of a disjoint sum. -/
namespace PosetDiariesFatTrees

structure OneType (P : Type*) [PartialOrder P] where
  lower : Set P
  upper : Set P
  lower_closed : ∀ {a b : P}, a ≤ b → b ∈ lower → a ∈ lower
  upper_closed : ∀ {a b : P}, a ≤ b → a ∈ upper → b ∈ upper
  cross : ∀ a ∈ lower, ∀ b ∈ upper, a < b

namespace OneType

variable {P : Type*} [PartialOrder P] (t : OneType P)

theorem disjoint (a : P) : ¬ (a ∈ t.lower ∧ a ∈ t.upper) :=
  fun h => (lt_irrefl a) (t.cross a h.1 a h.2)

def extensionLE : Sum P Unit → Sum P Unit → Prop
  | .inl a, .inl b => a ≤ b
  | .inl a, .inr _ => a ∈ t.lower
  | .inr _, .inl b => b ∈ t.upper
  | .inr _, .inr _ => True

/-- Every such pair genuinely defines a partial order on a one-point extension. -/
def extensionOrder : PartialOrder (Sum P Unit) where
  le := t.extensionLE
  le_refl a := by
    cases a with
    | inl a => exact le_rfl
    | inr a => trivial
  le_trans a b c hab hbc := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        cases c with
        | inl c => exact le_trans hab hbc
        | inr c => exact t.lower_closed hab hbc
      | inr b =>
        cases c with
        | inl c => exact (t.cross a hab c hbc).le
        | inr c => exact hab
    | inr a =>
      cases b with
      | inl b =>
        cases c with
        | inl c => exact t.upper_closed hbc hab
        | inr c => trivial
      | inr b =>
        cases c with
        | inl c => exact hbc
        | inr c => trivial
  le_antisymm a b hab hba := by
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (le_antisymm hab hba)
      | inr b => exact False.elim (t.disjoint a ⟨hab, hba⟩)
    | inr a =>
      cases b with
      | inl b => exact False.elim (t.disjoint b ⟨hba, hab⟩)
      | inr b => exact congrArg Sum.inr (Subsingleton.elim a b)

/-- Restriction to the old summand is the original relation, in both directions. -/
theorem extension_old (a b : P) :
    t.extensionLE (.inl a) (.inl b) ↔ a ≤ b := Iff.rfl

def ofPoint (W : Set P) (x : P) : OneType W where
  lower := {a | a.val < x}
  upper := {a | x < a.val}
  lower_closed := by
    intro a b hab hb
    exact lt_of_le_of_lt hab hb
  upper_closed := by
    intro a b hab ha
    exact lt_of_lt_of_le ha hab
  cross := by
    intro a ha b hb
    exact lt_trans ha hb

def Realizes {W : Set P} (t : OneType W) (x : P) : Prop :=
  x ∉ W ∧ ∀ a : W,
    (a ∈ t.lower ↔ a.val < x) ∧ (a ∈ t.upper ↔ x < a.val)

def OnePointExtensionProperty (P : Type*) [PartialOrder P] : Prop :=
  ∀ W : Set P, W.Finite → ∀ t : OneType W, ∃ x : P, t.Realizes x

end OneType
end PosetDiariesFatTrees
