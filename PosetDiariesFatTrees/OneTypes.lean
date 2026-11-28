import Mathlib.Order.Defs.PartialOrder
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Powerset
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
  lt a b := t.extensionLE a b ∧ ¬ t.extensionLE b a
  lt_iff_le_not_ge _ _ := Iff.rfl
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
    change a.val < x at ha
    change x < b.val at hb
    change a.val < b.val
    exact lt_trans ha hb

theorem ext_sets {s t : OneType P} (hl : s.lower = t.lower)
    (hu : s.upper = t.upper) : s = t := by
  cases s
  cases t
  cases hl
  cases hu
  rfl

instance [Finite P] : Finite (OneType P) :=
  Finite.of_injective (fun t : OneType P => (t.lower, t.upper))
    (fun _ _ h => ext_sets (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Recover the two sets from an actual one-point extension. Use its
explicit order, not the unrelated instance of the order on a sum. -/
def ofExtension (Q : PartialOrder (P ⊕ Unit))
    (h : ∀ a b : P, @LE.le _ Q.toPreorder.toLE (.inl a) (.inl b) ↔ a ≤ b) :
    OneType P where
  lower := {a | @LE.le _ Q.toPreorder.toLE (.inl a) (.inr ())}
  upper := {a | @LE.le _ Q.toPreorder.toLE (.inr ()) (.inl a)}
  lower_closed := by
    intro a b hab hb
    exact @Preorder.le_trans _ Q.toPreorder (.inl a) (.inl b) (.inr ())
      ((h a b).mpr hab) hb
  upper_closed := by
    intro a b hab ha
    exact @Preorder.le_trans _ Q.toPreorder (.inr ()) (.inl a) (.inl b)
      ha ((h a b).mpr hab)
  cross := by
    intro a ha b hb
    refine lt_of_le_of_ne ((h a b).mp
      (@Preorder.le_trans _ Q.toPreorder (.inl a) (.inr ()) (.inl b) ha hb)) ?_
    intro e
    subst b
    have he : (Sum.inl a : P ⊕ Unit) = Sum.inr () :=
      @PartialOrder.le_antisymm _ Q (.inl a) (.inr ()) ha hb
    cases he

theorem ofExtension_extension (t : OneType P) :
    ofExtension t.extensionOrder (fun _ _ => Iff.rfl) = t := by
  apply ext_sets <;> rfl

theorem extension_ofExtension (Q : PartialOrder (P ⊕ Unit))
    (h : ∀ a b : P, @LE.le _ Q.toPreorder.toLE (.inl a) (.inl b) ↔ a ≤ b)
    (a b : P ⊕ Unit) :
    (ofExtension Q h).extensionLE a b ↔ @LE.le _ Q.toPreorder.toLE a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact (h a b).symm
    | inr b => cases b; exact Iff.rfl
  | inr a =>
    cases a
    cases b with
    | inl b => exact Iff.rfl
    | inr b =>
      cases b
      exact ⟨fun _ => @Preorder.le_refl _ Q.toPreorder (.inr ()), fun _ => trivial⟩

def Realizes {W : Set P} (t : OneType W) (x : P) : Prop :=
  x ∉ W ∧ ∀ a : W,
    (a ∈ t.lower ↔ a.val < x) ∧ (a ∈ t.upper ↔ x < a.val)

def OnePointExtensionProperty (P : Type*) [PartialOrder P] : Prop :=
  ∀ W : Set P, W.Finite → ∀ t : OneType W, ∃ x : P, t.Realizes x

end OneType
end PosetDiariesFatTrees
