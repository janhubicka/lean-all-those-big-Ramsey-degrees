import Std

/-!
# Mixed replay obstruction in a five-pair-colour class

The finite pattern has vertices u,z,x,y. The two insertion ranges
{0,1,3} and {0,2,3} both avoid the pattern over every pattern-free
old structure, but the combined two-variable replay forces the
pattern over a specific legal four-vertex continuation.

This checks the coloured relational core, including arbitrary old
carrier size for the two safe insertion rules. The manuscript's
interpretation as class type maps, TRAP and word replay is separate.
-/

namespace AllThoseBigRamsey.MixedReplay

abbrev Colour := Fin 5
abbrev Vertex := Fin 4

/-- The neutral colour is 0; all distinct pairs of the forbidden
    structure have a positive colour. Vertices 0,1 are the two copies. -/
def forbidden (i j : Vertex) : Colour :=
  if i = j then 0
  else if i.val < 2 ∧ j.val < 2 then 3
  else if 2 ≤ i.val ∧ 2 ≤ j.val then 4
  else if i.val = 2 ∨ j.val = 2 then 1
  else 2

def Avoids {α : Type} (C : α → α → Colour) : Prop :=
  ∀ f : Vertex → α, (∀ i j, f i = f j → i = j) →
    (∀ i j, C (f i) (f j) = forbidden i j) → False

/-- Insert one fresh vertex, leaving the entire old diagram unchanged. -/
def insert {α : Type} (C : α → α → Colour) (h : α → Colour) :
    Sum Unit α → Sum Unit α → Colour
  | .inl _, .inl _ => 0
  | .inl _, .inr x => h x
  | .inr x, .inl _ => h x
  | .inr x, .inr y => C x y

theorem forbidden_irreducible :
    ∀ i j : Vertex, i ≠ j → forbidden i j ≠ 0 := by decide

theorem missing_one :
    ∀ i : Vertex, ∃ j : Vertex,
      i ≠ j ∧ (forbidden i j = 2 ∨ forbidden i j = 4) := by decide

theorem missing_two :
    ∀ i : Vertex, ∃ j : Vertex,
      i ≠ j ∧ (forbidden i j = 1 ∨ forbidden i j = 4) := by decide

/-- A forbidden copy cannot use the inserted vertex if every possible
    role in that copy requires an incident colour missing from its range. -/
theorem avoids_insert_of_missing {α : Type} (C : α → α → Colour)
    (h : α → Colour) (old : Avoids C)
    (missing : ∀ i : Vertex, ∃ j : Vertex,
      i ≠ j ∧ ∀ x, h x ≠ forbidden i j) :
    Avoids (insert C h) := by
  classical
  intro f hinj hcol
  by_cases hnew : ∃ i, f i = Sum.inl ()
  · obtain ⟨i, hi⟩ := hnew
    obtain ⟨j, hij, hm⟩ := missing i
    cases hj : f j with
    | inl u =>
      cases u
      exact hij (hinj i j (hi.trans hj.symm))
    | inr x =>
      apply hm x
      have hc := hcol i j
      rw [hi, hj] at hc
      exact hc
  · have hold (i : Vertex) : ∃ x : α, f i = Sum.inr x := by
      cases hf : f i with
      | inl u =>
        cases u
        exact False.elim (hnew ⟨i, hf⟩)
      | inr x => exact ⟨x, rfl⟩
    let g : Vertex → α := fun i => Classical.choose (hold i)
    have hg (i : Vertex) : f i = Sum.inr (g i) :=
      Classical.choose_spec (hold i)
    apply old g
    · intro i j he
      apply hinj i j
      rw [hg i, hg j, he]
    · intro i j
      have hc := hcol i j
      rw [hg i, hg j] at hc
      exact hc

theorem insertion_one_safe {α : Type} (C : α → α → Colour)
    (h : α → Colour) (old : Avoids C)
    (range : ∀ x, h x = 0 ∨ h x = 1 ∨ h x = 3) :
    Avoids (insert C h) := by
  apply avoids_insert_of_missing C h old
  intro i
  obtain ⟨j, hij, hj⟩ := missing_one i
  refine ⟨j, hij, ?_⟩
  have disjoint : ∀ c : Colour, (c = 0 ∨ c = 1 ∨ c = 3) →
      ¬ (c = 2 ∨ c = 4) := by decide
  intro x he
  exact disjoint (h x) (range x) (by rw [he]; exact hj)

theorem insertion_two_safe {α : Type} (C : α → α → Colour)
    (h : α → Colour) (old : Avoids C)
    (range : ∀ x, h x = 0 ∨ h x = 2 ∨ h x = 3) :
    Avoids (insert C h) := by
  apply avoids_insert_of_missing C h old
  intro i
  obtain ⟨j, hij, hj⟩ := missing_two i
  refine ⟨j, hij, ?_⟩
  have disjoint : ∀ c : Colour, (c = 0 ∨ c = 2 ∨ c = 3) →
      ¬ (c = 1 ∨ c = 4) := by decide
  intro x he
  exact disjoint (h x) (range x) (by rw [he]; exact hj)

/-- The two rules have the same inserted type q=0 and same self
    incidence 3, but differ at the original type p=1. -/
def actionOne (p : Colour) : Colour := if p = 0 then 3 else 1
def actionTwo (p : Colour) : Colour := if p = 0 then 3 else 2

theorem same_self_different_future :
    actionOne 0 = 3 ∧ actionTwo 0 = 3 ∧ actionOne 1 ≠ actionTwo 1 :=
  by decide

/-- The legal mixed continuation, with vertices r,u,x,y in that order. -/
def oldDiagram (i j : Vertex) : Colour :=
  if i = j then 0
  else if i = 0 ∨ j = 0 then
    if i = 1 ∨ j = 1 then 0 else 1
  else if 2 ≤ i.val ∧ 2 ≤ j.val then 4
  else if i = 2 ∨ j = 2 then 1
  else 2

theorem old_avoids : Avoids oldDiagram := by
  intro f _ h
  have hc : ∀ i j : Vertex, oldDiagram i j ≠ 3 := by decide
  exact hc (f 0) (f 1) (h 0 1)

def forced (c : Colour) (i : Vertex) : Colour :=
  if i = 0 then c else if i = 1 then 3 else if i = 2 then 1 else 2

/-- Embed the forbidden pattern as u,z,x,y in the mixed output. -/
def witness (i : Vertex) : Sum Unit Vertex :=
  if i = 0 then Sum.inr 1
  else if i = 1 then Sum.inl ()
  else Sum.inr i

theorem witness_injective :
    ∀ i j : Vertex, witness i = witness j → i = j := by decide

theorem witness_diagram :
    ∀ c : Colour, ∀ i j : Vertex,
      insert oldDiagram (forced c) (witness i) (witness j) =
        forbidden i j := by decide

/-- Any insertion having the required common replay incidences fails.
    Its incidence to the root is irrelevant to this obstruction. -/
theorem no_common_insert (h : Vertex → Colour)
    (hu : h 1 = 3) (hx : h 2 = 1) (hy : h 3 = 2) :
    ¬ Avoids (insert oldDiagram h) := by
  have heq : h = forced (h 0) := by
    funext i
    have hc : ∀ j : Vertex, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases hc i with h0 | h1 | h2 | h3
    · subst i
      rfl
    · subst i
      exact hu
    · subst i
      exact hx
    · subst i
      exact hy
  rw [heq]
  intro hav
  exact hav witness witness_injective (witness_diagram (h 0))

end AllThoseBigRamsey.MixedReplay
