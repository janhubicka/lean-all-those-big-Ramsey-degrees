import PosetDiariesFatTrees.WordOrder

/-! The four level transitions of a poset-diary. These are definitions,
not assumptions of the cited structural theorem. -/
namespace PosetDiariesFatTrees

def prefixClosure (S : Set Word) : Set Word :=
  {w | ∃ v ∈ S, w <+: v}

def level (S : Set Word) (n : Nat) : Set Word :=
  {w | w ∈ prefixClosure S ∧ w.length = n}

def appendBy (A : Set Word) (f : Word → Letter) : Set Word :=
  (fun w => w ++ [f w]) '' A

def leafEvent (A B : Set Word) : Prop :=
  ∃ w ∈ A, (∀ u ∈ A, u ≠ w → related w u) ∧
    B = appendBy (A \ {w}) (fun _ => 1)

noncomputable def splitLetter (w z : Word) : Letter := by
  classical
  exact if lexLT z w then 1 else 2

def splitEvent (A B : Set Word) : Prop :=
  ∃ w ∈ A, B = appendBy (A \ {w}) (splitLetter w) ∪
    {w ++ [1], w ++ [2]}

noncomputable def perpLetter (v w z : Word) : Letter := by
  classical
  exact if lexLT z v ∨ (lexLT v z ∧ lexLT z w ∧ perp z v) ∨ z = w
    then 1 else 2

def newPerpEvent (A B : Set Word) : Prop :=
  ∃ v ∈ A, ∃ w ∈ A, lexLT v w ∧ ¬ related v w ∧
    (∀ u ∈ A, lexLT v u → lexLT u w → perp u v ∨ perp u w) ∧
    B = appendBy A (perpLetter v w)

noncomputable def precLetter (v w z : Word) : Letter := by
  classical
  exact if (lexLT z v ∧ perp z v) ∨ (lexLT v z ∧ lexLT z w) ∨
      (lexLT w z ∧ perp w z)
    then 1 else if lexLT z v ∨ z = v then 0 else 2

def newPrecEvent (A B : Set Word) : Prop :=
  ∃ v ∈ A, ∃ w ∈ A, lexLT v w ∧ ¬ related v w ∧
    (∀ u ∈ A, lexLT u v → wordLE u w ∨ perp u v) ∧
    (∀ u ∈ A, lexLT w u → wordLE v u ∨ perp w u) ∧
    B = appendBy A (precLetter v w)

inductive DiaryEvent where
  | leaf | split | newPerp | newPrec
  deriving DecidableEq

def DiaryEvent.holds (A B : Set Word) : DiaryEvent → Prop
  | .leaf => leafEvent A B
  | .split => splitEvent A B
  | .newPerp => newPerpEvent A B
  | .newPrec => newPrecEvent A B

def IsDiary (S : Set Word) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v) ∧
  (S.Finite → ∀ m : Nat, (∃ w ∈ S, w.length = m) →
    (∀ w ∈ S, w.length ≤ m) → ∃! w, w ∈ level S m) ∧
  ∀ n : Nat, (∃ w ∈ S, n < w.length) →
    ∃! k : DiaryEvent, k.holds (level S n) (level S (n + 1))

end PosetDiariesFatTrees
