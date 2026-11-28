import PosetDiariesFatTrees.DiaryEvents

/-! Literal interesting-level and embedding-type definitions of the paper.
The prefix level records the entire tree of the leaf set, not just its
leaves. Structural results on the deletion operation are separate. -/
namespace PosetDiariesFatTrees

structure LevelIso (A B : Set Word) where
  equiv : A ≃ B
  lex_iff : ∀ u v : A, lexLT u.val v.val ↔ lexLT (equiv u).val (equiv v).val
  prec_iff : ∀ u v : A, wordPrec u.val v.val ↔ wordPrec (equiv u).val (equiv v).val
  coord_iff : ∀ u v : A, coordLE u.val v.val ↔ coordLE (equiv u).val (equiv v).val

def CompatiblePair (u v : Word) : Prop :=
  (lexLT u v → compatible u v) ∧ (lexLT v u → compatible v u)

def Interesting (S : Set Word) (n : Nat) : Prop :=
  ¬ Nonempty (LevelIso (level S n) (level S (n+1))) ∨
  (∃ u ∈ level S (n+1), ∃ v ∈ level S (n+1),
    ¬ CompatiblePair u v ∧ CompatiblePair (u.take n) (v.take n)) ∨
  ∃ u ∈ S, u.length = n

noncomputable def relativeShape (S : Set Word) (l : Nat) (w : Word) : Word := by
  classical
  exact (w.zipIdx.filter (fun p => decide (p.2 < l ∨ Interesting S p.2))).map Prod.fst

noncomputable def shape (S : Set Word) (w : Word) : Word :=
  relativeShape S 0 w

noncomputable def shapeType (S : Set Word) : Set Word := shape S '' S

def ShapePreserving (S : Set Word) (f : S → Word) : Prop :=
  ∀ w : S, shape (Set.range f) (f w) = shape S w.val

theorem leaf_interesting {S : Set Word} {w : Word} (hw : w ∈ S) :
    Interesting S w.length := Or.inr (Or.inr ⟨w,hw,rfl⟩)

end PosetDiariesFatTrees
