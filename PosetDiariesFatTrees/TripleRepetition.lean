import PosetDiariesFatTrees.InsertionDescription
import PosetDiariesFatTrees.WordBlocks

/-! The fixed map d_A from the synchronisation proof. Repeating each
suffix coordinate three times is a shape map and a directed isometry.
The coded partial order and coordinate order are also preserved
directly by the block calculation. -/
namespace PosetDiariesFatTrees

def repeatThree : Word → Word
  | [] => []
  | a :: u => a :: a :: a :: repeatThree u

@[simp] theorem repeatThree_length (u : Word) :
    (repeatThree u).length = 3 * u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [repeatThree,ih]; omega

theorem repeatThree_append (u v : Word) :
    repeatThree (u ++ v) = repeatThree u ++ repeatThree v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [repeatThree,ih]

theorem repeatThree_injective : Function.Injective repeatThree := by
  intro u
  induction u with
  | nil =>
    intro v h
    have hl := congrArg List.length h
    simp only [repeatThree_length] at hl
    have hv : v.length = 0 := by simp at hl; omega
    exact (List.length_eq_zero_iff.mp hv).symm
  | cons a u ih =>
    intro v h
    cases v with
    | nil =>
      have hl := congrArg List.length h
      simp only [repeatThree_length,List.length_cons,List.length_nil] at hl
      omega
    | cons b v =>
      change a :: a :: a :: repeatThree u = b :: b :: b :: repeatThree v at h
      have h1 := (List.cons.inj h).1
      have h2 := (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2
      exact congrArg₂ List.cons h1 (ih h2)

theorem wordDelta_cons {u v : Word} (hlen : u.length = v.length) (a b : Letter) :
    wordDelta (a :: u) (b :: v) = max (wordDelta u v) (b.val-a.val) := by
  exact wordDelta_insert hlen (m := 0) (Nat.zero_le _) a b

theorem repeatThree_delta {u v : Word} (hlen : u.length = v.length) :
    wordDelta (repeatThree u) (repeatThree v) = wordDelta u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := by simpa using hlen
      have hr : (repeatThree u).length = (repeatThree v).length := by
        simp [hlen']
      change wordDelta (a::a::a::repeatThree u) (b::b::b::repeatThree v) =
        wordDelta (a::u) (b::v)
      rw [wordDelta_cons (by simp [hr]), wordDelta_cons (by simp [hr]),
        wordDelta_cons hr, ih hlen', wordDelta_cons hlen']
      simp

theorem repeatThree_prec (u v : Word) :
    wordPrec (repeatThree u) (repeatThree v) ↔ wordPrec u v := by
  induction u generalizing v with
  | nil => simp [repeatThree]
  | cons a u ih =>
    cases v with
    | nil => simp [repeatThree]
    | cons b v =>
      simp only [repeatThree,wordPrec_cons_iff,ih]
      tauto

theorem repeatThree_coord (u v : Word) :
    coordLE (repeatThree u) (repeatThree v) ↔ coordLE u v := by
  induction u generalizing v with
  | nil =>
    cases v <;> simp [repeatThree,coordLE]
  | cons a u ih =>
    cases v with
    | nil => simp [repeatThree,coordLE]
    | cons b v =>
      simp only [repeatThree,coordLE_cons_iff,ih]
      tauto

/-- Concatenating an identical-length root prefix on both sides preserves
the equality of suffix distances. -/
theorem append_delta_congr {a b u v u' v' : Word}
    (hab : a.length = b.length) (huv : u.length = v.length)
    (huv' : u'.length = v'.length) (h : wordDelta u v = wordDelta u' v') :
    wordDelta (a ++ u) (b ++ v) = wordDelta (a ++ u') (b ++ v') := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact h
    | cons b bs => simp at hab
  | cons a as ih =>
    cases b with
    | nil => simp at hab
    | cons b bs =>
      have hab' : as.length = bs.length := by simpa using hab
      simp only [List.cons_append]
      rw [wordDelta_cons (by simp [hab',huv]),
        wordDelta_cons (by simp [hab',huv']),ih hab']

namespace RootedWord
variable {A : Set Word} [Finite A]

def tripleFun (x : RootedWord A) : RootedWord A :=
  ⟨x.root,repeatThree x.tail⟩

def tripleMap : AmbientShape (A := A) where
  toFun := tripleFun
  injective' := by
    intro x y h
    apply RootedWord.ext
    · have hr := congrArg (fun z : RootedWord A => z.root) h
      exact hr
    · exact repeatThree_injective (congrArg (fun z : RootedWord A => z.tail) h)
  level_preserving' := by
    intro x y h
    change x.tail.length = y.tail.length at h
    change (repeatThree x.tail).length = (repeatThree y.tail).length
    rw [repeatThree_length,repeatThree_length,h]
  weak_succ' := by
    intro x y p c h
    change successor x p c = some y at h
    cases p with
    | cons z p => simp [successor] at h
    | nil =>
      have he : child x c = y := Option.some.inj h
      subst y
      refine ⟨child (tripleFun x) c,rfl,⟨rfl,?_⟩⟩
      change repeatThree x.tail ++ [c] <+: repeatThree (x.tail ++ [c])
      rw [repeatThree_append]
      exact ⟨[c,c],by simp [repeatThree,List.append_assoc]⟩
  root_le' := by
    intro x hx
    change x.tail.length = 0 at hx
    refine ⟨rfl,?_⟩
    have hnil := List.length_eq_zero_iff.mp hx
    rw [hnil]
    exact List.nil_prefix

theorem triple_mem {l : Nat} (hl : ∀ a ∈ A, a.length = l) :
    tripleMap ∈ isometricMaps (A := A) := by
  intro x y hxy
  change wordDelta (x.root.val ++ repeatThree x.tail)
      (y.root.val ++ repeatThree y.tail) = wordDelta x.absolute y.absolute
  apply append_delta_congr
  · exact (hl x.root.val x.root.property).trans (hl y.root.val y.root.property).symm
  · simp [hxy]
  · exact hxy
  · exact repeatThree_delta hxy

theorem triple_prec_iff {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (x y : RootedWord A) :
    wordPrec (tripleFun x).absolute (tripleFun y).absolute ↔
      wordPrec x.absolute y.absolute := by
  change wordPrec (x.root.val ++ repeatThree x.tail) (y.root.val ++ repeatThree y.tail) ↔
    wordPrec (x.root.val ++ x.tail) (y.root.val ++ y.tail)
  have h := (hl x.root.val x.root.property).trans (hl y.root.val y.root.property).symm
  rw [wordPrec_append_iff h,wordPrec_append_iff h,repeatThree_prec]

theorem triple_child (x : RootedWord A) (c : Letter) :
    (tripleFun (child x c)).tail = (tripleFun x).tail ++ [c,c,c] := by
  exact repeatThree_append x.tail [c]

end RootedWord
end PosetDiariesFatTrees
