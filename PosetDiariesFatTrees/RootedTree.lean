import PosetDiariesFatTrees.WordOrder
import SuccessorTree.Successor
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! The rooted forest is represented by a root and a free suffix. For the
manuscript take the finite root type to be the subtype of the selected level
words. Relative height is suffix length, not total word length. -/
namespace PosetDiariesFatTrees

def commonPrefix : Word → Word → Word
  | a :: u, b :: v => if a = b then a :: commonPrefix u v else []
  | _, _ => []

theorem commonPrefix_left (u v : Word) : commonPrefix u v <+: u := by
  induction u generalizing v with
  | nil => simp [commonPrefix]
  | cons a u ih =>
    cases v with
    | nil => simp [commonPrefix]
    | cons b v =>
      by_cases h : a = b
      · simp [commonPrefix, h, ih]
      · simp [commonPrefix, h]

theorem commonPrefix_right (u v : Word) : commonPrefix u v <+: v := by
  induction u generalizing v with
  | nil => simp [commonPrefix]
  | cons a u ih =>
    cases v with
    | nil => simp [commonPrefix]
    | cons b v =>
      by_cases h : a = b
      · simp [commonPrefix, h, ih]
      · simp [commonPrefix, h]

theorem prefix_commonPrefix {u v w : Word} (hu : w <+: u) (hv : w <+: v) :
    w <+: commonPrefix u v := by
  induction w generalizing u v with
  | nil => exact List.nil_prefix
  | cons a w ih =>
    cases u with
    | nil => simp at hu
    | cons b u =>
      cases v with
      | nil => simp at hv
      | cons c v =>
        obtain ⟨hab, hpu⟩ := List.cons_prefix_cons.mp hu
        obtain ⟨hac, hpv⟩ := List.cons_prefix_cons.mp hv
        subst b
        subst c
        simp [commonPrefix, ih hpu hpv]

@[ext] structure RootedWord (R : Type*) where
  root : R
  tail : Word

namespace RootedWord

variable {R : Type*}

instance : PartialOrder (RootedWord R) where
  le a b := a.root = b.root ∧ a.tail <+: b.tail
  le_refl a := ⟨rfl, List.prefix_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := RootedWord.ext h.1 (h.2.eq_of_length_le k.2.length_le)

theorem le_iff {a b : RootedWord R} :
    a ≤ b ↔ a.root = b.root ∧ a.tail <+: b.tail := Iff.rfl

theorem tail_length_lt {a b : RootedWord R} (h : a < b) :
    a.tail.length < b.tail.length := by
  have hp := (le_iff.mp h.le).2
  have hl := hp.length_le
  by_contra! hn
  exact h.ne (RootedWord.ext (le_iff.mp h.le).1 (hp.eq_of_length_le hn))

def cut (a : RootedWord R) (n : Nat) : RootedWord R :=
  ⟨a.root, a.tail.take n⟩

theorem cut_le (a : RootedWord R) (n : Nat) : cut a n ≤ a :=
  ⟨rfl, List.take_prefix n a.tail⟩

theorem cut_length (a : RootedWord R) {n : Nat} (h : n ≤ a.tail.length) :
    (cut a n).tail.length = n := by
  simp [cut, List.length_take, h]

theorem cover_length {a b : RootedWord R} (h : a ⋖ b) :
    b.tail.length = a.tail.length + 1 := by
  have hl := tail_length_lt h.lt
  by_contra he
  have hn : a.tail.length + 1 < b.tail.length := by omega
  let c := cut b (a.tail.length + 1)
  have hc : c.tail.length = a.tail.length + 1 :=
    cut_length b (n := a.tail.length + 1) hn.le
  have hac : a ≤ c := by
    refine ⟨(le_iff.mp h.lt.le).1, ?_⟩
    exact List.prefix_of_prefix_length_le (le_iff.mp h.lt.le).2
      (le_iff.mp (show c ≤ b from cut_le b _)).2 (by omega)
  have hcb : c ≤ b := cut_le b _
  have hac' : a < c := lt_of_le_of_ne hac (fun e => by
    have hh := congrArg (fun x : RootedWord R => x.tail.length) e
    omega)
  have hcb' : c < b := lt_of_le_of_ne hcb (fun e => by
    have hh := congrArg (fun x : RootedWord R => x.tail.length) e
    omega)
  exact h.2 hac' hcb'

theorem level_finite [Finite R] (n : Nat) :
    Set.Finite {a : RootedWord R | a.tail.length = n} := by
  classical
  let f : R × LevelWord n → RootedWord R := fun p => ⟨p.1, List.ofFn p.2⟩
  apply (Set.finite_range f).subset
  intro a ha
  change a.tail.length = n at ha
  let w : LevelWord n := fun i => a.tail[i.val]'(by have hi := i.isLt; omega)
  refine ⟨(a.root, w), ?_⟩
  change (⟨a.root, List.ofFn w⟩ : RootedWord R) = a
  apply RootedWord.ext
  · rfl
  change List.ofFn w = a.tail
  apply List.ext_getElem (by simpa using ha.symm)
  intro i hi hj
  simp [w, List.getElem_ofFn]

instance [Finite R] : SuccessorTree.LevelTree (RootedWord R) where
  level a := a.tail.length
  level_lt := tail_length_lt
  covBy_level := cover_length
  lower_linear := by
    intro a b c ha hb
    obtain ⟨hr, hp⟩ := le_iff.mp ha
    obtain ⟨hs, hq⟩ := le_iff.mp hb
    rcases List.prefix_or_prefix_of_prefix hp hq with h | h
    · exact Or.inl ⟨hr.trans hs.symm, h⟩
    · exact Or.inr ⟨hs.trans hr.symm, h⟩
  ancestor_exists a n hn := ⟨cut a n, cut_le a n, cut_length a hn⟩
  level_finite := level_finite
  meet a b := ⟨a.root, commonPrefix a.tail b.tail⟩
  meet_le_left := fun _ => ⟨rfl, commonPrefix_left _ _⟩
  meet_le_right := by
    rintro a b ⟨c, hca, hcb⟩
    exact ⟨(le_iff.mp hca).1.symm.trans (le_iff.mp hcb).1, commonPrefix_right _ _⟩
  le_meet := by
    intro a b c ha hb
    exact ⟨(le_iff.mp ha).1, prefix_commonPrefix (le_iff.mp ha).2 (le_iff.mp hb).2⟩

def child (a : RootedWord R) (c : Letter) : RootedWord R :=
  ⟨a.root, a.tail ++ [c]⟩

theorem child_cover [Finite R] (a : RootedWord R) (c : Letter) : a ⋖ child a c := by
  apply SuccessorTree.LevelTree.covBy_of_le_level_succ
  · exact ⟨rfl, List.prefix_append _ _⟩
  · change (a.tail ++ [c]).length = a.tail.length + 1
    simp

theorem child_injective {a b : RootedWord R} {c d : Letter}
    (h : child a c = child b d) : a = b ∧ c = d := by
  have hr := congrArg RootedWord.root h
  have ht := congrArg RootedWord.tail h
  change a.tail ++ [c] = b.tail ++ [d] at ht
  obtain ⟨h₁, h₂⟩ := List.append_inj' ht (by simp)
  exact ⟨RootedWord.ext hr h₁, List.singleton_inj.mp h₂⟩

def successor (a : RootedWord R) (p : List (RootedWord R)) (c : Letter) :
    Option (RootedWord R) :=
  match p with
  | [] => some (child a c)
  | _ :: _ => none

def sTree [Finite R] : SuccessorTree.STree (RootedWord R) Letter where
  succ := successor
  s1 := by
    intro a p c b h
    cases p with
    | nil =>
      have he : child a c = b := Option.some.inj h
      subst b
      exact ⟨child_cover a c, by simp⟩
    | cons x p => simp [successor] at h
  s2 := by
    intro a b x p q c d ha hb
    cases p with
    | cons y p => simp [successor] at ha
    | nil =>
      cases q with
      | cons y q => simp [successor] at hb
      | nil =>
        have he := (Option.some.inj ha).trans (Option.some.inj hb).symm
        obtain ⟨h₁, h₂⟩ := child_injective he
        exact ⟨h₁, rfl, h₂⟩
  s3 := by
    intro a b h
    obtain ⟨hr, t, ht⟩ := le_iff.mp h.lt.le
    have hl := cover_length h
    have hlen := congrArg List.length ht
    have htl : t.length = 1 := by
      simp only [List.length_append] at hlen
      omega
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp htl
    exact ⟨[], c, congrArg some (RootedWord.ext hr ht)⟩

end RootedWord
end PosetDiariesFatTrees
