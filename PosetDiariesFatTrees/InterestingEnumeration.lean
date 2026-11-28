import PosetDiariesFatTrees.CompressionTransport
import Mathlib.Data.Nat.Nth

/-! Enumerate the interesting suffix coordinates using Nat.nth.
For finite diaries we pad the predicate by all coordinates strictly
above every genuine one. The resulting predicate is always infinite,
and padding never changes the enumeration through a genuine coordinate. -/
namespace PosetDiariesFatTrees

def paddedPred (p : Nat → Prop) (j : Nat) : Prop :=
  p j ∨ ∀ i, p i → i < j

theorem paddedPred_unbounded (p : Nat → Prop) (n : Nat) :
    ∃ j, n < j ∧ paddedPred p j := by
  classical
  by_cases h : ∃ j, n < j ∧ p j
  · obtain ⟨j,hj,hp⟩ := h
    exact ⟨j,hj,Or.inl hp⟩
  · refine ⟨n+1,by omega,Or.inr ?_⟩
    intro i hi
    have hn : ¬ n < i := fun hn => h ⟨i,hn,hi⟩
    omega

theorem paddedPred_infinite (p : Nat → Prop) : (Set.ofPred (paddedPred p)).Infinite := by
  classical
  intro hf
  let m := hf.toFinset.sup id
  obtain ⟨j,hj,hp⟩ := paddedPred_unbounded p m
  have hm : j ∈ hf.toFinset := hf.mem_toFinset.mpr hp
  have h := Finset.le_sup (f := id) hm
  exact (not_le_of_gt hj) h

noncomputable def paddedHeight (p : Nat → Prop) : Nat → Nat :=
  Nat.nth (paddedPred p)

theorem paddedHeight_strict (p : Nat → Prop) : StrictMono (paddedHeight p) :=
  Nat.nth_strictMono (paddedPred_infinite p)

theorem paddedHeight_mem (p : Nat → Prop) (r : Nat) :
    paddedPred p (paddedHeight p r) :=
  Nat.nth_mem_of_infinite (paddedPred_infinite p) r

theorem paddedHeight_covers {p : Nat → Prop} {j : Nat} (hj : p j) :
    ∃ r, paddedHeight p r = j := by
  have hm : j ∈ Set.ofPred (paddedPred p) := Or.inl hj
  rw [← Nat.range_nth_of_infinite (paddedPred_infinite p)] at hm
  exact hm

theorem paddedHeight_actual_below {p : Nat → Prop} {j r : Nat}
    (hj : p j) (hr : paddedHeight p r ≤ j) : p (paddedHeight p r) := by
  rcases paddedHeight_mem p r with h | h
  · exact h
  · exact False.elim ((not_lt_of_ge hr) (h j hj))

def suffixInteresting (S : Set Word) (l : Nat) (j : Nat) : Prop :=
  Interesting S (l+j)

noncomputable def interestingHeight (S : Set Word) (l : Nat) : Nat → Nat :=
  paddedHeight (suffixInteresting S l)

theorem interestingHeight_strict (S : Set Word) (l : Nat) :
    StrictMono (interestingHeight S l) := paddedHeight_strict _

theorem interestingHeight_covers {S : Set Word} {l j : Nat}
    (h : Interesting S (l+j)) :
    ∃ r, interestingHeight S l r = j :=
  paddedHeight_covers (p := suffixInteresting S l) h

theorem interestingHeight_actual_below {S : Set Word} {l j r : Nat}
    (hj : Interesting S (l+j)) (hr : interestingHeight S l r ≤ j) :
    Interesting S (l+interestingHeight S l r) :=
  paddedHeight_actual_below (p := suffixInteresting S l) hj hr

/-- Absolute retained index: keep the root prefix and enumerate only
genuine suffix levels through the given leaf. -/
noncomputable def interestingIndex (S : Set Word) (l i : Nat) : Nat :=
  if i < l then i else l+interestingHeight S l (i-l)

theorem interestingIndex_strict (S : Set Word) (l : Nat) :
    StrictMono (interestingIndex S l) := by
  intro i j hij
  by_cases hj : j < l
  · have hi : i < l := by omega
    simp [interestingIndex,hi,hj,hij]
  · by_cases hi : i < l
    · simp only [interestingIndex,if_pos hi,if_neg hj]
      omega
    · simp only [interestingIndex,if_neg hi,if_neg hj]
      have h := interestingHeight_strict S l (show i-l < j-l by omega)
      omega

theorem interestingIndex_lt {S : Set Word} {l r j i : Nat}
    (hi : i < l+r) (hp : ∀ t < r, interestingHeight S l t < j) :
    interestingIndex S l i < l+j := by
  by_cases h : i < l
  · simp only [interestingIndex,if_pos h]; omega
  · simp only [interestingIndex,if_neg h]
    have ht := hp (i-l) (by omega)
    omega

theorem retained_at_interesting_cut (S : Set Word) (l r j : Nat)
    (hj : j ≤ interestingHeight S l r)
    (hp : ∀ i < r, interestingHeight S l i < j)
    (hreal : Interesting S (l+interestingHeight S l r)) :
    (List.range (l+r)).map (interestingIndex S l) =
      retained S l (l+j) := by
  apply sorted_eq_of_members
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => interestingIndex_strict S l h)
  · exact retained_pairwise _ _ _
  · intro k
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have hi' := List.mem_range.mp hi
      apply mem_retained.mpr
      refine ⟨interestingIndex_lt hi' hp,?_⟩
      by_cases hil : i < l
      · exact Or.inl (by simpa [interestingIndex,hil] using hil)
      · have hle := (interestingHeight_strict S l).monotone (show i-l ≤ r by omega)
        have h := interestingHeight_actual_below hreal hle
        exact Or.inr (by simpa [interestingIndex,hil] using h)
    · intro h
      obtain ⟨hk,hkeep⟩ := mem_retained.mp h
      by_cases hkl : k < l
      · exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),by
          simp [interestingIndex,hkl]⟩
      · have hI : Interesting S (l+(k-l)) := by
          rw [show l+(k-l)=k by omega]
          exact hkeep.resolve_left hkl
        obtain ⟨i,hi⟩ := interestingHeight_covers hI
        have hit : i < r := by
          apply (interestingHeight_strict S l).lt_iff_lt.mp
          rw [hi]
          omega
        apply List.mem_map.mpr
        refine ⟨l+i,List.mem_range.mpr (by omega),?_⟩
        simp only [interestingIndex,if_neg (show ¬ l+i < l by omega),
          show l+i-l=i by omega,hi]
        omega

theorem compression_at_interesting_cut (S : Set Word) (l r j : Nat) (w : Word)
    (hw : l+j ≤ w.length) (hj : j ≤ interestingHeight S l r)
    (hp : ∀ i < r, interestingHeight S l i < j)
    (hreal : Interesting S (l+interestingHeight S l r)) :
    relativeShape S l (w.take (l+j)) =
      (List.range (l+r)).map (fun i => letterAt w (interestingIndex S l i)) := by
  rw [relativeShape_retained,show (w.take (l+j)).length=l+j by simp [hw],
    ← retained_at_interesting_cut S l r j hj hp hreal,List.map_map]
  apply List.map_congr_left
  intro i hi
  exact letterAt_prefix (List.take_prefix _ _) (by
    rw [List.length_take,Nat.min_eq_left hw]
    exact interestingIndex_lt (List.mem_range.mp hi) hp)

theorem relativeShape_prefix {S : Set Word} {l : Nat} {u v : Word}
    (h : u <+: v) : relativeShape S l u <+: relativeShape S l v := by
  classical
  obtain ⟨t,rfl⟩ := h
  unfold relativeShape
  rw [List.zipIdx_append,List.filter_append,List.map_append]
  exact List.prefix_append _ _

end PosetDiariesFatTrees
