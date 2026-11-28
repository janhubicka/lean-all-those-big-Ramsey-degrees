import PosetDiariesFatTrees.NormalizedTails

/-! Two copies with the same recorded approximation have exactly
the same normalized tail, leaf by leaf. The proof needs no choice
of a lexicographic rebase of the base diary: the actual root at the
cut is recovered by injectivity of compression on that level. -/
namespace PosetDiariesFatTrees.CopySpace

open CodedPoset RootedWord

theorem leaf_after_cut {s : Nat → Word} (X : Copy s) {i n : Nat} (hi : n ≤ i) :
    leafCut X.val n ≤ (X.val i).length := by
  cases n with
  | zero => simp [leafCut]
  | succ n =>
    rw [leafCut_succ]
    exact Nat.succ_le_of_lt (X.property.1 (by omega : n < i))

theorem shape_length_of_equal_length (S : Set Word) {u v : Word}
    (h : u.length = v.length) : (shape S u).length = (shape S v).length := by
  unfold shape
  rw [relativeShape_retained,relativeShape_retained,List.length_map,List.length_map,h]

/-- The compressed cut length depends only on the corresponding
base leaf, not on the representative of the copy. -/
theorem compressed_cut_length {s : Nat → Word} (X : Copy s)
    (n : Nat) {w : Word} (hw : leafCut X.val n ≤ w.length) :
    (shape (Set.range X.val) (w.take (leafCut X.val n))).length =
      leafCut s n := by
  cases n with
  | zero => simp [leafCut,shape,relativeShape]
  | succ n =>
    let S := Set.range X.val
    let k := (X.val n).length
    have hI : Interesting S k := leaf_interesting (show X.val n ∈ S from ⟨n,rfl⟩)
    rw [leafCut_succ] at hw ⊢
    rw [take_succ_letter w (show k < w.length by omega)]
    change (relativeShape S 0 (w.take k ++ [letterAt w k])).length =
      (s n).length+1
    have hlen : (w.take k).length = k := by simp [k,show k ≤ w.length by omega]
    rw [relativeShape_append_letter,hlen]
    have h := shape_length_of_equal_length S (u := w.take k) (v := X.val n) hlen
    rw [X.property.2.2 n] at h
    simp only [if_pos (show k < 0 ∨ Interesting S k from Or.inr hI),List.length_append,List.length_singleton]
    change (shape S (w.take k)).length + 1 = _
    omega

/-- Full compression is the concatenation of the compressed root
and the relative-compressed suffix. Taking/dropping the base cut
therefore recovers both parts. -/
theorem compressed_root_and_suffix {s : Nat → Word} (X : Copy s)
    (n i : Nat) (hi : n ≤ i) :
    shape (Set.range X.val) ((X.val i).take (leafCut X.val n)) =
      (s i).take (leafCut s n) ∧
    (relativeShape (aboveCut (Set.range X.val) (leafCut X.val n))
      (leafCut X.val n) (X.val i)).drop (leafCut X.val n) =
      (s i).drop (leafCut s n) := by
  let S := Set.range X.val
  let l := leafCut X.val n
  have hl : l ≤ (X.val i).length := leaf_after_cut X hi
  have he := shape_split_root S l (X.val i) hl
  have he' := X.property.2.2 i
  change shape S (X.val i) = s i at he'
  rw [he'] at he
  have hlen := compressed_cut_length X n hl
  change (shape S ((X.val i).take l)).length = leafCut s n at hlen
  have hroot := List.prefix_iff_eq_take.mp
    (show shape S ((X.val i).take l) <+: s i by
      rw [he]; exact List.prefix_append _ _)
  rw [hlen] at hroot
  have hsuffix' : (s i).drop (leafCut s n) = (relativeShape S l (X.val i)).drop l := by
    rw [he,← hlen,List.drop_append,List.drop_length,Nat.sub_self,List.drop_zero,List.nil_append]
  have hsp : relativeShape S l (X.val i) =
      relativeShape (aboveCut S l) l (X.val i) := by
    calc
      relativeShape S l (X.val i) =
          relativeShape (belowCut S l ∪ aboveCut S l) l (X.val i) :=
        congrArg (fun U : Set Word => relativeShape U l (X.val i)) (cut_partition S l).symm
      _ = relativeShape (aboveCut S l) l (X.val i) :=
        relativeShape_splice (W := belowCut S l) (T := aboveCut S l)
          (X.val i) (fun _ h => h.2)
  refine ⟨hroot,?_⟩
  change (relativeShape (aboveCut S l) l (X.val i)).drop l = _
  rw [← hsp]
  exact hsuffix'.symm

theorem roots_of_equal_approx {s : Nat → Word} (X Q : Copy s)
    (n i : Nat) (hi : n ≤ i) (h : leafApprox X.val n = leafApprox Q.val n) :
    (X.val i).take (leafCut X.val n) =
      (Q.val i).take (leafCut Q.val n) := by
  cases n with
  | zero => simp [leafCut]
  | succ n =>
    let l := leafCut X.val (n+1)
    have hl : l = leafCut Q.val (n+1) := by
      change leafCut X.val (n+1) = leafCut Q.val (n+1)
      rw [leafCut_succ,leafCut_succ,leafApprox_eq_values X.property.1 Q.property.1
        h n (Nat.lt_succ_self _)]
    have hlev : level (Set.range X.val) l = level (Set.range Q.val) l :=
      level_eq_of_approx (by omega : n+1 ≠ 0) h hl le_rfl
    have hx : (X.val i).take l ∈ level (Set.range X.val) l :=
      prefix_level_of_leaf (show X.val i ∈ Set.range X.val from ⟨i,rfl⟩)
        (leaf_after_cut X hi)
    have hQlong : l ≤ (Q.val i).length := by
      rw [hl]
      exact leaf_after_cut Q hi
    have hq : (Q.val i).take l ∈ level (Set.range X.val) l := by
      rw [hlev]
      exact prefix_level_of_leaf (show Q.val i ∈ Set.range Q.val from ⟨i,rfl⟩) hQlong
    have hxshape := (compressed_root_and_suffix X (n+1) i hi).1
    have hqshape := (compressed_root_and_suffix Q (n+1) i hi).1
    rw [← hl] at hqshape
    have hlocal := shape_eq_of_approx X.property.1 Q.property.1 (by omega)
      h hl ((Q.val i).take l) (by change ((Q.val i).take l).length ≤ l; simp)
    rw [← hlocal] at hqshape
    rw [← hl]
    apply compression_level_injOn (Set.range X.val) 0 l hx hq
    exact hxshape.trans hqshape.symm

/-- Exact relative-compression equality for corresponding tail
leaves in a fixed approximation. The suffix is the base suffix;
the root is the actual root recovered from the recorded pair. -/
theorem normalized_tail_eq_of_approx {s : Nat → Word} (X Q : Copy s)
    (n i : Nat) (hi : n ≤ i) (h : leafApprox X.val n = leafApprox Q.val n) :
    relativeShape (aboveCut (Set.range X.val) (leafCut X.val n))
      (leafCut X.val n) (X.val i) =
    relativeShape (aboveCut (Set.range Q.val) (leafCut Q.val n))
      (leafCut Q.val n) (Q.val i) := by
  let l := leafCut X.val n
  let k := leafCut Q.val n
  let u := relativeShape (aboveCut (Set.range X.val) l) l (X.val i)
  let v := relativeShape (aboveCut (Set.range Q.val) k) k (Q.val i)
  have hr : u.take l = v.take k := by
    dsimp [u,v]
    rw [relativeShape_take_root _ _ _ (leaf_after_cut X hi),
      relativeShape_take_root _ _ _ (leaf_after_cut Q hi)]
    exact roots_of_equal_approx X Q n i hi h
  have ht : u.drop l = v.drop k :=
    (compressed_root_and_suffix X n i hi).2.trans
      (compressed_root_and_suffix Q n i hi).2.symm
  change u = v
  calc
    u = u.take l ++ u.drop l := (List.take_append_drop _ _).symm
    _ = v.take k ++ v.drop k := by rw [hr,ht]
    _ = v := List.take_append_drop _ _

end PosetDiariesFatTrees.CopySpace
