import PosetDiariesFatTrees.BoringLevels
import PosetDiariesFatTrees.CompressionTransport

/-! Compression of a compatible family is isometric at every common
prefix cut. At boring coordinates the old distance stays unchanged;
at retained coordinates both distances obey the same maximum formula.
This removes the separate meet-level argument from converse lifting. -/
namespace PosetDiariesFatTrees

theorem wordDelta_append_letter {u v : Word} (h : u.length = v.length)
    (a b : Letter) :
    wordDelta (u ++ [a]) (v ++ [b]) =
      max (wordDelta u v) (b.val-a.val) := by
  have he := wordDelta_insert h (m := u.length) le_rfl a b
  have h' : v.insertIdx u.length b = v ++ [b] := by rw [h,List.insertIdx_length_self]
  rw [List.insertIdx_length_self,h'] at he
  exact he

theorem relativeShape_append_letter (S : Set Word) (l : Nat)
    (w : Word) (a : Letter) :
    relativeShape S l (w ++ [a]) =
      if w.length < l ∨ Interesting S w.length then
        relativeShape S l w ++ [a] else relativeShape S l w := by
  classical
  unfold relativeShape
  rw [List.zipIdx_append]
  simp only [Nat.zero_add,List.zipIdx_singleton,List.filter_append,List.map_append]
  split <;> simp [*]

theorem take_succ_letter (w : Word) {k : Nat} (hk : k < w.length) :
    w.take (k+1) = w.take k ++ [letterAt w k] := by
  rw [letterAt_get _ _ hk,List.take_append_getElem hk]

theorem prefix_level_of_leaf {S : Set Word} {u : Word} (hu : u ∈ S)
    {k : Nat} (hk : k ≤ u.length) : u.take k ∈ level S k :=
  ⟨⟨u,hu,List.take_prefix _ _⟩,by simp [hk]⟩

/-- Both compressed lengths agree, and the directed distance of
the two prefixes is the distance of their compressions. -/
theorem compressed_prefix_isometry {S : Set Word} (hc : PairwiseCompatible S)
    (l : Nat) {u v : Word} (hu : u ∈ S) (hv : v ∈ S)
    (k : Nat) (hku : k ≤ u.length) (hkv : k ≤ v.length) :
    let u' := relativeShape S l (u.take k)
    let v' := relativeShape S l (v.take k)
    u'.length = v'.length ∧ wordDelta u' v' = wordDelta (u.take k) (v.take k) := by
  classical
  induction k with
  | zero => simp [relativeShape]
  | succ k ih =>
    have hku' : k ≤ u.length := by omega
    have hkv' : k ≤ v.length := by omega
    have hul : (u.take k).length = k := by simp [hku']
    have hvl : (v.take k).length = k := by simp [hkv']
    obtain ⟨hlen,hd⟩ := ih hku' hkv'
    change (relativeShape S l (u.take (k+1))).length =
      (relativeShape S l (v.take (k+1))).length ∧
      wordDelta (relativeShape S l (u.take (k+1)))
        (relativeShape S l (v.take (k+1))) =
        wordDelta (u.take (k+1)) (v.take (k+1))
    rw [take_succ_letter u (by omega),take_succ_letter v (by omega),
      relativeShape_append_letter,relativeShape_append_letter,hul,hvl]
    by_cases h : k < l ∨ Interesting S k
    · simp only [if_pos h,List.length_append,List.length_singleton,hlen]
      rw [wordDelta_append_letter hlen,
        wordDelta_append_letter (hul.trans hvl.symm),hd]
      exact ⟨rfl,rfl⟩
    · simp only [if_neg h]
      refine ⟨hlen,?_⟩
      have hbor : ¬ Interesting S k := fun hi => h (Or.inr hi)
      let x : level S (k+1) := ⟨u.take (k+1),prefix_level_of_leaf hu hku⟩
      let y : level S (k+1) := ⟨v.take (k+1),prefix_level_of_leaf hv hkv⟩
      have he := boring_level_distance hc hbor x y
      change wordDelta (u.take (k+1)) (v.take (k+1)) =
        wordDelta ((u.take (k+1)).take k) ((v.take (k+1)).take k) at he
      rw [List.take_take,List.take_take,Nat.min_eq_left (Nat.le_succ _)] at he
      rw [← take_succ_letter u (by omega),← take_succ_letter v (by omega),he]
      exact hd

/-- At a skipped level a prescribed letter is non-expansive with respect
to the compressed preceding prefixes, even if two such prefixes coincide. -/
theorem skipped_letter_nonexpansive {S : Set Word} (hc : PairwiseCompatible S)
    {l k : Nat} {u v : Word} (hu : u ∈ S) (hv : v ∈ S)
    (hku : k < u.length) (hkv : k < v.length) (hb : ¬ Interesting S k) :
    (letterAt v k).val ≤ (letterAt u k).val +
      wordDelta (relativeShape S l (u.take k)) (relativeShape S l (v.take k)) := by
  have h := (compressed_prefix_isometry hc l hu hv k hku.le hkv.le).2
  rw [h]
  let x : level S (k+1) := ⟨u.take (k+1),prefix_level_of_leaf hu hku⟩
  let y : level S (k+1) := ⟨v.take (k+1),prefix_level_of_leaf hv hkv⟩
  have he := boring_level_distance hc hb x y
  change wordDelta (u.take (k+1)) (v.take (k+1)) =
    wordDelta ((u.take (k+1)).take k) ((v.take (k+1)).take k) at he
  rw [List.take_take,List.take_take,Nat.min_eq_left (Nat.le_succ _)] at he
  have hd := wordDelta_coordinate
    (u := u.take (k+1)) (v := v.take (k+1)) (i := k)
    (by simp [show k+1 ≤ u.length by omega]) (by simp [show k+1 ≤ v.length by omega])
  rw [coord_take _ (Nat.lt_succ_self k),coord_take _ (Nat.lt_succ_self k),he] at hd
  change coord v k ≤ coord u k + _
  omega

end PosetDiariesFatTrees
