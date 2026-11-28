import PosetDiariesFatTrees.WordMetric
import Init.Data.List.Nat.InsertIdx

/-! Single-coordinate insertion in the rooted word tree.  Non-expansive
labels at the inserted level yield isometric shape maps.  In particular
copying an earlier coordinate is the M3 duplication map. -/
namespace PosetDiariesFatTrees

theorem coord_insert_before (u : Word) (a : Letter) {i m : Nat} (h : i < m) :
    coord (u.insertIdx m a) i = coord u i := by
  unfold coord
  rw [List.getElem?_insertIdx_of_lt h]

theorem coord_insert_after (u : Word) (a : Letter) {i m : Nat} (h : m < i) :
    coord (u.insertIdx m a) i = coord u (i-1) := by
  unfold coord
  rw [List.getElem?_insertIdx_of_gt h]

theorem coord_insert_at (u : Word) (a : Letter) {m : Nat} (h : m ≤ u.length) :
    coord (u.insertIdx m a) m = a.val := by
  unfold coord
  rw [List.getElem?_insertIdx_self, if_pos h]
  rfl

theorem wordDelta_insert {u v : Word} {m : Nat} (hlen : u.length = v.length)
    (hm : m ≤ u.length) (a b : Letter) :
    wordDelta (u.insertIdx m a) (v.insertIdx m b) =
      max (wordDelta u v) (b.val - a.val) := by
  have hm' : m ≤ v.length := by omega
  have hu : (u.insertIdx m a).length = u.length + 1 :=
    List.length_insertIdx_of_le_length hm a
  have hv : (v.insertIdx m b).length = v.length + 1 :=
    List.length_insertIdx_of_le_length hm' b
  apply Nat.le_antisymm
  · unfold wordDelta
    apply Finset.sup_le_iff.mpr
    intro i hi
    have hin := Finset.mem_range.mp hi
    have hiu : i < u.length + 1 := by omega
    have hiv : i < v.length + 1 := by omega
    rcases lt_trichotomy i m with h | rfl | h
    · rw [coord_insert_before u a h, coord_insert_before v b h]
      exact (wordDelta_coordinate (u := u) (v := v) (i := i)
        (by omega) (by omega)).trans (le_max_left _ _)
    · rw [coord_insert_at u a hm, coord_insert_at v b hm']
      exact le_max_right _ _
    · rw [coord_insert_after u a h, coord_insert_after v b h]
      exact (wordDelta_coordinate (u := u) (v := v) (i := i-1)
        (by omega) (by omega)).trans (le_max_left _ _)
  · apply max_le
    · change (Finset.range (min u.length v.length)).sup
        (fun i => coord v i - coord u i) ≤ wordDelta (u.insertIdx m a) (v.insertIdx m b)
      apply Finset.sup_le_iff.mpr
      intro i hi
      have hin := Finset.mem_range.mp hi
      have hiu : i < u.length := lt_of_lt_of_le hin (min_le_left _ _)
      have hiv : i < v.length := lt_of_lt_of_le hin (min_le_right _ _)
      by_cases h : i < m
      · have hk := wordDelta_coordinate
          (u := u.insertIdx m a) (v := v.insertIdx m b) (i := i)
          (by omega) (by omega)
        rw [coord_insert_before u a h, coord_insert_before v b h] at hk
        exact hk
      · have hk := wordDelta_coordinate
          (u := u.insertIdx m a) (v := v.insertIdx m b) (i := i+1)
          (by omega) (by omega)
        rw [coord_insert_after u a (show m < i+1 by omega),
          coord_insert_after v b (show m < i+1 by omega)] at hk
        simpa only [Nat.add_sub_cancel] using hk
    · have h := wordDelta_coordinate
        (u := u.insertIdx m a) (v := v.insertIdx m b) (i := m)
        (by omega) (by omega)
      rw [coord_insert_at u a hm, coord_insert_at v b hm'] at h
      exact h

/-- Insertion before the end commutes with extending a word at its end. -/
theorem insertIdx_append_of_le (u v : Word) (a : Letter) {m : Nat}
    (hm : m ≤ u.length) :
    (u ++ v).insertIdx m a = u.insertIdx m a ++ v := by
  induction u generalizing m with
  | nil =>
    have h : m = 0 := by simpa using hm
    subst m
    rfl
  | cons c u ih =>
    cases m with
    | zero => rfl
    | succ m =>
      have hm' : m ≤ u.length := by simpa using hm
      simp [ih hm']

theorem append_insertIdx (u v : Word) (a : Letter) (m : Nat) :
    (u ++ v).insertIdx (u.length + m) a = u ++ v.insertIdx m a := by
  induction u with
  | nil => simp
  | cons c u ih =>
    simp [Nat.succ_add, ih]

namespace RootedWord

variable {A : Set Word} [Finite A]

/-- Insert at relative level m, using only the predecessor at that level. -/
def gapFun (m : Nat) (e : RootedWord A → Letter) (x : RootedWord A) :
    RootedWord A :=
  ⟨x.root, x.tail.insertIdx m (e (cut x m))⟩

theorem gap_length (m : Nat) (e : RootedWord A → Letter) (x : RootedWord A) :
    (gapFun m e x).tail.length = if m ≤ x.tail.length then x.tail.length + 1
      else x.tail.length := List.length_insertIdx

theorem gap_erase (m : Nat) (e : RootedWord A → Letter) (x : RootedWord A) :
    (gapFun m e x).tail.eraseIdx m = x.tail :=
  List.eraseIdx_insertIdx_self _

theorem gap_eq_below (m : Nat) (e : RootedWord A → Letter) (x : RootedWord A)
    (h : x.tail.length < m) : gapFun m e x = x := by
  apply RootedWord.ext
  · rfl
  · exact List.insertIdx_of_length_lt h

theorem gap_child_le (m : Nat) (e : RootedWord A → Letter)
    (x : RootedWord A) (c : Letter) :
    child (gapFun m e x) c ≤ gapFun m e (child x c) := by
  by_cases hm : m ≤ x.tail.length
  · have hc : cut (child x c) m = cut x m := by
      apply RootedWord.ext
      · rfl
      · exact List.take_append_of_le_length hm
    have ht : (gapFun m e (child x c)).tail =
        (gapFun m e x).tail ++ [c] := by
      change (x.tail ++ [c]).insertIdx m (e (cut (child x c) m)) =
        x.tail.insertIdx m (e (cut x m)) ++ [c]
      rw [hc, insertIdx_append_of_le _ _ _ hm]
    apply le_iff.mpr
    exact ⟨rfl, by rw [ht]; exact List.prefix_rfl⟩
  · have hx : gapFun m e x = x := gap_eq_below m e x (by omega)
    rw [hx]
    by_cases h : m ≤ (child x c).tail.length
    · have he : m = (child x c).tail.length := by
        have hl : (child x c).tail.length = x.tail.length + 1 := by simp [child]
        omega
      apply le_iff.mpr
      refine ⟨rfl, ?_⟩
      change (child x c).tail <+:
        (child x c).tail.insertIdx m (e (cut (child x c) m))
      rw [he, List.insertIdx_length_self]
      exact List.prefix_append _ _
    · rw [gap_eq_below m e (child x c) (by omega)]

def gapMap (m : Nat) (e : RootedWord A → Letter) : AmbientShape (A := A) where
  toFun := gapFun m e
  injective' := by
    intro x y h
    have hr := congrArg RootedWord.root h
    have ht := congrArg (fun z : RootedWord A => z.tail.eraseIdx m) h
    rw [gap_erase, gap_erase] at ht
    exact RootedWord.ext hr ht
  level_preserving' := by
    intro x y h
    change x.tail.length = y.tail.length at h
    change (gapFun m e x).tail.length = (gapFun m e y).tail.length
    rw [gap_length, gap_length, h]
  weak_succ' := by
    intro x y p c h
    change successor x p c = some y at h
    cases p with
    | cons z p => simp [successor] at h
    | nil =>
      have he : child x c = y := Option.some.inj h
      subst y
      exact ⟨child (gapFun m e x) c, rfl, gap_child_le m e x c⟩
  root_le' := by
    intro x h
    change x.tail.length = 0 at h
    refine ⟨rfl, ?_⟩
    have hx : x.tail = [] := List.length_eq_zero_iff.mp h
    rw [hx]
    exact List.nil_prefix

theorem gap_absolute {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (m : Nat) (e : RootedWord A → Letter) (x : RootedWord A) :
    (gapFun m e x).absolute = x.absolute.insertIdx (l+m) (e (cut x m)) := by
  change x.root.val ++ x.tail.insertIdx m (e (cut x m)) =
    (x.root.val ++ x.tail).insertIdx (l+m) (e (cut x m))
  rw [← hl x.root.val x.root.property, append_insertIdx]

theorem cut_absolute {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (m : Nat) (x : RootedWord A) :
    (cut x m).absolute = x.absolute.take (l+m) := by
  change x.root.val ++ x.tail.take m = (x.root.val ++ x.tail).take (l+m)
  rw [List.take_append]
  simp [hl x.root.val x.root.property, List.take_of_length_le]

theorem gap_isometric {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (m : Nat) (e : RootedWord A → Letter)
    (he : ∀ x y : RootedWord A, x.tail.length = m → y.tail.length = m →
      (e y).val ≤ (e x).val + wordDelta x.absolute y.absolute) :
    gapMap m e ∈ isometricMaps (A := A) := by
  intro x y hxy
  change wordDelta (gapFun m e x).absolute (gapFun m e y).absolute =
    wordDelta x.absolute y.absolute
  by_cases hm : m ≤ x.tail.length
  · have hm' : m ≤ y.tail.length := by omega
    have hlenx := absolute_length hl x
    have hleny := absolute_length hl y
    rw [gap_absolute hl, gap_absolute hl,
      wordDelta_insert (by omega) (by omega)]
    have ht := he (cut x m) (cut y m) (cut_length x hm) (cut_length y hm')
    rw [cut_absolute hl, cut_absolute hl] at ht
    have hd := wordDelta_take_le x.absolute y.absolute (l+m)
    exact max_eq_left (by omega)
  · rw [gap_eq_below m e x (by omega), gap_eq_below m e y (by omega)]

theorem gap_skipsOnly [Nonempty A] (m : Nat) (e : RootedWord A → Letter) :
    (gapMap m e).SkipsOnly m := by
  classical
  ext k
  constructor
  · rintro ⟨x,hx⟩
    change (gapFun m e x).tail.length = k at hx
    change k ≠ m
    rw [gap_length] at hx
    split at hx <;> omega
  · intro hk
    change k ≠ m at hk
    let r : A := Classical.choice inferInstance
    let n := if k < m then k else k-1
    let x : RootedWord A := ⟨r, List.replicate n 1⟩
    refine ⟨x, ?_⟩
    change (gapFun m e x).tail.length = k
    rw [gap_length]
    simp only [x, List.length_replicate, n]
    split <;> split <;> omega

end RootedWord
end PosetDiariesFatTrees
