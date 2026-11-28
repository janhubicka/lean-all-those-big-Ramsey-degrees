import PosetDiariesFatTrees.GapDuplication
import Init.Data.List.Nat.Erase

/-! Removing a skipped coordinate from an isometric rooted shape map
preserves its shape and its directed distances. No M2 or M3 assumption
is used in this deletion proof. -/
namespace PosetDiariesFatTrees

theorem letterAt_erase_before (u : Word) {i m : Nat} (h : i < m) :
    letterAt (u.eraseIdx m) i = letterAt u i := by
  unfold letterAt
  rw [List.getElem?_eraseIdx_of_lt h]

theorem letterAt_erase_after (u : Word) {i m : Nat} (h : m < i) :
    letterAt (u.eraseIdx m) (i-1) = letterAt u i := by
  unfold letterAt
  rw [List.getElem?_eraseIdx_of_ge (show m ≤ i-1 by omega)]
  have he : i-1+1 = i := by omega
  rw [he]

theorem wordDelta_erase_le (u v : Word) (m : Nat) :
    wordDelta (u.eraseIdx m) (v.eraseIdx m) ≤ wordDelta u v := by
  change (Finset.range (min (u.eraseIdx m).length (v.eraseIdx m).length)).sup
    (fun i => coord (v.eraseIdx m) i - coord (u.eraseIdx m) i) ≤ wordDelta u v
  apply Finset.sup_le_iff.mpr
  intro i hi
  have hin := Finset.mem_range.mp hi
  have hu : i < (u.eraseIdx m).length := lt_of_lt_of_le hin (min_le_left _ _)
  have hv : i < (v.eraseIdx m).length := lt_of_lt_of_le hin (min_le_right _ _)
  have hlu := List.length_eraseIdx_le u m
  have hlv := List.length_eraseIdx_le v m
  by_cases him : i < m
  · change (letterAt (v.eraseIdx m) i).val - (letterAt (u.eraseIdx m) i).val ≤ _
    rw [letterAt_erase_before v him, letterAt_erase_before u him]
    exact wordDelta_coordinate (by omega) (by omega)
  · have hm : m < u.length := by omega
    have hm' : m < v.length := by omega
    rw [List.length_eraseIdx_of_lt hm] at hu
    rw [List.length_eraseIdx_of_lt hm'] at hv
    change (letterAt (v.eraseIdx m) i).val - (letterAt (u.eraseIdx m) i).val ≤ _
    have he (w : Word) : letterAt (w.eraseIdx m) i = letterAt w (i+1) := by
      unfold letterAt
      rw [List.getElem?_eraseIdx_of_ge (by omega)]
    rw [he v, he u]
    exact wordDelta_coordinate (by omega) (by omega)

theorem insert_erase_restore (u : Word) {m : Nat} (hm : m < u.length) :
    (u.eraseIdx m).insertIdx m (letterAt u m) = u := by
  induction u generalizing m with
  | nil => simp at hm
  | cons c u ih =>
    cases m with
    | zero => rfl
    | succ m =>
      have hm' : m < u.length := by simpa using hm
      change c :: (u.eraseIdx m).insertIdx m (letterAt u m) = c :: u
      rw [ih hm']

namespace RootedWord

open SuccessorTree

variable {A : Set Word} [Finite A]

theorem shape_level_strict (F : AmbientShape (A := A)) {x y : RootedWord A}
    (h : x.tail.length < y.tail.length) :
    (F x).tail.length < (F y).tail.length :=
  F.level_lt_of_level_lt h

theorem shape_level_eq (F : AmbientShape (A := A)) {x y : RootedWord A}
    (h : x.tail.length = y.tail.length) :
    (F x).tail.length = (F y).tail.length :=
  F.level_eq_of_level_eq h

theorem shape_level_reflect (F : AmbientShape (A := A)) {x y : RootedWord A}
    (h : (F x).tail.length = (F y).tail.length) :
    x.tail.length = y.tail.length := by
  rcases lt_trichotomy x.tail.length y.tail.length with hlt | he | hlt
  · have h' := shape_level_strict F hlt
    omega
  · exact he
  · have h' := shape_level_strict F hlt
    omega

theorem skipped_ne (F : AmbientShape (A := A)) {m : Nat} (hs : F.Skips m)
    (x : RootedWord A) : (F x).tail.length ≠ m := by
  intro h
  exact hs ⟨x,h⟩

def deletion (F : AmbientShape (A := A)) (m : Nat) (x : RootedWord A) : RootedWord A :=
  ⟨(F x).root, (F x).tail.eraseIdx m⟩

theorem deletion_length (F : AmbientShape (A := A)) (m : Nat) (x : RootedWord A) :
    (deletion F m x).tail.length =
      if m < (F x).tail.length then (F x).tail.length-1 else (F x).tail.length :=
  List.length_eraseIdx

theorem deletion_eq_below (F : AmbientShape (A := A)) (m : Nat) (x : RootedWord A)
    (h : (F x).tail.length ≤ m) : deletion F m x = F x := by
  apply RootedWord.ext
  · rfl
  · exact List.eraseIdx_of_length_le h

def erasePosition (m k : Nat) : Nat := if k < m then k else k-1

theorem deletion_letter (F : AmbientShape (A := A)) {m k : Nat} (hk : k ≠ m)
    (x : RootedWord A) :
    letterAt (deletion F m x).tail (erasePosition m k) = letterAt (F x).tail k := by
  by_cases h : k < m
  · simp only [erasePosition, if_pos h]
    exact letterAt_erase_before (F x).tail h
  · simp only [erasePosition, if_neg h]
    exact letterAt_erase_after (F x).tail (by omega)

theorem deletion_injective (F : AmbientShape (A := A)) {m : Nat} (hs : F.Skips m) :
    Function.Injective (deletion F m) := by
  intro x y he
  have hlen := congrArg (fun z : RootedWord A => z.tail.length) he
  rw [deletion_length, deletion_length] at hlen
  have hnx := skipped_ne F hs x
  have hny := skipped_ne F hs y
  have hF : (F x).tail.length = (F y).tail.length := by
    split at hlen <;> split at hlen <;> omega
  have hxy := shape_level_reflect F hF
  apply RootedWord.ext
  · have hr := congrArg RootedWord.root he
    change (F x).root = (F y).root at hr
    rwa [shape_root F x, shape_root F y] at hr
  · apply List.ext_getElem hxy
    intro i hi hj
    have hix := (shape_copied F x hi).2
    have hiy := (shape_copied F y hj).2
    have hlevel : (F (cut x i)).tail.length = (F (cut y i)).tail.length :=
      shape_level_eq F ((cut_length x hi.le).trans (cut_length y hj.le).symm)
    have hx := deletion_letter F (skipped_ne F hs (cut x i)) x
    have hy := deletion_letter F (skipped_ne F hs (cut y i)) y
    rw [hix] at hx
    rw [hiy] at hy
    rw [hlevel, he] at hx
    rw [← letterAt_get x.tail i hi, ← letterAt_get y.tail i hj]
    exact hx.symm.trans hy

theorem deletion_child_le (F : AmbientShape (A := A)) {m : Nat} (hs : F.Skips m)
    (x : RootedWord A) (c : Letter) :
    child (deletion F m x) c ≤ deletion F m (child x c) := by
  have hp := shape_child F x c
  apply le_iff.mpr
  refine ⟨(le_iff.mp hp).1, ?_⟩
  have hpre := (le_iff.mp hp).2
  change (F x).tail ++ [c] <+: (F (child x c)).tail at hpre
  have her := hpre.eraseIdx m
  change (F x).tail.eraseIdx m ++ [c] <+: (F (child x c)).tail.eraseIdx m
  by_cases hm : m < (F x).tail.length
  · rw [List.eraseIdx_append_of_lt_length hm] at her
    exact her
  · have hm' : (F x).tail.length < m := by
      have hn := skipped_ne F hs x
      omega
    rw [List.eraseIdx_of_length_le hm'.le]
    rw [List.eraseIdx_of_length_le (l := (F x).tail ++ [c]) (by simp; omega)] at her
    exact her

def deletionMap (F : AmbientShape (A := A)) {m : Nat} (hs : F.Skips m) :
    AmbientShape (A := A) where
  toFun := deletion F m
  injective' := deletion_injective F hs
  level_preserving' := by
    intro x y h
    change (deletion F m x).tail.length = (deletion F m y).tail.length
    rw [deletion_length, deletion_length, shape_level_eq F h]
  weak_succ' := by
    intro x y p c h
    change successor x p c = some y at h
    cases p with
    | cons z p => simp [successor] at h
    | nil =>
      have he : child x c = y := Option.some.inj h
      subst y
      exact ⟨child (deletion F m x) c, rfl, deletion_child_le F hs x c⟩
  root_le' := by
    intro x h
    change x.tail.length = 0 at h
    refine ⟨(shape_root F x).symm, ?_⟩
    have hx : x.tail = [] := List.length_eq_zero_iff.mp h
    rw [hx]
    exact List.nil_prefix

theorem shape_distance_ge {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (x y : RootedWord A) (hxy : x.tail.length = y.tail.length) :
    wordDelta x.absolute y.absolute ≤ wordDelta (F x).absolute (F y).absolute := by
  have hxl := absolute_length hl x
  have hyl := absolute_length hl y
  have hFx := absolute_length hl (F x)
  have hFy := absolute_length hl (F y)
  change (Finset.range (min x.absolute.length y.absolute.length)).sup
    (fun i => coord y.absolute i - coord x.absolute i) ≤
      wordDelta (F x).absolute (F y).absolute
  apply Finset.sup_le_iff.mpr
  intro i hi
  have hin := Finset.mem_range.mp hi
  have hiu : i < x.absolute.length := lt_of_lt_of_le hin (min_le_left _ _)
  have hiv : i < y.absolute.length := lt_of_lt_of_le hin (min_le_right _ _)
  by_cases hil : i < l
  · have hd := wordDelta_coordinate (u := (F x).absolute) (v := (F y).absolute)
      (i := i) (by omega) (by omega)
    change coord ((F y).root.val ++ (F y).tail) i -
      coord ((F x).root.val ++ (F x).tail) i ≤ _ at hd
    rw [coord_append_left _ _ (by rw [hl (F y).root.val (F y).root.property]; exact hil),
      coord_append_left _ _ (by rw [hl (F x).root.val (F x).root.property]; exact hil),
      shape_root F y, shape_root F x] at hd
    change coord (y.root.val ++ y.tail) i - coord (x.root.val ++ x.tail) i ≤ _
    rw [coord_append_left _ _ (by rw [hl y.root.val y.root.property]; exact hil),
      coord_append_left _ _ (by rw [hl x.root.val x.root.property]; exact hil)]
    exact hd
  · let k := i-l
    have hkx : k < x.tail.length := by omega
    have hky : k < y.tail.length := by omega
    have hcX := shape_copied F x hkx
    have hcY := shape_copied F y hky
    have hlevel : (F (cut x k)).tail.length = (F (cut y k)).tail.length :=
      shape_level_eq F ((cut_length x hkx.le).trans (cut_length y hky.le).symm)
    let j := l+(F (cut x k)).tail.length
    have hjx : j < (F x).absolute.length := by dsimp [j]; omega
    have hjy : j < (F y).absolute.length := by dsimp [j]; omega
    have hd := wordDelta_coordinate (u := (F x).absolute) (v := (F y).absolute) hjx hjy
    change coord ((F y).root.val ++ (F y).tail) j -
      coord ((F x).root.val ++ (F x).tail) j ≤ _ at hd
    rw [coord_append_right _ _ (by rw [hl (F y).root.val (F y).root.property]; dsimp [j]; omega),
      coord_append_right _ _ (by rw [hl (F x).root.val (F x).root.property]; dsimp [j]; omega),
      hl (F y).root.val (F y).root.property, hl (F x).root.val (F x).root.property] at hd
    have hj : j-l = (F (cut x k)).tail.length := by dsimp [j]; omega
    rw [hj] at hd
    have hY := shape_copy_coord F y hky
    rw [← hlevel] at hY
    rw [hY, shape_copy_coord F x hkx] at hd
    change coord (y.root.val ++ y.tail) i - coord (x.root.val ++ x.tail) i ≤ _
    rw [coord_append_right _ _ (by rw [hl y.root.val y.root.property]; omega),
      coord_append_right _ _ (by rw [hl x.root.val x.root.property]; omega),
      hl y.root.val y.root.property, hl x.root.val x.root.property]
    exact hd

theorem deletion_isometric {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) {m : Nat} (hs : F.Skips m)
    (hF : F ∈ isometricMaps (A := A)) :
    deletionMap F hs ∈ isometricMaps (A := A) := by
  intro x y hxy
  apply Nat.le_antisymm
  · change wordDelta (deletion F m x).absolute (deletion F m y).absolute ≤ _
    have he (z : RootedWord A) :
        (deletion F m z).absolute = (F z).absolute.eraseIdx (l+m) := by
      change (F z).root.val ++ (F z).tail.eraseIdx m =
        ((F z).root.val ++ (F z).tail).eraseIdx (l+m)
      rw [List.eraseIdx_append_of_length_le (by rw [hl (F z).root.val (F z).root.property]; omega),
        hl (F z).root.val (F z).root.property]
      simp
    rw [he x, he y, ← hF x y hxy]
    exact wordDelta_erase_le _ _ _
  · exact shape_distance_ge hl (deletionMap F hs) x y hxy

end RootedWord
end PosetDiariesFatTrees
