import PosetDiariesFatTrees.FatRows

/-! Associated-map comparison for merged fat rows. This part is independent
of the directed metric: only the parameter-free successor operation and
the agreement at the selected rows are needed. -/
namespace PosetDiariesFatTrees.RootedWord

open SuccessorTree SuccessorTree.SMTree

variable {A : Set Word} [Finite A]
variable (H : SMTree (sTree (R := A)))

theorem cut_eq_of_prefix {x y : RootedWord A} {n : Nat}
    (h : x ≤ y) (hn : x.tail.length = n) : cut y n = x := by
  apply RootedWord.ext
  · exact (le_iff.mp h).1.symm
  · change y.tail.take n = x.tail
    rw [← hn]
    exact (List.prefix_iff_eq_take.mp (le_iff.mp h).2).symm

theorem cut_child_eq (K : MMap H) (x : RootedWord A) (c : Letter) :
    cut (K (child x c)) ((K x).tail.length+1) = child (K x) c :=
  cut_eq_of_prefix (shape_child K.map x c) (child_length _ _)

theorem levelMap_tail_eq (K : MMap H) (x : RootedWord A) :
    H.levelMap K.map x.tail.length = (K x).tail.length :=
  H.levelMap_eq K.map

theorem partialMap_level_at (U : FatTree H) (n : Nat) (x : RootedWord A)
    (hx : x.tail.length = n) :
    (FatTree.partialMap H U n x).tail.length = U.cut n := by
  rw [← levelMap_tail_eq H, hx]
  simpa using FatTree.partialMap_level_tail H U n 0

theorem map_child_eq_of_length (K : MMap H) (x : RootedWord A) (c : Letter)
    (h : (K (child x c)).tail.length = (K x).tail.length+1) :
    K (child x c) = child (K x) c := by
  have hp := shape_child K.map x c
  have hl : LevelTree.lev (child (K x) c) = LevelTree.lev (K (child x c)) := by
    change (child (K x) c).tail.length = (K (child x c)).tail.length
    rw [child_length,h]
  exact (LevelTree.same_level_of_le hp hl).symm

theorem partialMap_child_at (U : FatTree H) (n : Nat) (x : RootedWord A)
    (hx : x.tail.length = n) (c : Letter) :
    FatTree.partialMap H U n (child x c) =
      child (FatTree.partialMap H U n x) c := by
  apply map_child_eq_of_length H
  have h := child_length x c
  rw [← levelMap_tail_eq H, ← levelMap_tail_eq H, h,hx,
    FatTree.partialMap_level_tail H U n 1]
  have h0 := FatTree.partialMap_level_tail H U n 0
  simp only [Nat.add_zero] at h0
  rw [h0]

theorem partialMap_child_last (U : FatTree H) (n : Nat) (x : RootedWord A)
    (hx : x.tail.length = n) (c : Letter) :
    FatTree.partialMap H U (n+1) (child x c) =
      child (FatTree.partialMap H U (n+1) x) c := by
  apply map_child_eq_of_length H
  rw [← levelMap_tail_eq H, ← levelMap_tail_eq H, child_length,hx,
    FatTree.partialMap_level_last H U n]
  have h := FatTree.partialMap_level_tail H U (n+1) 0
  have hp := U.cut_lt_succ H n
  simp only [Nat.add_zero] at h
  omega

theorem partialMap_interval (U : FatTree H) (a k : Nat) (x : RootedWord A) :
    FatTree.intervalMap H U a k (FatTree.partialMap H U a x) =
      FatTree.partialMap H U (a+k) x := by
  induction k with
  | zero => simp [FatTree.intervalMap_zero]
  | succ k ih =>
    rw [FatTree.intervalMap_snoc, MMap.comp_apply, ih]
    rw [show a+(k+1)=a+k+1 by omega,FatTree.partialMap_succ,MMap.comp_apply]

/-- The source cut before a merged row is just after the preceding
selected image level (or zero in the first row). -/
noncomputable def compositionCuts (K : MMap H) : Nat → Nat
  | 0 => 0
  | r+1 => H.levelMap K.map r+1

@[simp] theorem compositionCuts_zero (K : MMap H) :
    compositionCuts H K 0 = 0 := rfl

theorem compositionCuts_succ (K : MMap H) (r : Nat) :
    compositionCuts H K (r+1) = H.levelMap K.map r+1 := rfl

theorem compositionCuts_strict (K : MMap H) :
    StrictMono (compositionCuts H K) := by
  apply strictMono_nat_of_lt_succ
  intro r
  cases r with
  | zero => simp [compositionCuts]
  | succ r =>
    have h : H.levelMap K.map r < H.levelMap K.map (r+1) :=
      H.levelMap_strictMono K.map (Nat.lt_succ_self r)
    change H.levelMap K.map r+1 < H.levelMap K.map (r+1)+1
    omega

theorem compositionCuts_le (K : MMap H) (r : Nat) :
    compositionCuts H K r ≤ H.levelMap K.map r := by
  cases r with
  | zero => exact Nat.zero_le _
  | succ r =>
    have h : H.levelMap K.map r < H.levelMap K.map (r+1) :=
      H.levelMap_strictMono K.map (Nat.lt_succ_self r)
    change H.levelMap K.map r+1 ≤ H.levelMap K.map (r+1)
    omega

noncomputable def compositionBase (U : FatTree H) (K : MMap H)
    (r : Nat) (x : RootedWord A) : RootedWord A :=
  FatTree.partialMap H U (compositionCuts H K r)
    (cut (K x) (compositionCuts H K r))

theorem compositionBase_level (U : FatTree H) (K : MMap H)
    (r : Nat) (x : RootedWord A) (hx : x.tail.length = r) :
    (compositionBase H U K r x).tail.length =
      U.cut (compositionCuts H K r) := by
  apply partialMap_level_at H
  apply cut_length
  rw [← levelMap_tail_eq H K x,hx]
  exact compositionCuts_le H K r

/-- Exact alignment of a row with the intended composition at its
source nodes. The previous merged rows will place those nodes at the
specified base positions; the induction below proves that fact. -/
def RowsAligned (U V : FatTree H) (K : MMap H) : Prop :=
  ∀ r : Nat, ∀ x : RootedWord A, x.tail.length = r →
    (V.row r).representative H (compositionBase H U K r x) =
      FatTree.partialMap H U (compositionCuts H K (r+1)) (K x)

theorem aligned_partialMap (U V : FatTree H) (K : MMap H)
    (hcut : ∀ r, V.cut r = U.cut (compositionCuts H K r))
    (halign : RowsAligned H U V K) :
    ∀ r : Nat, ∀ x : RootedWord A, x.tail.length = r →
      FatTree.partialMap H V r x = compositionBase H U K r x := by
  intro r
  induction r with
  | zero =>
    intro x hx
    have hroot : (K x).root = x.root := shape_root K.map x
    have hnil : x.tail = [] := List.length_eq_zero_iff.mp hx
    change x = cut (K x) 0
    apply RootedWord.ext
    · exact hroot.symm
    · simp [cut,hnil]
  | succ r ih =>
    intro x hx
    let y := cut x r
    have hy : y.tail.length = r := cut_length x (by omega)
    let c := letterAt x.tail r
    have hchild : child y c = x := by
      have hp := child_prefix x (i := r) (by omega)
      apply RootedWord.ext
      · exact (le_iff.mp hp).1
      · apply (le_iff.mp hp).2.eq_of_length_le
        rw [child_length,hy,hx]
    have hbase : FatTree.partialMap H V r y = compositionBase H U K r y :=
      ih y hy
    have hlev : LevelTree.lev (compositionBase H U K r y) = V.cut r := by
      rw [hcut r]
      exact compositionBase_level H U K r y hy
    have hKlev : (K y).tail.length = H.levelMap K.map r := by
      rw [← levelMap_tail_eq H K y,hy]
    calc
      FatTree.partialMap H V (r+1) x =
          V.rowExtension H r (FatTree.partialMap H V r (child y c)) := by
        rw [hchild,FatTree.partialMap_succ,MMap.comp_apply]
      _ = V.rowExtension H r (child (compositionBase H U K r y) c) := by
        rw [partialMap_child_at H V r y hy,hbase]
      _ = child ((V.row r).representative H (compositionBase H U K r y)) c :=
        rowExtension_child H V r _ hlev c
      _ = child (FatTree.partialMap H U (compositionCuts H K (r+1)) (K y)) c := by
        rw [halign r y hy]
      _ = FatTree.partialMap H U (compositionCuts H K (r+1)) (child (K y) c) := by
        rw [compositionCuts_succ]
        exact (partialMap_child_last H U _ (K y) hKlev c).symm
      _ = compositionBase H U K (r+1) x := by
        unfold compositionBase
        have h := cut_child_eq H K y c
        rw [hchild,hKlev,← compositionCuts_succ H K r] at h
        rw [h]

/-- Once the rows are aligned, the associated map of the merged fat
tree is exactly the composition, not just a map with the same range. -/
theorem associatedMap_of_aligned_rows (U V : FatTree H) (K : MMap H)
    (hcut : ∀ r, V.cut r = U.cut (compositionCuts H K r))
    (halign : RowsAligned H U V K) :
    FatTree.associatedMap H V = MMap.comp H (FatTree.associatedMap H U) K := by
  apply MMap.ext_apply
  intro x
  let r := x.tail.length
  have hlev : LevelTree.lev x = r := rfl
  have hbase := aligned_partialMap H U V K hcut halign r x rfl
  have hz : LevelTree.lev (compositionBase H U K r x) = V.cut r := by
    rw [hcut r]
    exact compositionBase_level H U K r x rfl
  calc
    FatTree.associatedMap H V x =
        FatTree.partialMap H V (r+1) x := by rw [FatTree.associatedMap_apply,hlev]
    _ = V.rowExtension H r (compositionBase H U K r x) := by
      rw [FatTree.partialMap_succ,MMap.comp_apply,hbase]
    _ = (V.row r).representative H (compositionBase H U K r x) :=
      V.rowExtension_agrees H r _ hz.le
    _ = FatTree.partialMap H U (compositionCuts H K (r+1)) (K x) :=
      halign r x rfl
    _ = MMap.comp H (FatTree.associatedMap H U) K x := by
      rw [MMap.comp_apply,FatTree.associatedMap_apply,compositionCuts_succ]
      have h := levelMap_tail_eq H K x
      exact congrArg (fun n => FatTree.partialMap H U n (K x)) (by exact congrArg (·+1) h)

end PosetDiariesFatTrees.RootedWord
