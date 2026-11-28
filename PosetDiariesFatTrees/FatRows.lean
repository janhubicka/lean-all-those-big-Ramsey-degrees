import PosetDiariesFatTrees.ShapeCoordinates
import SuccessorTree.FatTree.ShapeCorrespondence

/-! Merge any prescribed finite blocks of rows, using the upstream
tail-coordinate construction. On our parameter-free successor tree,
equality of top nodes of rows implies equality of their immediate
successor images under canonical row extensions. Consequently every
merged row has its entire lift contained in the corresponding old
interval. No assumption of surjectivity of a selected subcone is used. -/
namespace PosetDiariesFatTrees.RootedWord

open SuccessorTree SuccessorTree.SMTree

variable {A : Set Word} [Finite A]
variable (H : SMTree (sTree (R := A)))

theorem child_length (x : RootedWord A) (c : Letter) :
    (child x c).tail.length = x.tail.length + 1 := by
  simp [child]

theorem rowExtension_child (U : FatTree H) (i : Nat)
    (x : RootedWord A) (hx : LevelTree.lev x = U.cut i) (c : Letter) :
    U.rowExtension H i (child x c) =
      child ((U.row i).representative H x) c := by
  have hp := shape_child (U.rowExtension H i).map x c
  have hrow := U.rowExtension_agrees H i x hx.le
  have hl : LevelTree.lev (child x c) = U.cut i + 1 := by
    change (child x c).tail.length = U.cut i + 1
    change x.tail.length = U.cut i at hx
    rw [child_length, hx]
  have him : LevelTree.lev (U.rowExtension H i (child x c)) =
      U.cut (i+1) := by
    rw [← H.levelMap_eq (U.rowExtension H i).map, hl,
      U.rowExtension_level_succ H i]
  have htop : LevelTree.lev (U.rowExtension H i x) =
      (U.row i).rowEndLevel H := by
    rw [← H.levelMap_eq (U.rowExtension H i).map, hx,
      U.rowExtension_level_at_cut H i]
  have hsame : LevelTree.lev (child (U.rowExtension H i x) c) =
      LevelTree.lev (U.rowExtension H i (child x c)) := by
    change (child (U.rowExtension H i x) c).tail.length = _
    rw [child_length]
    change LevelTree.lev (U.rowExtension H i x) + 1 = _
    rw [htop, U.row_cut i, him]
  have he := LevelTree.same_level_of_le hp hsame
  rw [hrow] at he
  exact he.symm

theorem covBy_child_exists {x y : RootedWord A} (h : x ⋖ y) :
    ∃ c : Letter, y = child x c := by
  obtain ⟨p,c,hc⟩ := (sTree (R := A)).s3 h
  change successor x p c = some y at hc
  cases p with
  | nil => exact ⟨c,(Option.some.inj hc).symm⟩
  | cons z p => simp [successor] at hc

/-- A merge is specified by a cofinal selection of old cuts and a
one-dimensional approximation on each corresponding source level. -/
noncomputable def mergeRows (U : FatTree H) (φ : Nat → Nat)
    (hφ : StrictMono φ) (h0 : φ 0 = 0)
    (r : (i : Nat) → AM H (U.cut (φ i)) 1)
    (hr : ∀ i, (r i).topLevel H = U.cut (φ i) + (φ (i+1)-φ i-1)) :
    FatTree H where
  cut i := U.cut (φ i)
  cut_zero := by rw [h0,U.cut_zero]
  row i := FatTree.tailCoordinateRow H U (φ i) (r i)
  row_cut := by
    intro i
    have h := FatTree.tailCoordinateRow_end H U (φ i)
      (φ (i+1)-φ i-1) (r i) (hr i)
    have hlt : φ i < φ (i+1) := hφ (Nat.lt_succ_self i)
    have he : φ i + (φ (i+1)-φ i-1) + 1 = φ (i+1) := by omega
    rw [he] at h
    exact h

/-- The whole-level containment needed for fat reduction. In particular,
it is stronger than just covering nodes in the range of a composition. -/
theorem mergeRows_reduces (U : FatTree H) (φ : Nat → Nat)
    (hφ : StrictMono φ) (h0 : φ 0 = 0)
    (r : (i : Nat) → AM H (U.cut (φ i)) 1)
    (hr : ∀ i, (r i).topLevel H = U.cut (φ i) + (φ (i+1)-φ i-1)) :
    FatTree.Reduces H (mergeRows H U φ hφ h0 r hr) U := by
  let V := mergeRows H U φ hφ h0 r hr
  refine ⟨{
    index := φ
    index_strict := hφ
    cut_eq := fun _ => rfl
    lift_subset := ?_ }⟩
  intro i z hz
  change z ∈ V.oneLift H i (TreeLevel (T := RootedWord A) (V.cut i)) at hz
  obtain ⟨w,⟨x,hx,hcover⟩,rfl⟩ := hz
  have hx' : LevelTree.lev x = U.cut (φ i) := hx
  obtain ⟨c,rfl⟩ := covBy_child_exists hcover
  let k := φ (i+1)-φ i-1
  have hlt : φ i < φ (i+1) := hφ (Nat.lt_succ_self i)
  have he : φ i + k + 1 = φ (i+1) := by dsimp [k]; omega
  obtain ⟨y,hy,hxy⟩ := FatTree.tailCoordinateRow_range H U (φ i) k (r i) (hr i) x hx'
  have hyLev : LevelTree.lev y = U.cut (φ i+k) :=
    U.liftSteps_subset_level H (φ i) k (fun _ h => h) hy
  have hrow : (V.row i).representative H x =
      (U.row (φ i+k)).representative H y := hxy
  have hxV : LevelTree.lev x = V.cut i := hx
  rw [rowExtension_child H V i x hxV, hrow,
    ← rowExtension_child H U (φ i+k) y hyLev]
  change U.rowExtension H (φ i+k) (child y c) ∈
    U.liftSteps H (φ i) (φ (i+1)-φ i) (TreeLevel (T := RootedWord A) (U.cut (φ i)))
  have hsteps : φ (i+1)-φ i = k+1 := by dsimp [k]; omega
  rw [hsteps, U.liftSteps_add H (φ i) k 1]
  change U.rowExtension H (φ i+k) (child y c) ∈
    U.oneLift H (φ i+k) (U.liftSteps H (φ i) k
      (TreeLevel (T := RootedWord A) (U.cut (φ i))))
  exact ⟨child y c, ⟨y,hy,child_cover y c⟩,rfl⟩

end PosetDiariesFatTrees.RootedWord
