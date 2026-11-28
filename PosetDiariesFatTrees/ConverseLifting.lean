import PosetDiariesFatTrees.InterestingEnumeration
import PosetDiariesFatTrees.CompressionDistance
import PosetDiariesFatTrees.PartialLifting

/-! Recover the partial insertion data from equality of compressed
words. Together with PartialLifting this gives the exact converse
lifting assertion of the manuscript. -/
namespace PosetDiariesFatTrees.RootedWord

variable {A : Set Word} [Finite A] [Nonempty A]
variable {S : Set (RootedWord A)} (g : S → RootedWord A)

def targetWords : Set Word := absolute '' Set.range g

theorem targetWords_mem (x : S) : (g x).absolute ∈ targetWords g :=
  ⟨g x,⟨x,rfl⟩,rfl⟩

section
variable {l : Nat}

local notation "Y" => targetWords g
local notation "copiedHeight" => interestingHeight Y l

theorem target_leaf_interesting (hl : ∀ a ∈ A, a.length = l) (x : S) :
    Interesting Y (l+(g x).tail.length) := by
  rw [← absolute_length hl (g x)]
  exact leaf_interesting (targetWords_mem g x)

theorem compressed_height (hl : ∀ a ∈ A, a.length = l)
    (hshape : ∀ x : S, relativeShape (targetWords g) l (g x).absolute = x.val.absolute) (x : S) :
    copiedHeight x.val.tail.length = (g x).tail.length := by
  have hI := target_leaf_interesting g hl x
  obtain ⟨r,hr⟩ := interestingHeight_covers hI
  have hreal : Interesting Y (l+copiedHeight r) := by rw [hr]; exact hI
  have hw : l+copiedHeight r = (g x).absolute.length := by rw [hr,absolute_length hl]
  have he := compression_at_interesting_cut Y l r (copiedHeight r) (g x).absolute
    hw.le le_rfl (fun i hi => interestingHeight_strict Y l hi) hreal
  rw [hw,List.take_of_length_le le_rfl,hshape x] at he
  have hlen := congrArg List.length he
  rw [absolute_length hl] at hlen
  simp only [List.length_map,List.length_range] at hlen
  have hq : x.val.tail.length = r := by omega
  rwa [← hq] at hr

theorem full_compressed_coordinates (hl : ∀ a ∈ A, a.length = l)
    (hshape : ∀ x : S, relativeShape (targetWords g) l (g x).absolute = x.val.absolute) (x : S) :
    x.val.absolute =
      (List.range (l+x.val.tail.length)).map
        (fun i => letterAt (g x).absolute (interestingIndex Y l i)) := by
  let r := x.val.tail.length
  have hr := compressed_height g hl hshape x
  change copiedHeight r = (g x).tail.length at hr
  have hreal : Interesting Y (l+copiedHeight r) := by
    rw [hr]
    exact target_leaf_interesting g hl x
  have hw : l+copiedHeight r = (g x).absolute.length := by rw [hr,absolute_length hl]
  have he := compression_at_interesting_cut Y l r (copiedHeight r) (g x).absolute
    hw.le le_rfl (fun i hi => interestingHeight_strict Y l hi) hreal
  rwa [hw,List.take_of_length_le le_rfl,hshape x] at he

theorem compressed_copied_letter (hl : ∀ a ∈ A, a.length = l)
    (hshape : ∀ x : S, relativeShape (targetWords g) l (g x).absolute = x.val.absolute) (x : S) (i : Nat) (hi : i < x.val.tail.length) :
    letterAt (g x).tail (copiedHeight i) = letterAt x.val.tail i := by
  have h := full_compressed_coordinates g hl hshape x
  have hidx : l+i < l+x.val.tail.length := by omega
  have hread := congrArg (fun w : Word => letterAt w (l+i)) h
  have hrange : l+i < (List.range (l+x.val.tail.length)).length := by simpa using hidx
  have hm : l+i < ((List.range (l+x.val.tail.length)).map
      (fun j => letterAt (g x).absolute (interestingIndex Y l j))).length := by
    simpa using hidx
  rw [letterAt_get _ _ hm,List.getElem_map,List.getElem_range] at hread
  rw [interestingIndex,if_neg (show ¬ l+i<l by omega),show l+i-l=i by omega] at hread
  change letterAt (x.val.root.val ++ x.val.tail) (l+i) =
    letterAt ((g x).root.val ++ (g x).tail) (l+copiedHeight i) at hread
  rw [letterAt_append_right _ _ (by rw [hl x.val.root.val x.val.root.property]; omega),
    letterAt_append_right _ _ (by rw [hl (g x).root.val (g x).root.property]; omega),
    hl x.val.root.val x.val.root.property,hl (g x).root.val (g x).root.property,
    show l+i-l=i by omega,show l+copiedHeight i-l=copiedHeight i by omega] at hread
  exact hread.symm

/-- A target cut between copied levels compresses to the corresponding
source prefix. This holds for every branch reaching that source level. -/
theorem compressed_at_gap (hl : ∀ a ∈ A, a.length = l)
    (hshape : ∀ x : S, relativeShape (targetWords g) l (g x).absolute = x.val.absolute) (x : S) {r j : Nat} (hx : r ≤ x.val.tail.length)
    (hj : j ≤ copiedHeight r) (hp : ∀ i < r, copiedHeight i < j) :
    relativeShape Y l ((g x).absolute.take (l+j)) = (cut x.val r).absolute := by
  have hheight := compressed_height g hl hshape x
  have hle : copiedHeight r ≤ (g x).tail.length := by
    rw [← hheight]
    exact (interestingHeight_strict Y l).monotone hx
  have hreal := interestingHeight_actual_below (target_leaf_interesting g hl x) hle
  have hw : l+j ≤ (g x).absolute.length := by
    rw [absolute_length hl]
    omega
  have he := compression_at_interesting_cut Y l r j (g x).absolute hw hj hp hreal
  have hlen := congrArg List.length he
  simp only [List.length_map,List.length_range] at hlen
  have hpre := relativeShape_prefix (S := Y) (l := l)
    (List.take_prefix (l+j) (g x).absolute)
  rw [hshape x] at hpre
  have ht := List.prefix_iff_eq_take.mp hpre
  rw [hlen] at ht
  simpa only [cut_absolute hl] using ht

theorem gap_not_interesting {r j : Nat} (hj : j < copiedHeight r)
    (hp : ∀ i < r, copiedHeight i < j) : ¬ Interesting Y (l+j) := by
  intro hI
  obtain ⟨i,hi⟩ := interestingHeight_covers hI
  have hil : i < r := (interestingHeight_strict Y l).lt_iff_lt.mp (by rwa [hi])
  have hh := hp i hil
  omega

theorem compressed_gap_inequality (hl : ∀ a ∈ A, a.length = l)
    (hshape : ∀ x : S, relativeShape (targetWords g) l (g x).absolute = x.val.absolute) (hc : PairwiseCompatible Y)
    {r j : Nat} (hj : j < copiedHeight r) (hp : ∀ i < r, copiedHeight i < j)
    (x y : S) (hx : r ≤ x.val.tail.length) (hy : r ≤ y.val.tail.length) :
    (letterAt (g y).tail j).val ≤ (letterAt (g x).tail j).val +
      wordDelta (cut x.val r).absolute (cut y.val r).absolute := by
  have hxl := compressed_height g hl hshape x
  have hyl := compressed_height g hl hshape y
  have h1 := (interestingHeight_strict Y l).monotone hx
  have h2 := (interestingHeight_strict Y l).monotone hy
  rw [hxl] at h1
  rw [hyl] at h2
  have hux : l+j < (g x).absolute.length := by rw [absolute_length hl]; omega
  have huy : l+j < (g y).absolute.length := by rw [absolute_length hl]; omega
  have h := skipped_letter_nonexpansive hc (l := l)
    (targetWords_mem g x) (targetWords_mem g y) hux huy
    (gap_not_interesting g hj hp)
  rw [compressed_at_gap g hl hshape x hx hj.le hp,
    compressed_at_gap g hl hshape y hy hj.le hp] at h
  change (letterAt ((g y).root.val ++ (g y).tail) (l+j)).val ≤
    (letterAt ((g x).root.val ++ (g x).tail) (l+j)).val + _ at h
  rw [letterAt_append_right _ _ (by rw [hl (g y).root.val (g y).root.property]; omega),
    letterAt_append_right _ _ (by rw [hl (g x).root.val (g x).root.property]; omega),
    hl (g y).root.val (g y).root.property,hl (g x).root.val (g x).root.property,
    show l+j-l=j by omega] at h
  exact h

/-- Exact converse lifting: the compressed image of each prescribed
word is that word, and the prescribed image respects its root.
The target family must be pairwise compatible. No extra hypothesis
on finite versus infinite sets, nor on a prescribed height, is needed. -/
theorem lift_compressed (hl : ∀ a ∈ A, a.length = l)
    (hshape : ∀ x : S, relativeShape (targetWords g) l (g x).absolute = x.val.absolute) (hroot : ∀ x : S, (g x).root = x.val.root)
    (hc : PairwiseCompatible Y) :
    ∃ F : AmbientShape (A := A), F ∈ isometricMaps (A := A) ∧
      ∀ x : S, F x.val = g x := by
  let P : PartialInsertion S g := {
    height := copiedHeight
    strict := interestingHeight_strict Y l
    roots := hroot
    lengths := fun x => (compressed_height g hl hshape x).symm
    copied := compressed_copied_letter g hl hshape
    gap := fun _ _ hj hp x y hx hy =>
      compressed_gap_inequality g hl hshape hc hj hp x y hx hy }
  exact P.exists_isometric_extension hl

end
end PosetDiariesFatTrees.RootedWord
