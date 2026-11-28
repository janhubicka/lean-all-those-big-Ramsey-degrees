import PosetDiariesFatTrees.RootedMonoid

/-! Equivalence of the two descriptions of the concrete monoid.
The first unpassed source level r at a skipped target coordinate j is
characterised by j < lambda r and lambda i < j for every i < r.
All inserted letters are recovered on this level. This avoids cardinality
calculations for the set of earlier copied coordinates. -/
namespace PosetDiariesFatTrees.RootedWord

open SuccessorTree

variable {A : Set Word} [Finite A] [Nonempty A]

noncomputable def levelNode (n : Nat) : RootedWord A :=
  ⟨Classical.choice inferInstance, List.replicate n 1⟩

@[simp] theorem levelNode_length (n : Nat) :
    (levelNode (A := A) n).tail.length = n := by
  simp [levelNode]

noncomputable def imageHeight (F : AmbientShape (A := A)) (n : Nat) : Nat :=
  (F (levelNode n)).tail.length

theorem imageHeight_eq (F : AmbientShape (A := A)) (x : RootedWord A) :
    imageHeight F x.tail.length = (F x).tail.length :=
  shape_level_eq F (levelNode_length x.tail.length)

theorem imageHeight_mono (F : AmbientShape (A := A)) :
    StrictMono (imageHeight F) := by
  intro n m h
  apply shape_level_strict
  simpa only [levelNode_length] using h

/-- The explicit level-data description, stated for an upstream shape map.
There is no requirement on an inserted letter outside its prescribed
source level. Its values on later words are read at their predecessor
on that level. -/
def HasInsertionData (F : AmbientShape (A := A)) : Prop :=
  ∃ lam : Nat → Nat, StrictMono lam ∧
    (∀ x : RootedWord A, (F x).root = x.root ∧
      (F x).tail.length = lam x.tail.length) ∧
    (∀ x : RootedWord A, ∀ i < x.tail.length,
      letterAt (F x).tail (lam i) = letterAt x.tail i) ∧
    ∀ r j : Nat, j < lam r → (∀ i < r, lam i < j) →
      ∃ e : RootedWord A → Letter,
        (∀ x y : RootedWord A, x.tail.length = r → y.tail.length = r →
          (e y).val ≤ (e x).val + wordDelta x.absolute y.absolute) ∧
        (∀ x : RootedWord A, r ≤ x.tail.length →
          letterAt (F x).tail j = e (cut x r))

theorem insertionData_of_isometric {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A)) :
    HasInsertionData F := by
  refine ⟨imageHeight F, imageHeight_mono F,
    fun x => ⟨shape_root F x, (imageHeight_eq F x).symm⟩, ?_, ?_⟩
  · intro x i hi
    have he : imageHeight F i = (F (cut x i)).tail.length := by
      simpa only [cut_length x hi.le] using imageHeight_eq F (cut x i)
    rw [he]
    exact (shape_copied F x hi).2
  · intro r j hj _
    refine ⟨fun x => letterAt (F x).tail j, ?_, ?_⟩
    · intro x y hx hy
      have hX := imageHeight_eq F x
      have hY := imageHeight_eq F y
      rw [hx] at hX
      rw [hy] at hY
      have h := suffix_coord_le_dist hl (F x) (F y) (i := j)
        (by omega) (by omega)
      rw [hF x y (hx.trans hy.symm)] at h
      exact h
    · intro x hx
      have he := imageHeight_eq F (cut x r)
      rw [cut_length x hx] at he
      have hp := (le_iff.mp (F.map_le_of_le (cut_le x r))).2
      exact (letterAt_prefix hp (by omega)).symm

/-- Each copied coordinate is bounded by its source distance; an
inserted coordinate is bounded by the distance between the corresponding
source prefixes. Hence the explicit description implies isometry. -/
theorem isometric_of_insertionData {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : HasInsertionData F) :
    F ∈ isometricMaps (A := A) := by
  classical
  obtain ⟨lam, hmono, hroot, hcopy, hins⟩ := hF
  intro x y hxy
  apply Nat.le_antisymm
  · have hxl := absolute_length hl x
    have hyl := absolute_length hl y
    have hFx := absolute_length hl (F x)
    have hFy := absolute_length hl (F y)
    have hlenx := (hroot x).2
    have hleny := (hroot y).2
    rw [hxy] at hlenx
    change (Finset.range (min (F x).absolute.length (F y).absolute.length)).sup
      (fun i => coord (F y).absolute i - coord (F x).absolute i) ≤
        wordDelta x.absolute y.absolute
    apply Finset.sup_le_iff.mpr
    intro i hi
    have hin := Finset.mem_range.mp hi
    have hix : i < (F x).absolute.length := lt_of_lt_of_le hin (min_le_left _ _)
    have hiy : i < (F y).absolute.length := lt_of_lt_of_le hin (min_le_right _ _)
    by_cases hil : i < l
    · have hd := wordDelta_coordinate (u := x.absolute) (v := y.absolute)
        (i := i) (by omega) (by omega)
      change coord (y.root.val ++ y.tail) i - coord (x.root.val ++ x.tail) i ≤ _ at hd
      rw [coord_append_left _ _ (by rw [hl y.root.val y.root.property]; exact hil),
        coord_append_left _ _ (by rw [hl x.root.val x.root.property]; exact hil)] at hd
      change coord ((F y).root.val ++ (F y).tail) i -
        coord ((F x).root.val ++ (F x).tail) i ≤ _
      rw [coord_append_left _ _ (by rw [hl (F y).root.val (F y).root.property]; exact hil),
        coord_append_left _ _ (by rw [hl (F x).root.val (F x).root.property]; exact hil),
        (hroot x).1, (hroot y).1]
      exact hd
    · let j := i-l
      have hj : j < lam y.tail.length := by dsimp [j]; omega
      have hex : ∃ r : Nat, j ≤ lam r := ⟨y.tail.length, hj.le⟩
      let r := Nat.find hex
      have hr : j ≤ lam r := Nat.find_spec hex
      have hrle : r ≤ y.tail.length := Nat.find_min' hex hj.le
      have hprior : ∀ k < r, lam k < j := by
        intro k hk
        exact Nat.lt_of_not_ge (Nat.find_min hex hk)
      have hbound : coord (F y).tail j - coord (F x).tail j ≤
          wordDelta x.absolute y.absolute := by
        rcases hr.eq_or_lt with he | hlt
        · have hry : r < y.tail.length := by
            by_contra! h
            have eq : r = y.tail.length := by omega
            rw [eq] at he
            omega
          have hrx : r < x.tail.length := by omega
          have hxcopy := congrArg Fin.val (hcopy x r hrx)
          have hycopy := congrArg Fin.val (hcopy y r hry)
          change coord (F x).tail (lam r) = coord x.tail r at hxcopy
          change coord (F y).tail (lam r) = coord y.tail r at hycopy
          rw [he, hxcopy, hycopy]
          have hd := suffix_coord_le_dist hl x y hrx hry
          change coord y.tail r ≤ coord x.tail r + wordDelta x.absolute y.absolute at hd
          omega
        · obtain ⟨e, he, hagree⟩ := hins r j hlt hprior
          have hxr : r ≤ x.tail.length := by omega
          have h := he (cut x r) (cut y r) (cut_length x hxr) (cut_length y hrle)
          have hxagree := congrArg Fin.val (hagree x hxr)
          have hyagree := congrArg Fin.val (hagree y hrle)
          change coord (F x).tail j = (e (cut x r)).val at hxagree
          change coord (F y).tail j = (e (cut y r)).val at hyagree
          rw [hxagree, hyagree]
          rw [cut_absolute hl, cut_absolute hl] at h
          have hd := wordDelta_take_le x.absolute y.absolute (l+r)
          omega
      change coord ((F y).root.val ++ (F y).tail) i -
        coord ((F x).root.val ++ (F x).tail) i ≤ _
      rw [coord_append_right _ _ (by rw [hl (F y).root.val (F y).root.property]; omega),
        coord_append_right _ _ (by rw [hl (F x).root.val (F x).root.property]; omega),
        hl (F y).root.val (F y).root.property, hl (F x).root.val (F x).root.property]
      exact hbound
  · exact shape_distance_ge hl F x y hxy

theorem isometric_iff_insertionData {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) :
    F ∈ isometricMaps (A := A) ↔ HasInsertionData F :=
  ⟨insertionData_of_isometric hl F, isometric_of_insertionData hl F⟩

/-- The useful prefix form of the isometry: at a cut after all the copied
coordinates of a source level, but before or at its image level,
the directed distances are unchanged. -/
theorem image_cut_isometric {l r j : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (x y : RootedWord A) (hx : x.tail.length = r) (hy : y.tail.length = r)
    (hj : j ≤ imageHeight F r) (hprior : ∀ i < r, imageHeight F i < j) :
    wordDelta (cut (F x) j).absolute (cut (F y) j).absolute =
      wordDelta x.absolute y.absolute := by
  apply Nat.le_antisymm
  · rw [cut_absolute hl, cut_absolute hl, ← hF x y (hx.trans hy.symm)]
    exact wordDelta_take_le _ _ _
  · have hxl := absolute_length hl x
    have hyl := absolute_length hl y
    have hFx := absolute_length hl (F x)
    have hFy := absolute_length hl (F y)
    have hix := imageHeight_eq F x
    have hiy := imageHeight_eq F y
    rw [hx] at hix
    rw [hy] at hiy
    have hcx := absolute_length hl (cut (F x) j)
    have hcy := absolute_length hl (cut (F y) j)
    rw [cut_length (F x) (by omega)] at hcx
    rw [cut_length (F y) (by omega)] at hcy
    change (Finset.range (min x.absolute.length y.absolute.length)).sup
      (fun i => coord y.absolute i - coord x.absolute i) ≤ _
    apply Finset.sup_le_iff.mpr
    intro i hi
    have hin := Finset.mem_range.mp hi
    have hiu : i < x.absolute.length := lt_of_lt_of_le hin (min_le_left _ _)
    have hiv : i < y.absolute.length := lt_of_lt_of_le hin (min_le_right _ _)
    by_cases hil : i < l
    · have hd := wordDelta_coordinate (u := (cut (F x) j).absolute)
        (v := (cut (F y) j).absolute) (i := i) (by omega) (by omega)
      rw [cut_absolute hl, cut_absolute hl, coord_take _ (by omega),
        coord_take _ (by omega)] at hd
      change coord ((F y).root.val ++ (F y).tail) i -
        coord ((F x).root.val ++ (F x).tail) i ≤ _ at hd
      rw [coord_append_left _ _ (by rw [hl (F y).root.val (F y).root.property]; exact hil),
        coord_append_left _ _ (by rw [hl (F x).root.val (F x).root.property]; exact hil),
        shape_root F y, shape_root F x] at hd
      change coord (y.root.val ++ y.tail) i - coord (x.root.val ++ x.tail) i ≤ _
      rw [coord_append_left _ _ (by rw [hl y.root.val y.root.property]; exact hil),
        coord_append_left _ _ (by rw [hl x.root.val x.root.property]; exact hil)]
      -- Re-express the bound after the previous rewriting of the cuts.
      simpa only [cut_absolute hl] using hd
    · let k := i-l
      have hk : k < r := by dsimp [k]; omega
      have hkx : k < x.tail.length := by omega
      have hky : k < y.tail.length := by omega
      have hkp := hprior k hk
      let q := l + imageHeight F k
      have hq : q < l+j := by dsimp [q]; omega
      have hd := wordDelta_coordinate (u := (cut (F x) j).absolute)
        (v := (cut (F y) j).absolute) (i := q) (by omega) (by omega)
      rw [cut_absolute hl, cut_absolute hl, coord_take _ hq, coord_take _ hq] at hd
      change coord ((F y).root.val ++ (F y).tail) q -
        coord ((F x).root.val ++ (F x).tail) q ≤ _ at hd
      rw [coord_append_right _ _ (by rw [hl (F y).root.val (F y).root.property]; dsimp [q]; omega),
        coord_append_right _ _ (by rw [hl (F x).root.val (F x).root.property]; dsimp [q]; omega),
        hl (F y).root.val (F y).root.property, hl (F x).root.val (F x).root.property] at hd
      have hq' : q-l = imageHeight F k := by dsimp [q]; omega
      rw [hq'] at hd
      have hpx := imageHeight_eq F (cut x k)
      have hpy := imageHeight_eq F (cut y k)
      rw [cut_length x hkx.le] at hpx
      rw [cut_length y hky.le] at hpy
      have hcoX := shape_copy_coord F x hkx
      have hcoY := shape_copy_coord F y hky
      rw [← hpx] at hcoX
      rw [← hpy] at hcoY
      rw [hcoX, hcoY] at hd
      change coord (y.root.val ++ y.tail) i - coord (x.root.val ++ x.tail) i ≤ _
      rw [coord_append_right _ _ (by rw [hl y.root.val y.root.property]; omega),
        coord_append_right _ _ (by rw [hl x.root.val x.root.property]; omega),
        hl y.root.val y.root.property, hl x.root.val x.root.property]
      simpa only [cut_absolute hl] using hd

end PosetDiariesFatTrees.RootedWord
