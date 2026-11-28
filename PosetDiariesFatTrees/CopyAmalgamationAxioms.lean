import PosetDiariesFatTrees.CopySplicing

/-! The two concrete amalgamation axioms. The published literal
subdiary result is an explicit premise, not an axiom declaration.
The proof of A.3(2) treats arbitrary X <= Y with [a,X] nonempty. -/
namespace PosetDiariesFatTrees.CopySpace

open RamseySpace CodedPoset RootedWord
open scoped PosetDiariesFatTrees.CodedOrder

structure DiaryBase (s : Nat → Word) : Prop where
  strictLength : StrictMono (fun i => (s i).length)
  compatible : PairwiseCompatible (Set.range s)
  diary : IsDiary (Set.range s)
  extension : OneType.OnePointExtensionProperty (Set.range s)
  cuts : ∀ n, TypeComplete (Set.range s) (leafCut s n)

def LiteralSubdiary : Prop :=
  ∀ D : Set Word, PairwiseCompatible D → IsDiary D → ∀ E : Set Word, E ⊆ D → IsDiary (shapeType E)

variable {s : Nat → Word}

theorem copy_cut (P : DiaryBase s) (X : Copy s) (n : Nat) :
    TypeComplete (Set.range X.val) (leafCut X.val n) :=
  copy_typeComplete P.strictLength P.compatible P.extension P.cuts X n

/-- Obtain one synchronised replacement with arbitrary protection
of the smaller copy's root cones. The two copies need only share
a type-complete cut; they need not have the same number of leaves
below it. -/
theorem replacement_between (P : DiaryBase s) (hsub : LiteralSubdiary)
    (X Y : Copy s) (hXY : reduction X Y) (l : Nat)
    (hX : TypeComplete (Set.range X.val) l)
    (hY : TypeComplete (Set.range Y.val) l) :
    ∃ R : RootedReplacement (level (Set.range Y.val) l) l (Set.range Y.val),
      ∀ w ∈ coneWords (level (Set.range X.val) l),
        w ∈ coneWords (level (Set.range Y.val) l) → R.map w ∈ Set.range X.val := by
  let A := level (Set.range Y.val) l
  let B := level (Set.range X.val) l
  let D := shortLeaves (Set.range Y.val) l ∪ coneWords A
  have hPX := copy_extensionProperty P.strictLength P.compatible P.extension X
  have hPY := copy_extensionProperty P.strictLength P.compatible P.extension Y
  have huniqX := (uniqueRootTypes_iff_card _ _ hPX).mpr hX.2
  have huniqY := (uniqueRootTypes_iff_card _ _ hPY).mpr hY.2
  obtain ⟨F,hfix,hroot,hprotect⟩ := rooted_amalgamation hXY hPY hPX
    huniqY huniqX hY.1 hX.1
  letI : Finite A := finiteWordLevel (Set.range Y.val) l
  letI : Nonempty A := by
    obtain ⟨a,ha⟩ := level_nonempty_of_extension (Set.range Y.val) l hPY
    exact ⟨⟨a,ha⟩⟩
  have hl : ∀ a ∈ A, a.length = l := fun _ h => h.2
  have hBA : B ⊆ A := level_subset_of_subset hXY l
  let j (x : RootedWord A) : D := ⟨x.absolute,Or.inr x.absolute_mem⟩
  let f (x : RootedWord A) : Word := (F (j x)).val
  have hf : Function.Injective f := by
    intro x y he
    apply absolute_injective hl
    exact congrArg (fun w : D => w.val) (F.injective (Subtype.ext he))
  have hprec (x y : RootedWord A) :
      wordPrec (f x) (f y) ↔ wordPrec x.absolute y.absolute := by
    have h := F.lt_iff_lt (a := j x) (b := j y)
    change (f x < f y ↔ x.absolute < y.absolute) at h
    simpa only [lt_iff_prec] using h
  have hR (x : RootedWord A) : x.root.val <+: f x ∧ l < (f x).length :=
    hroot x.root.val x.root.property x.absolute (List.prefix_append _ _)
  have hprot (x : RootedWord A) (hx : x.root.val ∈ B) : f x ∈ Set.range X.val :=
    hprotect x.root.val hx x.absolute (List.prefix_append _ _)
  have hcY := copy_compatible P.compatible Y
  have haY : PrefixAntichain (Set.range Y.val) := fun u hu v hv h =>
    P.diary.1 u (Y.property.2.1 hu) v (Y.property.2.1 hv) h
  have hDY : IsDiary (shapeType (Set.range Y.val)) := by
    rw [copy_shapeType Y]
    exact P.diary
  exact exists_replacement hl hBA hcY haY hDY hsub f hf
    (fun x => (F (j x)).property) hprec (fun x => (hR x).1)
    (fun x => (hR x).2) hprot

/-- Same-target replacement uses only rooted universality.
This is the input for A.3(1) and the independent Ramsey theorem. -/
theorem replacement_self (P : DiaryBase s) (hsub : LiteralSubdiary)
    (Y : Copy s) (l : Nat) (hY : TypeComplete (Set.range Y.val) l) :
    Nonempty (RootedReplacement (level (Set.range Y.val) l) l (Set.range Y.val)) := by
  let A := level (Set.range Y.val) l
  have hPY := copy_extensionProperty P.strictLength P.compatible P.extension Y
  have huniq := (uniqueRootTypes_iff_card _ _ hPY).mpr hY.2
  obtain ⟨F,_,hroot⟩ := rooted_universality (Set.range Y.val) l hPY huniq hY.1
  letI : Finite A := finiteWordLevel (Set.range Y.val) l
  letI : Nonempty A := by
    obtain ⟨w,hw⟩ := level_nonempty_of_extension (Set.range Y.val) l hPY
    exact ⟨⟨w,hw⟩⟩
  have hl : ∀ a ∈ A, a.length = l := fun _ h => h.2
  let f (x : RootedWord A) := (F x.absolute).val
  have hf : Function.Injective f := fun _ _ he =>
    absolute_injective hl (F.injective (Subtype.ext he))
  have hR (x : RootedWord A) : x.root.val <+: f x ∧ l < (f x).length :=
    hroot x.root.val x.root.property x.absolute (List.prefix_append _ _)
  have hcY := copy_compatible P.compatible Y
  have haY : PrefixAntichain (Set.range Y.val) := fun u hu v hv h =>
    P.diary.1 u (Y.property.2.1 hu) v (Y.property.2.1 hv) h
  have hDY : IsDiary (shapeType (Set.range Y.val)) := by
    rw [copy_shapeType Y]
    exact P.diary
  obtain ⟨R,_⟩ := exists_replacement (B := A) (X := Set.range Y.val)
    hl (fun _ h => h) hcY haY hDY hsub f hf (fun x => (F x.absolute).property)
    (fun x y => embed_prec_iff F x.absolute y.absolute)
    (fun x => (hR x).1) (fun x => (hR x).2) (fun x _ => (F x.absolute).property)
  exact ⟨R⟩

variable (X₀ : Copy s)

theorem depth_cut_eq (X Y : Copy s) {n d : Nat}
    (hd : (finitization X₀).HasDepth (approx n X) Y d) :
    leafCut X.val n = leafCut Y.val d := by
  cases n with
  | zero =>
    have he : approx 0 X = (Sys X₀).empty := (Sys X₀).approx_zero X
    rw [he] at hd
    have hd' := (finitization X₀).hasDepth_unique hd (depth_zero X₀ Y)
    subst d
    simp [leafCut]
  | succ n => exact (depth_terminal X₀ X Y hd).2.2

theorem cut_eq_of_approx_eq (X Y : Copy s) {n : Nat}
    (h : approx n X = approx n Y) : leafCut X.val n = leafCut Y.val n := by
  cases n with
  | zero => simp [leafCut]
  | succ n =>
    have he : leafApprox X.val (n+1) = leafApprox Y.val (n+1) :=
      congrArg (fun a : Approx s (n+1) => a.val) h
    rw [leafCut_succ,leafCut_succ,
      leafApprox_eq_values X.property.1 Y.property.1 he n (Nat.lt_succ_self _)]

/-- Nonempty neighborhood from finite depth alone. This argument
does not assume A.3(2) or A.4. -/
theorem exists_in_neighborhood_at_depth (P : DiaryBase s) (hsub : LiteralSubdiary)
    {n d : Nat} (a : (Sys X₀).Approx n) (Y : Copy s)
    (hd : (finitization X₀).HasDepth a Y d) :
    ((Sys X₀).neighborhood a Y).Nonempty := by
  obtain ⟨X,hX⟩ := a.property
  have hXa : approx n X = a := Subtype.ext hX
  have hd' : (finitization X₀).HasDepth (approx n X) Y d := by rwa [hXa]
  let l := leafCut Y.val d
  have hcut : leafCut X.val n = l := depth_cut_eq X₀ X Y hd'
  have ⟨hstem,hcones⟩ := stem_cones_of_leFin X₀ X Y hd'.1 hcut
  have hY := copy_cut P Y d
  obtain ⟨R⟩ := replacement_self P hsub Y l hY
  obtain ⟨Z,hZY,hvals,hlevels⟩ := splice_copy P.strictLength P.compatible
    P.diary.1 P.diary hsub X Y R hstem hcones
  have he : leafApprox Z.val n = leafApprox X.val n := by
    apply splice_approx_eq X Z hcut _ hlevels
    intro i hi
    rw [hvals i,spliceMap,if_pos (show (X.val i).length < l by
      rw [← hcut]; exact leaf_before_cut X hi)]
  refine ⟨Z,hZY,?_⟩
  exact (Subtype.ext he : approx n Z = approx n X).trans hXa

theorem amalgamation_nonempty (P : DiaryBase s) (hsub : LiteralSubdiary)
    {n d : Nat} (a : (Sys X₀).Approx n) (B : Copy s)
    (hd : (finitization X₀).HasDepth a B d)
    ⦃A : Copy s⦄ (hA : A ∈ (Sys X₀).levelNeighborhood d B) :
    ((Sys X₀).neighborhood a A).Nonempty :=
  exists_in_neighborhood_at_depth X₀ P hsub a A
    (((finitization X₀).hasDepth_iff_of_mem_levelNeighborhood hA).mpr hd)

/-- Every member of [a,Z] uses only the protected roots above the
cut and the recorded small stem below it. -/
theorem protected_neighborhood_subset {X Y Z : Copy s} {n l : Nat}
    (R : RootedReplacement (level (Set.range Y.val) l) l (Set.range Y.val))
    (hcut : leafCut X.val n = l)
    (hZ : Set.range Z.val = belowCut (Set.range Y.val) l ∪
      R.map '' aboveCut (Set.range Y.val) l)
    (hprotect : ∀ w ∈ coneWords (level (Set.range X.val) l),
      w ∈ coneWords (level (Set.range Y.val) l) → R.map w ∈ Set.range X.val) :
    (Sys X₀).neighborhood (approx n X) Z ⊆
      (Sys X₀).neighborhood (approx n X) X := by
  intro Q hQ
  refine ⟨?_,hQ.2⟩
  have hQcut : leafCut Q.val n = l :=
    (cut_eq_of_approx_eq Q X hQ.2).trans hcut
  have hfin : leFin X₀ ((Sys X₀).finiteApprox n Q) ((Sys X₀).finiteApprox n X) := by
    have he : (Sys X₀).finiteApprox n Q = (Sys X₀).finiteApprox n X :=
      Sigma.ext rfl (heq_of_eq hQ.2)
    rw [he]
    exact (finitization X₀).leFin_refl _
  have ⟨hstem,hcones⟩ := stem_cones_of_leFin X₀ Q X hfin
    (hQcut.trans hcut.symm)
  intro w hw
  by_cases hshort : w.length < l
  · apply hstem
    exact ⟨hw,hcut.symm ▸ hshort⟩
  · have hlong : l ≤ w.length := by omega
    have hcone : w ∈ coneWords (level (Set.range X.val) l) := by
      rw [← hcut]
      exact hcones ⟨hw,hcut.symm ▸ hlong⟩
    have hmem : w ∈ Set.range Z.val := hQ.1 hw
    rw [hZ] at hmem
    rcases hmem with h | ⟨u,hu,he⟩
    · exact False.elim (hshort h.2)
    · have huA := aboveCut_cones (Set.range Y.val) l hu
      have hroot := R.root u huA
      obtain ⟨b,hb,hp⟩ := hcone
      have htake : w.take l = b := cone_take (fun _ h => h.2) hb hp
      rw [← he,hroot] at htake
      have huB : u ∈ coneWords (level (Set.range X.val) l) :=
        ⟨b,hb,by rw [← htake]; exact List.take_prefix l u⟩
      rw [← he]
      exact hprotect u huB huA

/-- Full published A.3(2), including nonemptiness of the new
neighborhood. The intermediate reduction need not belong to [a,B]. -/
theorem amalgamation_refine (P : DiaryBase s) (hsub : LiteralSubdiary)
    {n d : Nat} (a : (Sys X₀).Approx n) (B : Copy s)
    (hd : (finitization X₀).HasDepth a B d)
    {A : Copy s} (hAB : reduction A B)
    (hne : ((Sys X₀).neighborhood a A).Nonempty) :
    ∃ Z, Z ∈ (Sys X₀).levelNeighborhood d B ∧
      ((Sys X₀).neighborhood a Z).Nonempty ∧
      (Sys X₀).neighborhood a Z ⊆ (Sys X₀).neighborhood a A := by
  obtain ⟨X,hX⟩ := hne
  have hXB : reduction X B := hX.1.trans hAB
  have hd' : (finitization X₀).HasDepth (approx n X) B d := by
    rw [show approx n X = a from hX.2]
    exact hd
  let l := leafCut B.val d
  have hcut : leafCut X.val n = l := depth_cut_eq X₀ X B hd'
  have hXBcut := copy_cut P X n
  rw [hcut] at hXBcut
  obtain ⟨R,hprotect⟩ := replacement_between P hsub X B hXB l hXBcut (copy_cut P B d)
  obtain ⟨Z,hZB,hvals,hlevels⟩ := splice_copy P.strictLength P.compatible P.diary.1
    P.diary hsub B B R (fun _ hw => hw.1) (aboveCut_cones _ _)
  have he : leafApprox Z.val d = leafApprox B.val d := splice_approx B Z hvals hlevels
  have hZ : Z ∈ (Sys X₀).levelNeighborhood d B := ⟨hZB,Subtype.ext he⟩
  have hZrange : Set.range Z.val = belowCut (Set.range B.val) l ∪
      R.map '' aboveCut (Set.range B.val) l := by
    have hfun : Z.val = fun i => spliceMap l R.map (B.val i) := funext hvals
    rw [hfun,range_splice]
  refine ⟨Z,hZ,amalgamation_nonempty X₀ P hsub a B hd hZ,?_⟩
  have hsub' := protected_neighborhood_subset X₀ R hcut hZrange hprotect
  rw [show approx n X = a from hX.2] at hsub'
  intro Q hQ
  have hQ' := hsub' hQ
  exact ⟨hQ'.1.trans hX.1,hQ'.2⟩

end PosetDiariesFatTrees.CopySpace
