import PosetDiariesFatTrees.TransferCopies
import PosetDiariesFatTrees.CopyPigeonhole

/-! Construct the actual cone factorization. Normalize the tail of
one representative of the smaller stem. For any reduction in the
large image cone, pull it back to the original copy and lift its
identical normalized tail by a single rooted monoid map. -/
namespace PosetDiariesFatTrees.CopySpace

open CodedPoset RootedWord RamseySpace SuccessorTree SuccessorTree.SMTree
open scoped PosetDiariesFatTrees.CodedOrder

variable {A : Set Word} {l : Nat} [Finite A] [Nonempty A]

noncomputable def ambientActionWord (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (w : Word) : Word :=
  onCones hl (fun x => (F x).absolute) w

theorem ambientActionWord_absolute (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (x : RootedWord A) :
    ambientActionWord hl F x.absolute = (F x).absolute :=
  onCones_absolute hl _ x

theorem ambientActionWord_cone (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) {w : Word} (hw : w ∈ coneWords A) :
    ambientActionWord hl F w ∈ coneWords A ∧
      (ambientActionWord hl F w).take l = w.take l := by
  obtain ⟨x,hx⟩ := absolute_surjective (⟨w,hw⟩ : RootCone A)
  rw [← hx,ambientActionWord_absolute]
  refine ⟨(F x).absolute_mem,?_⟩
  rw [cone_take hl (F x).root.property
      (show (F x).root.val <+: (F x).absolute from List.prefix_append _ _),
    cone_take hl x.root.property (show x.root.val <+: x.absolute from List.prefix_append _ _),
    shape_root F]

theorem normalizedAction_comp_of_lift (hl : ∀ a ∈ A, a.length = l)
    (T : Set Word) (F G : AmbientShape (A := A))
    {u v : Word} (hv : v ∈ coneWords A)
    (h : (G (normNode hl T u)).absolute = v) :
    normalizedAction hl T (F.comp G) u = ambientActionWord hl F v := by
  rw [← h,ambientActionWord_absolute]
  rfl

theorem transferCopy_approx {s : Nat → Word} (P : DiaryBase s)
    (hsub : LiteralSubdiary) (hl : ∀ a ∈ A, a.length = l)
    (X Y : Copy s) (R : RootedReplacement A l (Set.range Y.val))
    (hstem : belowCut (Set.range X.val) l ⊆ Set.range Y.val)
    (hcones : aboveCut (Set.range X.val) l ⊆ coneWords A)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (n : Nat) (hcut : leafCut X.val n = l) :
    leafApprox (transferCopy P hsub hl X Y R hstem hcones F hF).val n =
      leafApprox X.val n := by
  have h := transferCopy_spec P hsub hl X Y R hstem hcones F hF
  apply splice_approx_eq X _ hcut _ h.2.2
  intro i hi
  rw [h.2.1 i,transferWord,spliceMap,if_pos (show (X.val i).length < l by
    rw [← hcut]; exact leaf_before_cut X hi)]

/-- A common normalized tail follows from the actual approximation,
not from a separately chosen isomorphism of root levels. -/
theorem normNode_eq_of_approx {s : Nat → Word}
    (hl : ∀ a ∈ A, a.length = l) (X Q : Copy s) (n i : Nat)
    (hi : n ≤ i) (hXcut : leafCut X.val n = l)
    (hQcut : leafCut Q.val n = l)
    (hXcone : aboveCut (Set.range X.val) l ⊆ coneWords A)
    (hQcone : aboveCut (Set.range Q.val) l ⊆ coneWords A)
    (h : leafApprox X.val n = leafApprox Q.val n) :
    normNode hl (aboveCut (Set.range X.val) l) (X.val i) =
      normNode hl (aboveCut (Set.range Q.val) l) (Q.val i) := by
  have hXi : X.val i ∈ aboveCut (Set.range X.val) l :=
    ⟨⟨i,rfl⟩,hXcut ▸ leaf_after_cut X hi⟩
  have hQi : Q.val i ∈ aboveCut (Set.range Q.val) l :=
    ⟨⟨i,rfl⟩,hQcut ▸ leaf_after_cut Q hi⟩
  apply absolute_injective hl
  rw [normNode_absolute hl _ hXcone hXi,normNode_absolute hl _ hQcone hQi]
  have he := normalized_tail_eq_of_approx X Q n i hi h
  rwa [hXcut,hQcut] at he

/-- Literal cone containment for the finite and infinite rooted
coloring transfers. The reference copy X belongs to the original
small neighborhood. -/
theorem concreteTransfer_of_replacement {s : Nat → Word}
    (X₀ : Copy s) (P : DiaryBase s) (hsub : LiteralSubdiary)
    (hl : ∀ a ∈ A, a.length = l) (X Y : Copy s) (n d : Nat)
    (hXcut : leafCut X.val n = l) (hYcut : leafCut Y.val d = l)
    (hXY : reduction X Y)
    (hYcone : aboveCut (Set.range Y.val) l ⊆ coneWords A)
    (R : RootedReplacement A l (Set.range Y.val))
    (hd : (finitization X₀).HasDepth (approx n X) Y d) :
    Nonempty (ConcreteTransfer X₀ (isometricSMTree hl) (d := d) (approx n X) Y) := by
  classical
  let H := isometricSMTree hl
  let T := aboveCut (Set.range X.val) l
  let U := aboveCut (Set.range Y.val) l
  have hXcone : T ⊆ coneWords A := fun w hw =>
    hYcone ⟨hXY hw.1,hw.2⟩
  have hXstem : belowCut (Set.range X.val) l ⊆ Set.range Y.val :=
    fun w hw => hXY hw.1
  have hYstem : belowCut (Set.range Y.val) l ⊆ Set.range Y.val :=
    fun _ hw => hw.1
  let π (F : MMap H) : Copy s :=
    transferCopy P hsub hl X Y R hXstem hXcone F.val F.property
  have hπ (F : MMap H) :
      reduction (π F) Y ∧
      (∀ i, (π F).val i = transferWord hl R T F.val (X.val i)) ∧
      ∀ k ≤ l, level (Set.range (π F).val) k = level (Set.range X.val) k :=
    transferCopy_spec P hsub hl X Y R hXstem hXcone F.val F.property
  have hmaps (F : MMap H) :
      π F ∈ (Sys X₀).neighborhood (approx n X) Y := by
    refine ⟨(hπ F).1,Subtype.ext ?_⟩
    exact transferCopy_approx P hsub hl X Y R hXstem hXcone F.val F.property n hXcut
  have hfinite : LeafFinitary H π := by
    intro i
    let x := normNode hl T (X.val i)
    refine ⟨LevelTree.lev x+1,?_⟩
    intro F G hagree
    rw [(hπ F).2.1 i,(hπ G).2.1 i]
    by_cases hi : (X.val i).length < l
    · simp [transferWord,spliceMap,hi]
    · have he := hagree x (Nat.lt_succ_self _)
      change F.val x = G.val x at he
      simp only [transferWord,spliceMap,if_neg hi,normalizedAction]
      change R.map (F.val x).absolute = R.map (G.val x).absolute
      rw [he]
  have hcU : PairwiseCompatible U :=
    fun u hu v hv h => copy_compatible P.compatible Y u hu.1 v hv.1 h
  obtain ⟨K,hK,hKagree⟩ := normNode_lift hl U hYcone hcU
  let K' : MMap H := ⟨K,hK⟩
  have hcover (F : MMap H) : ∃ Z ∈ (Sys X₀).levelNeighborhood d Y,
      ((Sys X₀).neighborhood (approx n X) Z).Nonempty ∧
        (Sys X₀).neighborhood (approx n X) Z ⊆
          Set.range (fun G : MMap H => π (MMap.comp H F G)) := by
    let FK := MMap.comp H F K'
    let Z := transferCopy P hsub hl Y Y R hYstem hYcone FK.val FK.property
    have hZspec := transferCopy_spec P hsub hl Y Y R hYstem hYcone FK.val FK.property
    have hZY : reduction Z Y := hZspec.1
    have hZapprox : approx d Z = approx d Y :=
      Subtype.ext (transferCopy_approx P hsub hl Y Y R hYstem hYcone FK.val FK.property d hYcut)
    have hZ : Z ∈ (Sys X₀).levelNeighborhood d Y := ⟨hZY,hZapprox⟩
    have hZv (i : Nat) :
        Z.val i = spliceMap l (fun w => R.map (ambientActionWord hl F.val w)) (Y.val i) := by
      rw [hZspec.2.1 i]
      by_cases hi : (Y.val i).length < l
      · simp [transferWord,spliceMap,hi]
      · have hu : Y.val i ∈ U := ⟨⟨i,rfl⟩,by omega⟩
        simp only [transferWord,spliceMap,if_neg hi]
        apply congrArg R.map
        exact normalizedAction_comp_of_lift hl U F.val K
          (hYcone hu) (hKagree _ hu)
    refine ⟨Z,hZ,amalgamation_nonempty X₀ P hsub _ Y hd hZ,?_⟩
    intro Q hQ
    obtain ⟨Q',hQ'Y,e,he,hQ'v,hQv⟩ :=
      pullback_copy P.compatible Y Z Q hQ.1
    have hQcut : leafCut Q.val n = l :=
      (cut_eq_of_approx_eq Q X hQ.2).trans hXcut
    have hshort (i : Nat) (hi : (Y.val i).length < l) : Z.val i = Y.val i := by
      rw [hZv i,spliceMap,if_pos hi]
    have habove (i : Nat) (hi : l ≤ (Y.val i).length) :
        l ≤ (Z.val i).length ∧ (Y.val i).take l = (Z.val i).take l := by
      have hm : Y.val i ∈ U := ⟨⟨i,rfl⟩,hi⟩
      have hF := ambientActionWord_cone hl F.val (hYcone hm)
      rw [hZv i,spliceMap,if_neg (not_lt_of_ge hi)]
      exact ⟨(R.long _ hF.1).le,((R.root _ hF.1).trans hF.2).symm⟩
    have hQa := pullback_approx Y Z Q Q' e hQ'v hQv hQcut hshort
      (fun i hi => (habove i hi).1) (fun i hi => (habove i hi).2)
    have hQ'a : approx n Q' = approx n X :=
      (Subtype.ext hQa : approx n Q' = approx n Q).trans hQ.2
    have hQ'cut : leafCut Q'.val n = l :=
      (cut_eq_of_approx_eq Q' X hQ'a).trans hXcut
    have hQ'cone : aboveCut (Set.range Q'.val) l ⊆ coneWords A :=
      fun w hw => hYcone ⟨hQ'Y hw.1,hw.2⟩
    let V := aboveCut (Set.range Q'.val) l
    have hcV : PairwiseCompatible V :=
      fun u hu v hv h => copy_compatible P.compatible Q' u hu.1 v hv.1 h
    obtain ⟨G,hG,hGagree⟩ := normNode_lift hl V hQ'cone hcV
    let G' : MMap H := ⟨G,hG⟩
    refine ⟨G',?_⟩
    apply Subtype.ext
    funext i
    rw [(hπ (MMap.comp H F G')).2.1 i,hQv i,hZv (e i),← hQ'v i]
    by_cases hi : i < n
    · have hx : (X.val i).length < l := hXcut ▸ leaf_before_cut X hi
      have hq : (Q'.val i).length < l := hQ'cut ▸ leaf_before_cut Q' hi
      rw [transferWord,spliceMap,if_pos hx,spliceMap,if_pos hq]
      exact (leafApprox_eq_values Q'.property.1 X.property.1
        (congrArg (fun a : Approx s n => a.val) hQ'a) i hi).symm
    · have hx : l ≤ (X.val i).length := hXcut ▸ leaf_after_cut X (by omega)
      have hq : l ≤ (Q'.val i).length := hQ'cut ▸ leaf_after_cut Q' (by omega)
      rw [transferWord,spliceMap,if_neg (not_lt_of_ge hx),
        spliceMap,if_neg (not_lt_of_ge hq)]
      apply congrArg R.map
      have hnorm := normNode_eq_of_approx hl X Q' n i (by omega)
        hXcut hQ'cut hXcone hQ'cone
        (congrArg (fun a : Approx s n => a.val) hQ'a.symm)
      have hm : Q'.val i ∈ V := ⟨⟨i,rfl⟩,hq⟩
      have hlift : (G (normNode hl T (X.val i))).absolute = Q'.val i := by
        rw [hnorm]
        exact hGagree _ hm
      exact normalizedAction_comp_of_lift hl T F.val G
        (hQ'cone hm) hlift
  exact ⟨⟨π,hmaps,hfinite,hcover⟩⟩

/-- A.4 with no cone-containment or finite-dependence premise. The
only remaining structural input is the literal subdiary result. -/
theorem concrete_pigeonhole {s : Nat → Word} (X₀ : Copy s)
    (P : DiaryBase s) (hsub : LiteralSubdiary)
    {n d : Nat} (a : (Sys X₀).Approx n) (Y : Copy s)
    (hd : (finitization X₀).HasDepth a Y d)
    (O : Set ((Sys X₀).Approx (n+1))) :
    ∃ Z, Z ∈ (Sys X₀).levelNeighborhood d Y ∧
      ((Sys X₀).oneStepApproximations a Z ⊆ O ∨
        Disjoint ((Sys X₀).oneStepApproximations a Z) O) := by
  obtain ⟨X,hX⟩ := exists_in_neighborhood_at_depth X₀ P hsub a Y hd
  have hd' : (finitization X₀).HasDepth (approx n X) Y d := by rwa [hX.2]
  let l := leafCut Y.val d
  let A := level (Set.range Y.val) l
  have hl : ∀ a ∈ A, a.length = l := fun _ ha => ha.2
  letI : Finite A := finiteWordLevel (Set.range Y.val) l
  letI : Nonempty A := by
    obtain ⟨w,hw⟩ := level_nonempty_of_extension (Set.range Y.val) l
      (copy_extensionProperty P.strictLength P.compatible P.extension Y)
    exact ⟨⟨w,hw⟩⟩
  have hcut := copy_cut P Y d
  obtain ⟨R,_⟩ := replacement_between P hsub Y Y (fun _ h => h) l hcut hcut
  obtain ⟨tr⟩ := concreteTransfer_of_replacement X₀ P hsub hl X Y n d
    (depth_cut_eq X₀ X Y hd') rfl hX.1 (aboveCut_cones _ _) R hd'
  have he := pigeonhole_of_transfer X₀ (isometricSMTree hl) P tr O
  rwa [hX.2] at he

end PosetDiariesFatTrees.CopySpace
