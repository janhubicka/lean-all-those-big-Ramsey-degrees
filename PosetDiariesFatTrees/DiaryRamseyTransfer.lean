import PosetDiariesFatTrees.CompressionReflection
import PosetDiariesFatTrees.UnrootedRamsey
import PosetDiariesFatTrees.TransferConstruction

/-! The topology used for each colour domain is the indicated product
topology, not the finer Ellentuck topology of the diary space.
Only the fat-tree Ellentuck theorem is used here. -/
namespace PosetDiariesFatTrees

open SuccessorTree SuccessorTree.SMTree RamseySpace RootedWord

namespace RootedWord

theorem souslinMonoidColouring {A : Set Word} [Finite A] [Nonempty A]
    {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    {κ : Type*} [Fintype κ]
    (colour : MMap (isometricSMTree hl) → κ)
    (h : ∀ c, SouslinMeasurable (FatTransfer.pointwiseTopology (isometricSMTree hl))
      {F | colour F = c}) :
    ∃ F : MMap (isometricSMTree hl), ∀ G G' : MMap (isometricSMTree hl),
      colour (MMap.comp (isometricSMTree hl) F G) =
      colour (MMap.comp (isometricSMTree hl) F G') := by
  let H := isometricSMTree hl
  obtain ⟨U,hU⟩ := FatTransfer.fatSouslinHomogeneous H colour h
  refine ⟨FatTree.associatedMap H U,?_⟩
  intro G G'
  obtain ⟨V,hV,he⟩ := fat_cone_cover hl U G
  obtain ⟨W,hW,he'⟩ := fat_cone_cover hl U G'
  rw [← he,← he']
  exact (hU V hV).trans (hU W hW).symm

end RootedWord

namespace UnrootedRamsey

open CodedPoset
open scoped PosetDiariesFatTrees.CodedOrder
local notation "M" => isometricSMTree emptyRoots_length

theorem parameter_continuous {E Y : Set Word}
    (hc : PairwiseCompatible E) (ha : PrefixAntichain E) (hd : IsDiary (shapeType E))
    (R : RootedReplacement emptyRoots 0 Y) :
    @Continuous (MMap M) (ShapeInto E Y)
      (FatTransfer.pointwiseTopology M) (shapeTopology E Y)
      (fun F => parameter hc ha hd R F.map F.mem) := by
  letI : TopologicalSpace (RootedWord emptyRoots) := ⊥
  letI : DiscreteTopology (RootedWord emptyRoots) := ⟨rfl⟩
  letI : TopologicalSpace Word := ⊥
  letI : DiscreteTopology Word := ⟨rfl⟩
  letI : TopologicalSpace (MMap M) := FatTransfer.pointwiseTopology M
  letI : TopologicalSpace (ShapeInto E Y) := shapeTopology E Y
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  have he : Continuous (fun F : MMap M => F (unrootedNode x.val)) :=
    (continuous_apply (unrootedNode x.val)).comp continuous_induced_dom
  have hR : Continuous (fun z : RootedWord emptyRoots => R.map z.absolute) :=
    continuous_of_discreteTopology
  exact hR.comp he

theorem souslin_diary_ramsey {S Y : Set Word}
    (hcS : PairwiseCompatible S) (hdS : IsDiary S)
    (hcY : PairwiseCompatible Y) (haY : PrefixAntichain Y)
    (hdY : IsDiary (shapeType Y)) (hY : OneType.OnePointExtensionProperty Y)
    {κ : Type*} [Fintype κ] (colour : ShapeInto S Y → κ)
    (hcolour : ∀ c, SouslinMeasurable (shapeTopology S Y) {h | colour h = c}) :
    ∃ h : ShapeInto S Y, ∀ q q' : ShapeInto S (Set.range h.val),
      colour (widenTarget (range_subset h) q) =
        colour (widenTarget (range_subset h) q') := by
  have hs : IsDiary (shapeType S) := by rwa [shapeType_eq_of_diary hcS hdS]
  obtain ⟨R⟩ := unrooted_replacement Y hcY haY hdY hY
  let π (F : MMap M) := parameter hcS hdS.1 hs R F.map F.mem
  letI : TopologicalSpace (MMap M) := FatTransfer.pointwiseTopology M
  letI : TopologicalSpace (ShapeInto S Y) := shapeTopology S Y
  have hπ : Continuous π := parameter_continuous hcS hdS.1 hs R
  have hf (c : κ) : SouslinMeasurable (FatTransfer.pointwiseTopology M)
      {F | colour (π F) = c} := (hcolour c).preimage hπ
  obtain ⟨F,hF⟩ := souslinMonoidColouring emptyRoots_length (fun G => colour (π G)) hf
  let h := π F
  refine ⟨h,?_⟩
  intro q q'
  obtain ⟨G,hG⟩ := parameter_cone hcS hdS.1 hs (fixed_of_diary hcS hdS)
    hcS hdS.1 hs hcY R F q
  obtain ⟨G',hG'⟩ := parameter_cone hcS hdS.1 hs (fixed_of_diary hcS hdS)
    hcS hdS.1 hs hcY R F q'
  have he : π (MMap.comp M F G) = widenTarget (range_subset h) q :=
    Subtype.ext (funext hG)
  have he' : π (MMap.comp M F G') = widenTarget (range_subset h) q' :=
    Subtype.ext (funext hG')
  rw [← he,← he']
  exact hF G G'

end UnrootedRamsey

namespace CopySpace

open CodedPoset
open scoped PosetDiariesFatTrees.CodedOrder

universe a b
variable {s : Nat → Word} (X₀ : Copy s)
variable {T : Type a} {Label : Type b} [PartialOrder T] [LevelTree T]
variable {S : STree T Label} (H : SMTree S)

/-- Product topology of the literal recorded approximations. -/
def approximationTopology : TopologicalSpace (Copy s) :=
  TopologicalSpace.induced (fun X => fun n => approx n X)
    (@Pi.topologicalSpace Nat (fun n => Approx s n) (fun _ => ⊥))

theorem transfer_fat_continuous (P : DiaryBase s) (π : MMap H → Copy s)
    (hπ : LeafFinitary H π) :
    @Continuous (FatTree H) (Copy s)
      (FatTree.approximationSystem H).ellentuckTopology
      (approximationTopology (s := s)) (fun U => π (FatTree.associatedMap H U)) := by
  letI : TopologicalSpace (FatTree H) := (FatTree.approximationSystem H).ellentuckTopology
  letI : (n : Nat) → TopologicalSpace (Approx s n) := fun _ => ⊥
  letI : TopologicalSpace (Copy s) := approximationTopology (s := s)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  obtain ⟨k,hk⟩ := finite_approx_dependence H P π hπ n
  rw [continuous_def]
  intro O hO
  apply ((FatTree.approximationSystem H).isOpen_ellentuck_iff _).mpr
  intro U hU
  let A := FatTree.approximationSystem H
  refine ⟨k,A.approx k U,U,⟨A.le_refl U,rfl⟩,?_⟩
  intro V hV
  change approx n (π (FatTree.associatedMap H V)) ∈ O
  rw [hk _ _ (fun x hx => FatTransfer.associatedMap_agrees H hV.2 hx)]
  exact hU

/-- A continuous parameter on fat trees with arbitrary target
topology gives a monochromatic full monoid cone. -/
theorem fat_parameter_homogeneous {A : Set Word} [Finite A] [Nonempty A]
    {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    {X : Type*} [TopologicalSpace X]
    (π : MMap (isometricSMTree hl) → X)
    (hπ : @Continuous (FatTree (isometricSMTree hl)) X
      (FatTree.approximationSystem (isometricSMTree hl)).ellentuckTopology inferInstance
      (fun U => π (FatTree.associatedMap (isometricSMTree hl) U)))
    {κ : Type*} [Fintype κ] (colour : X → κ)
    (hcolour : ∀ c, SouslinMeasurable (inferInstance : TopologicalSpace X)
      {X | colour X = c}) :
    ∃ F : MMap (isometricSMTree hl), ∀ G G',
      colour (π (MMap.comp (isometricSMTree hl) F G)) =
      colour (π (MMap.comp (isometricSMTree hl) F G')) := by
  let H := isometricSMTree hl
  let A₀ := FatTree.approximationSystem H
  let R := FatTree.fatTreeAbstractRamseySpace H
  letI : TopologicalSpace (FatTree H) := A₀.ellentuckTopology
  have hf (c : κ) : IsRamsey R {U | colour (π (FatTree.associatedMap H U)) = c} :=
    souslinMeasurable_isRamsey R (FatTree.fusionComplete H) ((hcolour c).preimage hπ)
  let U₀ := FatTree.identityFatTree H
  obtain ⟨V,hV,hmono⟩ := finiteRamseyFibres R
    (fun U => colour (π (FatTree.associatedMap H U))) hf A₀.empty U₀
      ⟨U₀,A₀.le_refl U₀,A₀.approx_zero U₀⟩
  refine ⟨FatTree.associatedMap H V,?_⟩
  intro G G'
  obtain ⟨U,hU,he⟩ := fat_cone_cover hl V G
  obtain ⟨W,hW,he'⟩ := fat_cone_cover hl V G'
  rw [← he,← he']
  exact hmono U ⟨hU,A₀.approx_zero U⟩ W ⟨hW,A₀.approx_zero W⟩

theorem transfer_fat_homogeneous {A : Set Word} [Finite A] [Nonempty A]
    {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (P : DiaryBase s) (π : MMap (isometricSMTree hl) → Copy s)
    (hπ : LeafFinitary (isometricSMTree hl) π)
    {κ : Type*} [Fintype κ] (colour : Copy s → κ)
    (hcolour : ∀ c, SouslinMeasurable (approximationTopology (s := s))
      {X | colour X = c}) :
    ∃ F : MMap (isometricSMTree hl), ∀ G G',
      colour (π (MMap.comp (isometricSMTree hl) F G)) =
      colour (π (MMap.comp (isometricSMTree hl) F G')) := by
  letI : TopologicalSpace (Copy s) := approximationTopology (s := s)
  exact fat_parameter_homogeneous hl π
    (transfer_fat_continuous (isometricSMTree hl) P π hπ) colour hcolour

theorem rooted_souslin_of_transfer {A : Set Word} [Finite A] [Nonempty A]
    {l : Nat} (hl : ∀ a ∈ A, a.length = l) (P : DiaryBase s)
    {n d : Nat} {a : (Sys X₀).Approx n} {Y : Copy s}
    (tr : ConcreteTransfer X₀ (isometricSMTree hl) (d := d) a Y)
    {κ : Type*} [Fintype κ] (colour : Copy s → κ)
    (hcolour : ∀ c, SouslinMeasurable (approximationTopology (s := s))
      {X | colour X = c}) :
    ∃ Z ∈ (Sys X₀).levelNeighborhood d Y,
      ((Sys X₀).neighborhood a Z).Nonempty ∧
      ∀ U ∈ (Sys X₀).neighborhood a Z, ∀ V ∈ (Sys X₀).neighborhood a Z,
        colour U = colour V := by
  obtain ⟨F,hF⟩ := transfer_fat_homogeneous hl P tr.map tr.finite_leaves colour hcolour
  obtain ⟨Z,hZ,hne,hcover⟩ := tr.covers F
  refine ⟨Z,hZ,hne,?_⟩
  intro U hU V hV
  obtain ⟨G,rfl⟩ := hcover hU
  obtain ⟨G',rfl⟩ := hcover hV
  exact hF G G'

/-- Both parts of the rooted Ramsey theorem use the same concrete
transfer. Package its existence independently of the diary A.3(2)
endpoint. -/
theorem rooted_transfer_exists (P : DiaryBase s)
    {n d : Nat} (a : (Sys X₀).Approx n) (Y : Copy s)
    (hd : (finitization X₀).HasDepth a Y d) :
    let l := leafCut Y.val d
    let A := level (Set.range Y.val) l
    ∃ inst : Nonempty A,
      letI := inst
      Nonempty (ConcreteTransfer X₀ (isometricSMTree (fun _ (h : _ ∈ A) => h.2)) (d := d) a Y) := by
  let hsub : LiteralSubdiary := fun D hc hd Z hZ => compatible_subdiary hc hd hZ
  obtain ⟨X,hX⟩ := exists_in_neighborhood_at_depth X₀ P hsub a Y hd
  have hd' : (finitization X₀).HasDepth (approx n X) Y d := by rwa [hX.2]
  let l := leafCut Y.val d
  let A := level (Set.range Y.val) l
  have hl : ∀ w ∈ A, w.length = l := fun _ h => h.2
  letI : Nonempty A := by
    obtain ⟨w,hw⟩ := level_nonempty_of_extension (Set.range Y.val) l
      (copy_extensionProperty P.strictLength P.compatible P.extension Y)
    exact ⟨⟨w,hw⟩⟩
  have hcut := copy_cut P Y d
  obtain ⟨R⟩ := replacement_self P hsub Y l hcut
  have ht := concreteTransfer_of_replacement X₀ P hsub hl X Y n d
    (depth_cut_eq X₀ X Y hd') rfl hX.1 (aboveCut_cones _ _) R hd'
  refine ⟨inferInstance,?_⟩
  rwa [hX.2] at ht

theorem rooted_finite_ramsey (P : DiaryBase s)
    {n d m : Nat} (a : (Sys X₀).Approx n) (Y : Copy s)
    (hd : (finitization X₀).HasDepth a Y d)
    {κ : Type*} [Fintype κ] (colour : (Sys X₀).Approx m → κ) :
    ∃ Z ∈ (Sys X₀).levelNeighborhood d Y,
      ((Sys X₀).neighborhood a Z).Nonempty ∧
      ∀ U ∈ (Sys X₀).neighborhood a Z, ∀ V ∈ (Sys X₀).neighborhood a Z,
        colour (approx m U) = colour (approx m V) := by
  obtain ⟨inst,htr⟩ := rooted_transfer_exists X₀ P a Y hd
  letI := inst
  obtain ⟨tr⟩ := htr
  exact finite_colouring_of_transfer X₀ _ P tr colour

theorem rooted_souslin_ramsey (P : DiaryBase s)
    {n d : Nat} (a : (Sys X₀).Approx n) (Y : Copy s)
    (hd : (finitization X₀).HasDepth a Y d)
    {κ : Type*} [Fintype κ] (colour : Copy s → κ)
    (hcolour : ∀ c, SouslinMeasurable (approximationTopology (s := s))
      {X | colour X = c}) :
    ∃ Z ∈ (Sys X₀).levelNeighborhood d Y,
      ((Sys X₀).neighborhood a Z).Nonempty ∧
      ∀ U ∈ (Sys X₀).neighborhood a Z, ∀ V ∈ (Sys X₀).neighborhood a Z,
        colour U = colour V := by
  obtain ⟨inst,htr⟩ := rooted_transfer_exists X₀ P a Y hd
  letI := inst
  obtain ⟨tr⟩ := htr
  exact rooted_souslin_of_transfer X₀ _ P tr colour hcolour


/-- Subspace topology on the actual neighbourhood [a,Y]. -/
def neighborhoodTopology {n : Nat} (a : (Sys X₀).Approx n) (Y : Copy s) :
    TopologicalSpace ((Sys X₀).neighborhood a Y) :=
  TopologicalSpace.induced (fun X : (Sys X₀).neighborhood a Y => X.val)
    (approximationTopology (s := s))

/-- The literal relative-domain version of the Souslin theorem.
No extension of the colouring outside the neighbourhood is needed. -/
theorem rooted_souslin_local {A : Set Word} [Finite A] [Nonempty A]
    {l : Nat} (hl : ∀ a ∈ A, a.length = l) (P : DiaryBase s)
    {n d : Nat} {a : (Sys X₀).Approx n} {Y : Copy s}
    (tr : ConcreteTransfer X₀ (isometricSMTree hl) (d := d) a Y)
    {κ : Type*} [Fintype κ] (colour : ((Sys X₀).neighborhood a Y) → κ)
    (hcolour : ∀ c, SouslinMeasurable (neighborhoodTopology X₀ a Y)
      {X | colour X = c}) :
    ∃ Z, ∃ hZ : Z ∈ (Sys X₀).levelNeighborhood d Y,
      ((Sys X₀).neighborhood a Z).Nonempty ∧
      ∀ U (hU : U ∈ (Sys X₀).neighborhood a Z)
        V (hV : V ∈ (Sys X₀).neighborhood a Z),
        colour ⟨U,hU.1.trans hZ.1,hU.2⟩ = colour ⟨V,hV.1.trans hZ.1,hV.2⟩ := by
  let H := isometricSMTree hl
  let π (F : MMap H) : (Sys X₀).neighborhood a Y := ⟨tr.map F,tr.maps_to F⟩
  letI : TopologicalSpace (Copy s) := approximationTopology (s := s)
  letI : TopologicalSpace (FatTree H) := (FatTree.approximationSystem H).ellentuckTopology
  letI : TopologicalSpace ((Sys X₀).neighborhood a Y) := neighborhoodTopology X₀ a Y
  have hπ : Continuous (fun U => π (FatTree.associatedMap H U)) := by
    apply continuous_induced_rng.mpr
    exact transfer_fat_continuous H P tr.map tr.finite_leaves
  obtain ⟨F,hF⟩ := fat_parameter_homogeneous hl π hπ colour hcolour
  obtain ⟨Z,hZ,hne,hcover⟩ := tr.covers F
  refine ⟨Z,hZ,hne,?_⟩
  intro U hU V hV
  obtain ⟨G,hG⟩ := hcover hU
  obtain ⟨G',hG'⟩ := hcover hV
  have he : π (MMap.comp H F G) = ⟨U,hU.1.trans hZ.1,hU.2⟩ := Subtype.ext hG
  have he' : π (MMap.comp H F G') = ⟨V,hV.1.trans hZ.1,hV.2⟩ := Subtype.ext hG'
  rw [← he,← he']
  exact hF G G'

theorem rooted_souslin_ramsey_local (P : DiaryBase s)
    {n d : Nat} (a : (Sys X₀).Approx n) (Y : Copy s)
    (hd : (finitization X₀).HasDepth a Y d)
    {κ : Type*} [Fintype κ] (colour : ((Sys X₀).neighborhood a Y) → κ)
    (hcolour : ∀ c, SouslinMeasurable (neighborhoodTopology X₀ a Y)
      {X | colour X = c}) :
    ∃ Z, ∃ hZ : Z ∈ (Sys X₀).levelNeighborhood d Y,
      ((Sys X₀).neighborhood a Z).Nonempty ∧
      ∀ U (hU : U ∈ (Sys X₀).neighborhood a Z)
        V (hV : V ∈ (Sys X₀).neighborhood a Z),
        colour ⟨U,hU.1.trans hZ.1,hU.2⟩ = colour ⟨V,hV.1.trans hZ.1,hV.2⟩ := by
  obtain ⟨inst,htr⟩ := rooted_transfer_exists X₀ P a Y hd
  letI := inst
  obtain ⟨tr⟩ := htr
  exact rooted_souslin_local X₀ _ P tr colour hcolour


def neighborhoodApproximations {n : Nat} (a : (Sys X₀).Approx n) (Y : Copy s)
    (m : Nat) : Set (Approx s m) := approx m '' (Sys X₀).neighborhood a Y

/-- A colouring of the actual set r_m[[a,Y]], with no assumptions
on its extension to all finite approximations. -/
theorem rooted_finite_of_transfer_local {A : Set Word} [Finite A] [Nonempty A]
    {l : Nat} (hl : ∀ a ∈ A, a.length = l) (P : DiaryBase s)
    {n d m : Nat} {a : (Sys X₀).Approx n} {Y : Copy s}
    (tr : ConcreteTransfer X₀ (isometricSMTree hl) (d := d) a Y)
    {κ : Type*} [Fintype κ] (colour : neighborhoodApproximations X₀ a Y m → κ) :
    ∃ Z, ∃ hZ : Z ∈ (Sys X₀).levelNeighborhood d Y,
      ((Sys X₀).neighborhood a Z).Nonempty ∧
      ∀ U (hU : U ∈ (Sys X₀).neighborhood a Z)
        V (hV : V ∈ (Sys X₀).neighborhood a Z),
        colour ⟨approx m U,⟨U,⟨hU.1.trans hZ.1,hU.2⟩,rfl⟩⟩ =
          colour ⟨approx m V,⟨V,⟨hV.1.trans hZ.1,hV.2⟩,rfl⟩⟩ := by
  let H := isometricSMTree hl
  let π (F : MMap H) : neighborhoodApproximations X₀ a Y m :=
    ⟨approx m (tr.map F),⟨tr.map F,tr.maps_to F,rfl⟩⟩
  obtain ⟨k,hk⟩ := finite_approx_dependence H P tr.map tr.finite_leaves m
  obtain ⟨F,hF⟩ := finiteMonoidColouring H k (fun G => colour (π G))
    (fun G G' h => congrArg colour (Subtype.ext (hk G G' h)))
  obtain ⟨Z,hZ,hne,hcover⟩ := tr.covers F
  refine ⟨Z,hZ,hne,?_⟩
  intro U hU V hV
  obtain ⟨G,hG⟩ := hcover hU
  obtain ⟨G',hG'⟩ := hcover hV
  have he : π (MMap.comp H F G) =
      ⟨approx m U,⟨U,⟨hU.1.trans hZ.1,hU.2⟩,rfl⟩⟩ :=
    Subtype.ext (congrArg (approx m) hG)
  have he' : π (MMap.comp H F G') =
      ⟨approx m V,⟨V,⟨hV.1.trans hZ.1,hV.2⟩,rfl⟩⟩ :=
    Subtype.ext (congrArg (approx m) hG')
  rw [← he,← he']
  exact hF G G'

theorem rooted_finite_ramsey_local (P : DiaryBase s)
    {n d m : Nat} (a : (Sys X₀).Approx n) (Y : Copy s)
    (hd : (finitization X₀).HasDepth a Y d)
    {κ : Type*} [Fintype κ] (colour : neighborhoodApproximations X₀ a Y m → κ) :
    ∃ Z, ∃ hZ : Z ∈ (Sys X₀).levelNeighborhood d Y,
      ((Sys X₀).neighborhood a Z).Nonempty ∧
      ∀ U (hU : U ∈ (Sys X₀).neighborhood a Z)
        V (hV : V ∈ (Sys X₀).neighborhood a Z),
        colour ⟨approx m U,⟨U,⟨hU.1.trans hZ.1,hU.2⟩,rfl⟩⟩ =
          colour ⟨approx m V,⟨V,⟨hV.1.trans hZ.1,hV.2⟩,rfl⟩⟩ := by
  obtain ⟨inst,htr⟩ := rooted_transfer_exists X₀ P a Y hd
  letI := inst
  obtain ⟨tr⟩ := htr
  exact rooted_finite_of_transfer_local X₀ _ P tr colour

end CopySpace

namespace UnrootedRamsey

open CodedPoset
open scoped PosetDiariesFatTrees.CodedOrder

theorem finite_diary_ramsey_exact {E S Y : Set Word} [Finite E]
    (hdE : IsDiary E) (hdS : IsDiary S)
    (hdY : IsDiary (shapeType Y)) (hY : OneType.OnePointExtensionProperty Y)
    {κ : Type*} [Fintype κ] (colour : ShapeInto E Y → κ) :
    ∃ h : ShapeInto S Y, ∀ q q' : ShapeInto E (Set.range h.val),
      colour (widenTarget (range_subset h) q) =
        colour (widenTarget (range_subset h) q') :=
  finite_diary_ramsey (diary_compatible hdE) hdE (diary_compatible hdS) hdS
    (diaryType_compatible hdY) hdY (diaryType_antichain hdY) hY colour

theorem souslin_diary_ramsey_exact {S Y : Set Word}
    (hdS : IsDiary S) (hdY : IsDiary (shapeType Y)) (hY : OneType.OnePointExtensionProperty Y)
    {κ : Type*} [Fintype κ] (colour : ShapeInto S Y → κ)
    (hcolour : ∀ c, SouslinMeasurable (shapeTopology S Y) {h | colour h = c}) :
    ∃ h : ShapeInto S Y, ∀ q q' : ShapeInto S (Set.range h.val),
      colour (widenTarget (range_subset h) q) =
        colour (widenTarget (range_subset h) q') :=
  souslin_diary_ramsey (diary_compatible hdS) hdS (diaryType_compatible hdY)
    (diaryType_antichain hdY) hdY hY colour hcolour

end UnrootedRamsey
end PosetDiariesFatTrees
