import RamseySpace.TwoSorted.Diagonal
import RamseySpace.TwoSorted.SouslinClosure
import RamseySpace.Sigma
import SuccessorTree.FatTree.BorelImage

/-! Souslin measurability here means the least sigma field containing
the opens and closed under the Souslin operation. Use the existing
two-sorted Souslin theorem on the diagonal, rather than a new
regularity axiom for fat-tree colourings. -/
namespace PosetDiariesFatTrees

open RamseySpace

universe u v w

inductive SouslinMeasurable {X : Type u} (τ : TopologicalSpace X) : Set X → Prop
  | openSet {U : Set X} : @IsOpen X τ U → SouslinMeasurable τ U
  | compl {U : Set X} : SouslinMeasurable τ U → SouslinMeasurable τ Uᶜ
  | iUnion (U : Nat → Set X) : (∀ i, SouslinMeasurable τ (U i)) →
      SouslinMeasurable τ (⋃ i, U i)
  | operation (A : Souslin.Scheme X) : (∀ s, SouslinMeasurable τ (A s)) →
      SouslinMeasurable τ (Souslin.operation A)

/-- The generated field is minimal among families containing the
opens and closed under the three stated operations. -/
theorem SouslinMeasurable.minimal {X : Type u} {τ : TopologicalSpace X}
    (P : Set X → Prop) (ho : ∀ U, @IsOpen X τ U → P U)
    (hc : ∀ U, P U → P Uᶜ)
    (hu : ∀ V : Nat → Set X, (∀ i, P (V i)) → P (⋃ i, V i))
    (hs : ∀ A : Souslin.Scheme X, (∀ s, P (A s)) → P (Souslin.operation A))
    {U : Set X} (h : SouslinMeasurable τ U) : P U := by
  induction h with
  | openSet h => exact ho _ h
  | compl _ ih => exact hc _ ih
  | iUnion V _ ih => exact hu V ih
  | operation A _ ih => exact hs A ih

theorem preimage_souslin_operation {X : Type u} {Y : Type v}
    (f : X → Y) (A : Souslin.Scheme Y) :
    f ⁻¹' Souslin.operation A = Souslin.operation (fun s => f ⁻¹' A s) := by
  ext x
  rfl

theorem SouslinMeasurable.preimage {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    {U : Set Y} (h : SouslinMeasurable (inferInstance : TopologicalSpace Y) U) :
    SouslinMeasurable (inferInstance : TopologicalSpace X) (f ⁻¹' U) := by
  induction h with
  | openSet ho => exact .openSet (ho.preimage hf)
  | compl _ ih =>
    rw [Set.preimage_compl]
    exact .compl ih
  | iUnion V _ ih =>
    rw [Set.preimage_iUnion]
    exact .iUnion _ ih
  | operation A _ ih =>
    rw [preimage_souslin_operation]
    exact .operation _ ih

theorem souslinMeasurable_isRamsey {S : ApproximationSystem.{u,v}}
    (R : AbstractRamseySpace S) (C : FusionComplete S)
    {U : Set S.Point} (h : SouslinMeasurable S.ellentuckTopology U) :
    IsRamsey R U := by
  induction h with
  | openSet h =>
    exact isRamsey_of_isEllentuckOpen R C ((S.isOpen_ellentuck_iff _).mp h)
  | compl _ ih => exact IsRamsey.compl R ih
  | iUnion V _ ih => exact RamseySpace.CombinatorialForcing.isRamsey_iUnion R C V ih
  | operation A _ ih =>
    exact (TwoSorted.diagonal_isRamsey_iff R _).mp
      (TwoSorted.CombinatorialForcing.isRamsey_souslin
        (TwoSorted.diagonalAbstractRamseySystem R) C A
        (fun s => (TwoSorted.diagonal_isRamsey_iff R _).mpr (ih s)))

/-- Homogeneity by successively deciding the finitely many colour
fibres. This uses Ramsey sets directly, without any measurability
assumption on the colour values as a topological space. -/
theorem finiteRamseyFibres {S : ApproximationSystem.{u,v}}
    (R : AbstractRamseySpace S)
    {κ : Type w} [Fintype κ]
    (colour : S.Point → κ) (h : ∀ c, IsRamsey R {X | colour X = c})
    {n : Nat} (a : S.Approx n) (A : S.Point)
    (hne : (S.neighborhood a A).Nonempty) :
    ∃ B, B ∈ S.neighborhood a A ∧
      ∀ X ∈ S.neighborhood a B, ∀ Y ∈ S.neighborhood a B, colour X = colour Y := by
  classical
  have decideFibre (B : S.Point) (hB : (S.neighborhood a B).Nonempty) (c : κ) :
      ∃ C, C ∈ S.neighborhood a B ∧
        (S.neighborhood a C ⊆ {X | colour X = c} ∨
          Disjoint (S.neighborhood a C) {X | colour X = c}) :=
    (isRamsey_iff_onBasicNeighborhoods R _).mp (h c) a B hB
  have aux (K : Finset κ) (B : S.Point) (hB : B ∈ S.neighborhood a A) :
      ∃ C, C ∈ S.neighborhood a B ∧
        ((∃ c ∈ K, S.neighborhood a C ⊆ {X | colour X = c}) ∨
          ∀ c ∈ K, Disjoint (S.neighborhood a C) {X | colour X = c}) := by
    induction K using Finset.induction_on generalizing B with
    | empty =>
      refine ⟨B,⟨S.le_refl B,hB.2⟩,Or.inr ?_⟩
      simp
    | @insert c K hc ih =>
      obtain ⟨C,hCB,hC⟩ := ih B hB
      rcases hC with ⟨d,hd,hs⟩ | havoid
      · exact ⟨C,hCB,Or.inl ⟨d,Finset.mem_insert_of_mem hd,hs⟩⟩
      · obtain ⟨D,hDC,hD⟩ := decideFibre C ⟨C,S.le_refl C,hCB.2⟩ c
        refine ⟨D,S.neighborhood_mono hCB.1 hDC,?_⟩
        rcases hD with hs | hd
        · exact Or.inl ⟨c,Finset.mem_insert_self c K,hs⟩
        · right
          intro d hmem
          rcases Finset.mem_insert.mp hmem with rfl | hd'
          · exact hd
          · exact (havoid d hd').mono_left (S.neighborhood_mono hDC.1)
  obtain ⟨B,hB⟩ := hne
  obtain ⟨C,hCB,hC⟩ := aux Finset.univ B hB
  rcases hC with ⟨c,_,hc⟩ | havoid
  · exact ⟨C,S.neighborhood_mono hB.1 hCB,fun X hX Y hY => (hc hX).trans (hc hY).symm⟩
  · exact False.elim (Set.disjoint_left.mp (havoid (colour C) (Finset.mem_univ _))
      ⟨S.le_refl C,hCB.2⟩ rfl)

namespace FatTransfer

open SuccessorTree SuccessorTree.SMTree

variable {T : Type u} {Label : Type v} [PartialOrder T] [LevelTree T]
variable {S : STree T Label} (H : SMTree S)

/-- Pointwise convergence on the monoid, with the nodes discrete. -/
def pointwiseTopology : TopologicalSpace (MMap H) :=
  TopologicalSpace.induced (fun F : MMap H => fun x : T => F x)
    (@Pi.topologicalSpace T (fun _ => T) (fun _ => ⊥))

theorem partialMap_eq_of_initialSegment {U V : FatTree H} {n : Nat}
    (h : U.initialSegment H n = V.initialSegment H n) :
    FatTree.partialMap H U n = FatTree.partialMap H V n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hU : FatTree.ExtendsStem H (V.initialSegment H (n+1)) U :=
      FatTree.extendsStem_of_initialSegment_eq H h
    have hV : FatTree.ExtendsStem H (V.initialSegment H (n+1)) V :=
      FatTree.extendsStem_of_initialSegment_eq H rfl
    let i : Fin ((V.initialSegment H (n+1)).height) := ⟨n,Nat.lt_succ_self n⟩
    have he := (FatTree.rowExtension_eq_of_extendsStem H hU i).trans
      (FatTree.rowExtension_eq_of_extendsStem H hV i).symm
    have he' : U.rowExtension H n = V.rowExtension H n := he
    have h' := (FatTree.a1_three H h).2 n (Nat.lt_succ_self _)
    rw [FatTree.partialMap_succ,FatTree.partialMap_succ,ih h',he']

theorem associatedMap_agrees {U V : FatTree H} {n : Nat}
    (h : (FatTree.approximationSystem H).approx n U =
      (FatTree.approximationSystem H).approx n V) {x : T}
    (hx : LevelTree.lev x < n) :
    FatTree.associatedMap H U x = FatTree.associatedMap H V x := by
  cases n with
  | zero => omega
  | succ n =>
    have he : U.initialSegment H (n+1) = V.initialSegment H (n+1) :=
      congrArg (fun a : FatTree.ExactApprox H (n+1) => a.val) h
    rw [FatTree.associatedMap_eq_stage_of_level_le H U n x (by omega),
      FatTree.associatedMap_eq_stage_of_level_le H V n x (by omega),
      partialMap_eq_of_initialSegment H he]

theorem associatedMap_continuous :
    @Continuous (FatTree H) (MMap H)
      (FatTree.approximationSystem H).ellentuckTopology (pointwiseTopology H)
      (FatTree.associatedMap H) := by
  letI : TopologicalSpace (FatTree H) := (FatTree.approximationSystem H).ellentuckTopology
  letI : TopologicalSpace T := ⊥
  letI : DiscreteTopology T := ⟨rfl⟩
  letI : TopologicalSpace (MMap H) := pointwiseTopology H
  change Continuous (FatTree.associatedMap H)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  rw [continuous_def]
  intro U hU
  apply ((FatTree.approximationSystem H).isOpen_ellentuck_iff _).mpr
  intro V hV
  let n := LevelTree.lev x+1
  let A := FatTree.approximationSystem H
  refine ⟨n,A.approx n V,V,⟨A.le_refl V,rfl⟩,?_⟩
  intro W hW
  change FatTree.associatedMap H W x ∈ U
  rw [associatedMap_agrees H hW.2 (by dsimp [n]; omega)]
  exact hV

/-- The abstract Souslin result is applied to fat trees alone. It
does not require the diary-space amalgamation axiom. -/
theorem fatSouslinHomogeneous {κ : Type w} [Fintype κ]
    (colour : MMap H → κ)
    (h : ∀ c, SouslinMeasurable (pointwiseTopology H) {F | colour F = c}) :
    ∃ V : FatTree H, ∀ U, FatTree.Reduces H U V →
      colour (FatTree.associatedMap H U) = colour (FatTree.associatedMap H V) := by
  let A := FatTree.approximationSystem H
  let R := FatTree.fatTreeAbstractRamseySpace H
  letI : TopologicalSpace (FatTree H) := A.ellentuckTopology
  letI : TopologicalSpace (MMap H) := pointwiseTopology H
  have hf (c : κ) : IsRamsey R {U | colour (FatTree.associatedMap H U) = c} :=
    souslinMeasurable_isRamsey R (FatTree.fusionComplete H)
      ((h c).preimage (associatedMap_continuous H))
  let V₀ := FatTree.identityFatTree H
  have hne : (A.neighborhood A.empty V₀).Nonempty :=
    ⟨V₀,A.le_refl V₀,A.approx_zero V₀⟩
  obtain ⟨V,hV,hmono⟩ := finiteRamseyFibres R
    (fun U => colour (FatTree.associatedMap H U)) hf A.empty V₀ hne
  refine ⟨V,?_⟩
  intro U hUV
  exact hmono U ⟨hUV,A.approx_zero U⟩ V ⟨A.le_refl V,A.approx_zero V⟩

end FatTransfer
end PosetDiariesFatTrees
