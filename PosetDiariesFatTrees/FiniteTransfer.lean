import SuccessorTree.ShapeFiniteRamsey

/-! Finite Ramsey transfer, expressed in terms of literal composition.
This module has no dependence on fat subtrees or diary amalgamation.
The final lemma isolates precisely the two inputs of rooted transfer:
finite determination and containment of the relevant copy cone. -/
namespace PosetDiariesFatTrees

open SuccessorTree SuccessorTree.SMTree

universe u v w p q z

variable {T : Type u} {Label : Type v} [PartialOrder T] [LevelTree T]
variable {S : STree T Label}

/-- The upstream finite theorem for a colouring of total maps determined
by the prescribed finite initial segment. -/
theorem finiteSubspaceColouring (H : SMTree S) (n k : Nat)
    {κ : Type w} [Fintype κ] (colour : ShapeSubspace H n → κ)
    (hdep : ∀ F G : ShapeSubspace H n,
      (∀ x : T, LevelTree.lev x < n+k → F.val x = G.val x) →
      colour F = colour G) :
    ∃ W : ShapeSubspace H n, ∀ F G : ShapeSubspace H n,
      colour (ShapeSubspace.comp H W F) =
        colour (ShapeSubspace.comp H W G) := by
  classical
  let c : AM H n k → κ :=
    fun a => colour ⟨a.representative H, a.representative_fixesBelow H⟩
  obtain ⟨W,hW⟩ := H.shapePreservingRamsey n k c
  refine ⟨W, ?_⟩
  have hagree (F : ShapeSubspace H n) :
      c (H.shapeActK n k W (F.val.toAM H n k F.property)) =
        colour (ShapeSubspace.comp H W F) := by
    apply hdep
    intro x hx
    change (H.shapeActK n k W (F.val.toAM H n k F.property)).representative H x =
      W.val (F.val x)
    rw [H.shapeActK_representative_agrees n k W _ x hx,
      MMap.toAM_representative_agrees H F.val n k F.property x hx]
  intro F G
  rw [← hagree F, ← hagree G]
  exact hW _ _

/-- The same statement at the empty stem, on the actual monoid. -/
theorem finiteMonoidColouring (H : SMTree S) (k : Nat)
    {κ : Type w} [Fintype κ] (colour : MMap H → κ)
    (hdep : ∀ F G : MMap H,
      (∀ x : T, LevelTree.lev x < k → F x = G x) →
      colour F = colour G) :
    ∃ W : MMap H, ∀ F G : MMap H,
      colour (MMap.comp H W F) = colour (MMap.comp H W G) := by
  let c : ShapeSubspace H 0 → κ := fun F => colour F.val
  have hd (F G : ShapeSubspace H 0)
      (he : ∀ x : T, LevelTree.lev x < 0+k → F.val x = G.val x) :
      c F = c G := hdep F.val G.val (by simpa using he)
  obtain ⟨W,hW⟩ := finiteSubspaceColouring H 0 k c hd
  refine ⟨W.val, ?_⟩
  intro F G
  let F0 : ShapeSubspace H 0 := ⟨F, fun x hx => by omega⟩
  let G0 : ShapeSubspace H 0 := ⟨G, fun x hx => by omega⟩
  exact hW F0 G0

/-- Finite approximation of a rooted transfer into a copy neighbourhood.
The depth-preserving refinements have their own type, since a refinement
fixing the ambient stem need not itself extend the smaller stem. -/
theorem rootedFiniteTransfer (H : SMTree S)
    {P : Type p} {Q : Type q} {Z : Type z}
    (π : MMap H → P) (approx : P → Q)
    (refinements : Set Z) (cone : Z → Set P)
    (hcover : ∀ F : MMap H, ∃ W ∈ refinements,
      (cone W).Nonempty ∧ cone W ⊆
        Set.range (fun G : MMap H => π (MMap.comp H F G)))
    (k : Nat)
    (hdep : ∀ F G : MMap H,
      (∀ x : T, LevelTree.lev x < k → F x = G x) →
      approx (π F) = approx (π G))
    {κ : Type w} [Fintype κ] (colour : Q → κ) :
    ∃ W ∈ refinements, (cone W).Nonempty ∧
      ∀ x ∈ cone W, ∀ y ∈ cone W, colour (approx x) = colour (approx y) := by
  obtain ⟨F,hF⟩ := finiteMonoidColouring H k
    (fun G => colour (approx (π G)))
    (fun G G' h => congrArg colour (hdep G G' h))
  obtain ⟨W,hW,hne,hsub⟩ := hcover F
  refine ⟨W,hW,hne,?_⟩
  intro x hx y hy
  obtain ⟨G,rfl⟩ := hsub hx
  obtain ⟨G',rfl⟩ := hsub hy
  exact hF G G'

end PosetDiariesFatTrees
