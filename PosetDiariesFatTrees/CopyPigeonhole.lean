import PosetDiariesFatTrees.CopyAmalgamationAxioms
import PosetDiariesFatTrees.FiniteTransfer

/-! The remaining pigeonhole input is a concrete rooted transfer
with pointwise finite dependence and cone containment. The uniform
finite restriction for a full recorded approximation is derived,
rather than assumed, from the finite leaf witnesses. -/
namespace PosetDiariesFatTrees.CopySpace

open RamseySpace SuccessorTree SuccessorTree.SMTree CodedPoset
open scoped PosetDiariesFatTrees.CodedOrder

universe u v
variable {s : Nat → Word} (X₀ : Copy s)
variable {T : Type u} {Label : Type v} [PartialOrder T] [LevelTree T]
variable {S : STree T Label} (H : SMTree S)

def AgreesBelow (F G : MMap H) (k : Nat) : Prop :=
  ∀ x : T, LevelTree.lev x < k → F x = G x

/-- Each individual output leaf depends on some finite restriction
of the monoid map. No uniform bound over all leaves is required. -/
def LeafFinitary (π : MMap H → Copy s) : Prop :=
  ∀ i, ∃ k, ∀ F G : MMap H, AgreesBelow H F G k →
    (π F).val i = (π G).val i

theorem finite_leaf_dependence (π : MMap H → Copy s)
    (hπ : LeafFinitary H π) (n : Nat) :
    ∃ k, ∀ F G : MMap H, AgreesBelow H F G k →
      ∀ i < n, (π F).val i = (π G).val i := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := hπ n
    refine ⟨max k l,?_⟩
    intro F G h i hi
    by_cases he : i = n
    · subst i
      exact hl F G (fun x hx => h x (lt_of_lt_of_le hx (le_max_right _ _)))
    · exact hk F G (fun x hx => h x (lt_of_lt_of_le hx (le_max_left _ _))) i (by omega)

/-- The finite determination of full leaf/prefix approximations
uses only the corresponding finite determination of individual
leaves, and the proved hereditary type-completeness. -/
theorem finite_approx_dependence (P : DiaryBase s) (π : MMap H → Copy s)
    (hπ : LeafFinitary H π) (n : Nat) :
    ∃ k, ∀ F G : MMap H, AgreesBelow H F G k →
      approx n (π F) = approx n (π G) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨0,?_⟩
    intro F G _
    apply Subtype.ext
    simp [approx,leafApprox]
  · obtain ⟨m,_,hm⟩ := leafApprox_finiteDetermination s n
    obtain ⟨k,hk⟩ := finite_leaf_dependence H π hπ m
    refine ⟨k,?_⟩
    intro F G hagree
    apply Subtype.ext
    apply hm (π F).val (π G).val
      (copy_preservesPrec P.compatible (π F)) (copy_preservesPrec P.compatible (π G))
    · exact completeCut_of_typeComplete (π F).property.1
        (copy_extensionProperty P.strictLength P.compatible P.extension (π F))
        n (copy_cut P (π F) n)
    · exact completeCut_of_typeComplete (π G).property.1
        (copy_extensionProperty P.strictLength P.compatible P.extension (π G))
        n (copy_cut P (π G) n)
    · exact hk F G hagree

/-- The exact rooted-transfer interface needed for finite colorings.
The cone condition is on all reductions with the specified smaller
stem, not just on the images of some chosen embeddings. -/
structure ConcreteTransfer {n d : Nat} (a : (Sys X₀).Approx n) (B : Copy s) where
  map : MMap H → Copy s
  maps_to : ∀ F, map F ∈ (Sys X₀).neighborhood a B
  finite_leaves : LeafFinitary H map
  covers : ∀ F : MMap H, ∃ Z ∈ (Sys X₀).levelNeighborhood d B,
    ((Sys X₀).neighborhood a Z).Nonempty ∧
      (Sys X₀).neighborhood a Z ⊆
        Set.range (fun G : MMap H => map (MMap.comp H F G))

/-- Finite coloring of arbitrary later approximations, in the form
used by the manuscript's rooted Silver theorem. -/
theorem finite_colouring_of_transfer {n d m : Nat}
    {a : (Sys X₀).Approx n} {B : Copy s}
    (P : DiaryBase s) (tr : ConcreteTransfer X₀ H (d := d) a B)
    {κ : Type*} [Fintype κ] (colour : (Sys X₀).Approx m → κ) :
    ∃ Z ∈ (Sys X₀).levelNeighborhood d B,
      ((Sys X₀).neighborhood a Z).Nonempty ∧
      ∀ X ∈ (Sys X₀).neighborhood a Z, ∀ Y ∈ (Sys X₀).neighborhood a Z,
        colour (approx m X) = colour (approx m Y) := by
  obtain ⟨k,hk⟩ := finite_approx_dependence H P tr.map tr.finite_leaves m
  exact rootedFiniteTransfer H tr.map (approx m)
    ((Sys X₀).levelNeighborhood d B) ((Sys X₀).neighborhood a) tr.covers k hk colour

/-- A.4 for the actual approximation system, given a concrete
rooted transfer at the prescribed depth. -/
theorem pigeonhole_of_transfer {n d : Nat} {a : (Sys X₀).Approx n}
    {B : Copy s} (P : DiaryBase s) (tr : ConcreteTransfer X₀ H (d := d) a B)
    (O : Set ((Sys X₀).Approx (n+1))) :
    ∃ Z, Z ∈ (Sys X₀).levelNeighborhood d B ∧
      ((Sys X₀).oneStepApproximations a Z ⊆ O ∨
        Disjoint ((Sys X₀).oneStepApproximations a Z) O) := by
  classical
  let c (b : (Sys X₀).Approx (n+1)) : Bool := decide (b ∈ O)
  obtain ⟨Z,hZ,hne,hmono⟩ := finite_colouring_of_transfer X₀ H P tr c
  obtain ⟨Q,hQ⟩ := hne
  refine ⟨Z,hZ,?_⟩
  by_cases h : approx (n+1) Q ∈ O
  · left
    rintro b ⟨X,hX,hb⟩
    have he := hmono X hX Q hQ
    change c (approx (n+1) X) = c (approx (n+1) Q) at he
    change approx (n+1) X = b at hb
    rw [hb] at he
    by_contra hn
    simp [c,hn] at he
    exact he h
  · right
    apply Set.disjoint_left.mpr
    rintro b ⟨X,hX,hb⟩ hbO
    have he := hmono X hX Q hQ
    change c (approx (n+1) X) = c (approx (n+1) Q) at he
    change approx (n+1) X = b at hb
    rw [hb] at he
    simp [c,hbO] at he
    exact h he

end PosetDiariesFatTrees.CopySpace
