import PosetDiariesFatTrees.AllTypeExtension
import PosetDiariesFatTrees.TypeTransfer
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! A countable generic poset as an increasing union of finite
labelled orders. At each stage add every one-point type over the
whole stage. The labels of all old points are kept. The wrapper
Label is important: its order is not the numerical order on Fin. -/
namespace PosetDiariesFatTrees.GenericPoset

open OneType

structure Label (n : Nat) where
  val : Nat
  isLt : val < n

namespace Label

theorem val_injective (n : Nat) : Function.Injective (val (n := n)) := by
  intro a b he
  cases a
  cases b
  cases he
  rfl

def equivFin (n : Nat) : Label n ≃ Fin n where
  toFun a := ⟨a.val,a.isLt⟩
  invFun a := ⟨a.val,a.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : Nat) : Finite (Label n) :=
  Finite.of_injective (equivFin n) (equivFin n).injective

def widen {n m : Nat} (h : n ≤ m) (x : Label n) : Label m :=
  ⟨x.val,x.isLt.trans_le h⟩

end Label

structure Stage where
  size : Nat
  order : PartialOrder (Label size)

def initial : Stage := ⟨0,PartialOrder.lift Label.val (Label.val_injective 0)⟩

abbrev Types (S : Stage) := @OneType (Label S.size) S.order

noncomputable def newCount (S : Stage) : Nat := Nat.card (Types S)

theorem newCount_pos (S : Stage) : 0 < newCount S := by
  letI : PartialOrder (Label S.size) := S.order
  letI : Nonempty (OneType (Label S.size)) := ⟨{
    lower := ∅
    upper := ∅
    lower_closed := by simp
    upper_closed := by simp
    cross := by simp }⟩
  exact Nat.card_pos

noncomputable def stepEquiv (S : Stage) :
    Label S.size ⊕ Types S ≃ Label (S.size+newCount S) :=
  ((Equiv.sumCongr (Label.equivFin S.size)
    (Nat.equivFinOfCardPos (ne_of_gt (newCount_pos S)))).trans
      finSumFinEquiv).trans (Label.equivFin _).symm

noncomputable def next (S : Stage) : Stage := by
  letI : PartialOrder (Label S.size) := S.order
  letI : PartialOrder (Label S.size ⊕ Types S) := allExtensionOrder
  exact ⟨S.size+newCount S,
    PartialOrder.lift (stepEquiv S).symm (stepEquiv S).symm.injective⟩

theorem next_size (S : Stage) : (next S).size = S.size+newCount S := rfl

theorem size_lt_next (S : Stage) : S.size < (next S).size := by
  rw [next_size]
  have h := newCount_pos S
  omega

theorem stepEquiv_old (S : Stage) (a : Label S.size) :
    stepEquiv S (.inl a) = Label.widen (size_lt_next S).le a := by
  apply Label.val_injective
  rfl

def stageLE (S : Stage) (a b : Label S.size) : Prop :=
  @LE.le _ S.order.toPreorder.toLE a b

theorem next_le_old (S : Stage) (a b : Label S.size) :
    stageLE (next S) (Label.widen (size_lt_next S).le a)
      (Label.widen (size_lt_next S).le b) ↔ stageLE S a b := by
  have ha : (stepEquiv S).symm (Label.widen (size_lt_next S).le a) = Sum.inl a := by
    exact (Equiv.symm_apply_eq (stepEquiv S)).mpr (stepEquiv_old S a).symm
  have hb : (stepEquiv S).symm (Label.widen (size_lt_next S).le b) = Sum.inl b := by
    exact (Equiv.symm_apply_eq (stepEquiv S)).mpr (stepEquiv_old S b).symm
  change @allExtensionLE _ S.order
    ((stepEquiv S).symm (Label.widen (size_lt_next S).le a))
    ((stepEquiv S).symm (Label.widen (size_lt_next S).le b)) ↔ _
  rw [ha,hb]
  rfl

noncomputable def stage : Nat → Stage
  | 0 => initial
  | n+1 => next (stage n)

theorem stage_size_strict : StrictMono (fun n => (stage n).size) :=
  strictMono_nat_of_lt_succ (fun n => size_lt_next (stage n))

theorem stage_size_ge (n : Nat) : n ≤ (stage n).size := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (stage_size_strict (Nat.lt_succ_self n)))

theorem stage_le_iff {n m : Nat} (h : n ≤ m) (a b : Label (stage n).size) :
    stageLE (stage m) (Label.widen (stage_size_strict.monotone h) a)
      (Label.widen (stage_size_strict.monotone h) b) ↔
        stageLE (stage n) a b := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    let A := Label.widen (stage_size_strict.monotone h) a
    let B := Label.widen (stage_size_strict.monotone h) b
    exact (next_le_old (stage m) A B).trans ih

/-- Natural labels with a different order from Nat. -/
structure Point where
  val : Nat
  deriving DecidableEq

theorem point_val_injective : Function.Injective Point.val := by
  intro a b h
  cases a
  cases b
  cases h
  rfl

instance : Countable Point := ⟨⟨Point.val,point_val_injective⟩⟩

def enumeration : Nat ≃ Point where
  toFun i := ⟨i⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def atStage (n : Nat) (x : Point) (hx : x.val < (stage n).size) :
    Label (stage n).size := ⟨x.val,hx⟩

def comparisonStage (x y : Point) : Nat := max x.val y.val+1

theorem left_fits (x y : Point) : x.val < (stage (comparisonStage x y)).size := by
  exact lt_of_lt_of_le (by unfold comparisonStage; omega) (stage_size_ge _)

theorem right_fits (x y : Point) : y.val < (stage (comparisonStage x y)).size := by
  exact lt_of_lt_of_le (by unfold comparisonStage; omega) (stage_size_ge _)

noncomputable def limitLE (x y : Point) : Prop :=
  stageLE (stage (comparisonStage x y))
    (atStage _ x (left_fits x y)) (atStage _ y (right_fits x y))

theorem limitLE_at (x y : Point) (n : Nat)
    (hx : x.val < (stage n).size) (hy : y.val < (stage n).size) :
    limitLE x y ↔ stageLE (stage n) (atStage n x hx) (atStage n y hy) := by
  let k := max (comparisonStage x y) n
  have h₁ := stage_le_iff (le_max_left (comparisonStage x y) n)
    (atStage _ x (left_fits x y)) (atStage _ y (right_fits x y))
  have h₂ := stage_le_iff (le_max_right (comparisonStage x y) n)
    (atStage n x hx) (atStage n y hy)
  exact h₁.symm.trans h₂

noncomputable instance : PartialOrder Point where
  le := limitLE
  lt x y := limitLE x y ∧ ¬ limitLE y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := by
    let n := x.val+1
    have hx : x.val < (stage n).size := lt_of_lt_of_le (by omega) (stage_size_ge _)
    exact (limitLE_at x x n hx hx).mpr (@Preorder.le_refl _ (stage n).order.toPreorder _)
  le_trans x y z hxy hyz := by
    let n := max x.val (max y.val z.val)+1
    have hx : x.val < (stage n).size := lt_of_lt_of_le (by dsimp [n]; omega) (stage_size_ge _)
    have hy : y.val < (stage n).size := lt_of_lt_of_le (by dsimp [n]; omega) (stage_size_ge _)
    have hz : z.val < (stage n).size := lt_of_lt_of_le (by dsimp [n]; omega) (stage_size_ge _)
    exact (limitLE_at x z n hx hz).mpr
      (@Preorder.le_trans _ (stage n).order.toPreorder _ _ _
        ((limitLE_at x y n hx hy).mp hxy) ((limitLE_at y z n hy hz).mp hyz))
  le_antisymm x y hxy hyx := by
    let n := comparisonStage x y
    have hx := left_fits x y
    have hy := right_fits x y
    have he := @PartialOrder.le_antisymm _ (stage n).order
      (atStage n x hx) (atStage n y hy)
      ((limitLE_at x y n hx hy).mp hxy) ((limitLE_at y x n hy hx).mp hyx)
    exact point_val_injective (congrArg Label.val he)

noncomputable def stageEmbedding (n : Nat) :
    @OrderEmbedding (Label (stage n).size) Point (stage n).order.toPreorder.toLE inferInstance :=
  ⟨⟨fun a => ⟨a.val⟩,fun a b h =>
    Label.val_injective _ (congrArg Point.val h)⟩,
    fun {a b} => limitLE_at ⟨a.val⟩ ⟨b.val⟩ n a.isLt b.isLt⟩

/-- Every finite subset lies inside one finite stage. -/
theorem finite_fits (W : Set Point) (hW : W.Finite) :
    ∃ n, ∀ w ∈ W, w.val < (stage n).size := by
  classical
  let B := (hW.image Point.val).toFinset
  let n := B.sup id+1
  refine ⟨n,?_⟩
  intro w hw
  have hm : w.val ∈ B := (hW.image Point.val).mem_toFinset.mpr ⟨w,hw,rfl⟩
  have h : w.val ≤ B.sup id := Finset.le_sup (f := id) hm
  exact lt_of_lt_of_le (by dsimp [n]; omega) (stage_size_ge n)

/-- The direct union has the one-point extension property, proved
using the type-extension lemma rather than any existence axiom
for a Fraïssé limit. -/
theorem extensionProperty : OnePointExtensionProperty Point := by
  intro W hW t
  obtain ⟨n,hn⟩ := finite_fits W hW
  let S := stage n
  letI : PartialOrder (Label S.size) := S.order
  let g : W ↪o Label S.size :=
    ⟨⟨fun w => atStage n w.val (hn w.val w.property),
      fun a b he => Subtype.ext (point_val_injective (congrArg Label.val he))⟩,
      fun {a b} => (limitLE_at a.val b.val n (hn a.val a.property)
        (hn b.val b.property)).symm⟩
  let T := imageType t g
  obtain ⟨z,hfresh,hrel⟩ := allExtension_realizes_subtype T
  let b := stepEquiv S z
  let y : Point := ⟨b.val⟩
  refine ⟨y,?_,?_⟩
  · intro hy
    let a := atStage n y (hn y hy)
    have h : stepEquiv S (.inl a) = b := by
      apply Label.val_injective
      rw [stepEquiv_old]
      rfl
    exact hfresh a ((stepEquiv S).injective h).symm
  · intro w
    let a := g w
    let v : Set.range g := ⟨a,⟨w,rfl⟩⟩
    have hle (p q : Label S.size ⊕ Types S) :
        limitLE ⟨(stepEquiv S p).val⟩ ⟨(stepEquiv S q).val⟩ ↔
          @LE.le _ (@allExtensionOrder _ S.order).toPreorder.toLE p q := by
      have hh := limitLE_at ⟨(stepEquiv S p).val⟩ ⟨(stepEquiv S q).val⟩ (n+1)
        (stepEquiv S p).isLt (stepEquiv S q).isLt
      change limitLE _ _ ↔ @LE.le _ (@allExtensionOrder _ S.order).toPreorder.toLE
        ((stepEquiv S).symm (stepEquiv S p)) ((stepEquiv S).symm (stepEquiv S q)) at hh
      rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hh
    have hold : (⟨(stepEquiv S (.inl a)).val⟩ : Point) = w.val := by
      rw [stepEquiv_old]
      rfl
    have hl₁ := hle (.inl a) z
    have hl₂ := hle z (.inl a)
    rw [hold] at hl₁ hl₂
    change (w.val ≤ y ↔ _) at hl₁
    change (y ≤ w.val ↔ _) at hl₂
    have h₁ : @LT.lt _ (@allExtensionOrder _ S.order).toPreorder.toLT (.inl a) z ↔ w.val < y := by
      change (_ ∧ ¬ _) ↔ (_ ∧ ¬ _)
      exact (and_congr hl₁ hl₂.not).symm
    have h₂ : @LT.lt _ (@allExtensionOrder _ S.order).toPreorder.toLT z (.inl a) ↔ y < w.val := by
      change (_ ∧ ¬ _) ↔ (_ ∧ ¬ _)
      exact (and_congr hl₂ hl₁.not).symm
    exact ⟨(imageType_lower t g w).symm.trans ((hrel v).1.trans h₁),
      (imageType_upper t g w).symm.trans ((hrel v).2.trans h₂)⟩

end PosetDiariesFatTrees.GenericPoset
