import PosetDiariesFatTrees.CopyTopology
import PosetDiariesFatTrees.CopyAmalgamationAxioms
import PosetDiariesFatTrees.UnrootedRamsey

/-! The enumeration in the concrete approximation system is not
additional structure: it is uniquely determined by the set of
leaves. The two topologies in the finite-witness observation agree
under the corresponding bijection with shape-preserving maps. -/
namespace PosetDiariesFatTrees.CopySpace

open CodedPoset UnrootedRamsey

variable {s : Nat → Word}

def SetCopies (s : Nat → Word) :=
  {Y : Set Word // Y ⊆ Set.range s ∧ shapeType Y = Set.range s}

def toSetCopy (X : Copy s) : SetCopies s :=
  ⟨Set.range X.val,X.property.2.1,copy_shapeType X⟩

noncomputable def setCopyEquiv (hs : StrictMono (fun i => (s i).length)) :
    Copy s ≃ SetCopies s :=
  Equiv.ofBijective toSetCopy
    ⟨fun _ _ h => copy_range_injective (congrArg (fun Y : SetCopies s => Y.val) h),
      fun Y => by
        obtain ⟨X,hX⟩ := exists_copy_of_shapeType hs Y.val Y.property.1 Y.property.2
        exact ⟨X,Subtype.ext hX⟩⟩

theorem setCopyEquiv_reduction (hs : StrictMono (fun i => (s i).length))
    (X Y : Copy s) :
    reduction X Y ↔ (setCopyEquiv hs X).val ⊆ (setCopyEquiv hs Y).val :=
  Iff.rfl

noncomputable def baseIndex (P : DiaryBase s) : Nat ≃ Set.range s :=
  Equiv.ofInjective s (fun _ _ h => P.strictLength.injective (congrArg List.length h))

noncomputable def copyToShape (P : DiaryBase s) (X : Copy s) :
    ShapeInto (Set.range s) (Set.range s) := by
  let e := baseIndex P
  let f (u : Set.range s) := X.val (e.symm u)
  have hr : Set.range f = Set.range X.val := by
    ext w
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨e.symm u,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e i,by change X.val (e.symm (e i)) = X.val i; rw [Equiv.symm_apply_apply]⟩
  refine ⟨f,?_,fun u => X.property.2.1 ⟨e.symm u,rfl⟩⟩
  intro u
  change shape (Set.range f) (f u) = shape (Set.range s) u.val
  rw [hr,fixed_of_diary P.compatible P.diary u.val u.property]
  have h := X.property.2.2 (e.symm u)
  have he : s (e.symm u) = u.val :=
    congrArg (fun v : Set.range s => v.val) (e.apply_symm_apply u)
  exact h.trans he

noncomputable def shapeToCopy (P : DiaryBase s)
    (f : ShapeInto (Set.range s) (Set.range s)) : Copy s := by
  let e := baseIndex P
  let y (i : Nat) := f.val (e i)
  have hr : Set.range y = Set.range f.val := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨e.symm u,by change f.val (e (e.symm u)) = f.val u; rw [Equiv.apply_symm_apply]⟩
  refine ⟨y,?_,?_,?_⟩
  · intro i j hij
    exact (f.property.1.length_lt_iff (e i) (e j)).mpr (P.strictLength hij)
  · rw [hr]
    exact range_subset f
  · intro i
    rw [hr]
    exact (f.property.1 (e i)).trans (fixed_of_diary P.compatible P.diary _ (e i).property)

theorem copyToShape_apply (P : DiaryBase s) (X : Copy s) (i : Nat) :
    (copyToShape P X).val (baseIndex P i) = X.val i := by
  change X.val ((baseIndex P).symm (baseIndex P i)) = _
  rw [Equiv.symm_apply_apply]

theorem shapeToCopy_apply (P : DiaryBase s)
    (f : ShapeInto (Set.range s) (Set.range s)) (i : Nat) :
    (shapeToCopy P f).val i = f.val (baseIndex P i) := rfl

noncomputable def shapeCopyEquiv (P : DiaryBase s) :
    Copy s ≃ ShapeInto (Set.range s) (Set.range s) where
  toFun := copyToShape P
  invFun := shapeToCopy P
  left_inv X := by
    apply Subtype.ext
    funext i
    rw [shapeToCopy_apply,copyToShape_apply]
  right_inv f := by
    apply Subtype.ext
    funext u
    obtain ⟨i,rfl⟩ := (baseIndex P).surjective u
    rw [copyToShape_apply,shapeToCopy_apply]

/-- Uniform finite determination for the concrete copies, without
introducing a monoid parameter. -/
theorem copy_approx_finiteDetermination (P : DiaryBase s) (n : Nat) :
    ∃ k, n ≤ k ∧ ∀ X Y : Copy s,
      (∀ i < k, X.val i = Y.val i) → approx n X = approx n Y := by
  obtain ⟨k,hk,hm⟩ := leafApprox_finiteDetermination s n
  refine ⟨k,hk,?_⟩
  intro X Y he
  apply Subtype.ext
  exact hm X.val Y.val (copy_preservesPrec P.compatible X)
    (copy_preservesPrec P.compatible Y)
    (completeCut_of_typeComplete X.property.1
      (copy_extensionProperty P.strictLength P.compatible P.extension X) n (copy_cut P X n))
    (completeCut_of_typeComplete Y.property.1
      (copy_extensionProperty P.strictLength P.compatible P.extension Y) n (copy_cut P Y n)) he

theorem shapeCopyEquiv_continuous (P : DiaryBase s) :
    @Continuous (Copy s) (ShapeInto (Set.range s) (Set.range s))
      (approximationTopology (s := s)) (shapeTopology (Set.range s) (Set.range s))
      (copyToShape P) := by
  letI : TopologicalSpace (Copy s) := approximationTopology (s := s)
  letI : TopologicalSpace (ShapeInto (Set.range s) (Set.range s)) :=
    shapeTopology (Set.range s) (Set.range s)
  letI : TopologicalSpace Word := ⊥
  letI : DiscreteTopology Word := ⟨rfl⟩
  letI : (n : Nat) → TopologicalSpace (Approx s n) := fun _ => ⊥
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro u
  obtain ⟨i,rfl⟩ := (baseIndex P).surjective u
  have hprod : @Continuous (Copy s) ((n : Nat) → Approx s n)
      (approximationTopology (s := s))
      (@Pi.topologicalSpace Nat (fun n => Approx s n) (fun _ => ⊥))
      (fun X n => approx n X) := continuous_induced_dom
  have hcoord : Continuous (fun p : (n : Nat) → Approx s n => p (i+1)) :=
    continuous_apply (i+1)
  have hcont : Continuous (fun X : Copy s => approx (i+1) X) :=
    hcoord.comp hprod
  classical
  have h (a : Approx s (i+1)) : ∃ X : Copy s, approx (i+1) X = a := by
    obtain ⟨X,hX⟩ := a.property
    exact ⟨X,Subtype.ext hX⟩
  let g (a : Approx s (i+1)) : Word := (Classical.choose (h a)).val i
  letI : DiscreteTopology (Approx s (i+1)) := ⟨rfl⟩
  have hg : Continuous g := continuous_of_discreteTopology
  have he : (fun X : Copy s => (copyToShape P X).val (baseIndex P i)) =
      fun X => g (approx (i+1) X) := by
    funext X
    rw [copyToShape_apply]
    symm
    have hh : leafApprox (Classical.choose (h (approx (i+1) X))).val (i+1) =
        leafApprox X.val (i+1) :=
      congrArg (fun a : Approx s (i+1) => a.val)
        (Classical.choose_spec (h (approx (i+1) X)))
    exact leafApprox_eq_values (Classical.choose (h (approx (i+1) X))).property.1
      X.property.1 hh i (Nat.lt_succ_self _)
  change Continuous (fun X : Copy s => (copyToShape P X).val (baseIndex P i))
  rw [he]
  exact hg.comp hcont

theorem shapeCopyEquiv_symm_continuous (P : DiaryBase s) :
    @Continuous (ShapeInto (Set.range s) (Set.range s)) (Copy s)
      (shapeTopology (Set.range s) (Set.range s)) (approximationTopology (s := s))
      (shapeToCopy P) := by
  letI : TopologicalSpace (ShapeInto (Set.range s) (Set.range s)) :=
    shapeTopology (Set.range s) (Set.range s)
  letI : TopologicalSpace (Copy s) := approximationTopology (s := s)
  letI : TopologicalSpace Word := ⊥
  letI : DiscreteTopology Word := ⟨rfl⟩
  letI : (n : Nat) → TopologicalSpace (Approx s n) := fun _ => ⊥
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  obtain ⟨k,_,hk⟩ := copy_approx_finiteDetermination P n
  rw [continuous_def]
  intro O hO
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  let U (i : Fin k) : Set (ShapeInto (Set.range s) (Set.range s)) :=
    {g | g.val (baseIndex P i.val) = f.val (baseIndex P i.val)}
  have hU (i : Fin k) : IsOpen (U i) := by
    have hc : Continuous (fun g : ShapeInto (Set.range s) (Set.range s) =>
        g.val (baseIndex P i.val)) :=
      (continuous_apply (baseIndex P i.val)).comp continuous_induced_dom
    exact (isOpen_discrete (s := {f.val (baseIndex P i.val)})).preimage hc
  have hV : IsOpen (⋂ i, U i) := isOpen_iInter_of_finite hU
  have hmem : f ∈ ⋂ i, U i := Set.mem_iInter.mpr (fun _ => rfl)
  apply Filter.mem_of_superset (hV.mem_nhds hmem)
  intro g hg
  change approx n (shapeToCopy P g) ∈ O
  have he := hk (shapeToCopy P g) (shapeToCopy P f) (fun i hi => by
    rw [shapeToCopy_apply,shapeToCopy_apply]
    exact Set.mem_iInter.mp hg ⟨i,hi⟩)
  rw [he]
  exact hf

/-- This is the homeomorphism of the manuscript's finite-leaf
witness observation, with the copy represented by its enumeration. -/
noncomputable def shapeCopyHomeomorph (P : DiaryBase s) :
    @Homeomorph (Copy s) (ShapeInto (Set.range s) (Set.range s))
      (approximationTopology (s := s)) (shapeTopology (Set.range s) (Set.range s)) := by
  letI : TopologicalSpace (Copy s) := approximationTopology (s := s)
  letI : TopologicalSpace (ShapeInto (Set.range s) (Set.range s)) :=
    shapeTopology (Set.range s) (Set.range s)
  exact { toEquiv := shapeCopyEquiv P
          continuous_toFun := shapeCopyEquiv_continuous P
          continuous_invFun := shapeCopyEquiv_symm_continuous P }

end PosetDiariesFatTrees.CopySpace
