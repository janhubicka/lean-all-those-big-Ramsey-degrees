import PosetDiariesFatTrees.InsertionConstruction

/-! Extend a partial assignment of rooted words using prescribed copied
levels and the inequalities on the inserted letters of leaf images.
The inequalities force agreement on common source prefixes, so no
separate coherence hypothesis on the inserted functions is needed. -/
namespace PosetDiariesFatTrees.RootedWord

variable {A : Set Word} [Finite A] [Nonempty A]

structure PartialInsertion (S : Set (RootedWord A)) (g : S → RootedWord A) where
  height : Nat → Nat
  strict : StrictMono height
  roots : ∀ x : S, (g x).root = x.val.root
  lengths : ∀ x : S, (g x).tail.length = height x.val.tail.length
  copied : ∀ (x : S) (i : Nat), i < x.val.tail.length →
    letterAt (g x).tail (height i) = letterAt x.val.tail i
  gap : ∀ r j, j < height r → (∀ i < r, height i < j) →
    ∀ x y : S, r ≤ x.val.tail.length → r ≤ y.val.tail.length →
      (letterAt (g y).tail j).val ≤
        (letterAt (g x).tail j).val +
          wordDelta (cut x.val r).absolute (cut y.val r).absolute

namespace PartialInsertion

variable {S : Set (RootedWord A)} {g : S → RootedWord A} (P : PartialInsertion S g)

theorem exists_gap_extension {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (r j : Nat) (hj : j < P.height r) (hp : ∀ i < r, P.height i < j) :
    ∃ E : RootedWord A → Letter,
      (∀ x y : RootedWord A, x.tail.length = r → y.tail.length = r →
        (E y).val ≤ (E x).val + wordDelta x.absolute y.absolute) ∧
      ∀ x : S, r ≤ x.val.tail.length →
        E (cut x.val r) = letterAt (g x).tail j := by
  classical
  let B : Set (AtLevel A r) :=
    {z | ∃ x : S, r ≤ x.val.tail.length ∧ cut x.val r = z.val}
  let pick (z : B) : S := Classical.choose z.property
  have hpick (z : B) : r ≤ (pick z).val.tail.length ∧
      cut (pick z).val r = z.val.val := Classical.choose_spec z.property
  let e : B → Letter := fun z => letterAt (g (pick z)).tail j
  have he : Nonexpansive (levelDist (A := A) (m := r)) e := by
    intro x y
    have h := P.gap r j hj hp (pick x) (pick y) (hpick x).1 (hpick y).1
    rw [(hpick x).2,(hpick y).2] at h
    exact h
  let E : RootedWord A → Letter :=
    fun x => if hx : x.tail.length = r then extend levelDist e ⟨x,hx⟩ else 1
  refine ⟨E,?_,?_⟩
  · intro x y hx hy
    have h := extensionNat_nonexpansive levelDist e (levelDist_triangle hl)
      ⟨x,hx⟩ ⟨y,hy⟩
    simpa only [E,dif_pos hx,dif_pos hy,levelDist,extend] using h
  · intro x hx
    let z : AtLevel A r := ⟨cut x.val r,cut_length _ hx⟩
    let v : B := ⟨z,⟨x,hx,rfl⟩⟩
    have hsame : cut (pick v).val r = cut x.val r := (hpick v).2
    have h1 := P.gap r j hj hp (pick v) x (hpick v).1 hx
    have h2 := P.gap r j hj hp x (pick v) hx (hpick v).1
    rw [hsame,wordDelta_self] at h1 h2
    have hlabel : e v = letterAt (g x).tail j := by
      apply Fin.ext
      change (letterAt (g (pick v)).tail j).val = (letterAt (g x).tail j).val
      omega
    have hagree : extend levelDist e z = e v := by
      apply Fin.ext
      exact extensionNat_agrees levelDist e levelDist_self he v
    change (if hz : (cut x.val r).tail.length = r
      then extend levelDist e ⟨cut x.val r,hz⟩ else 1) = _
    rw [dif_pos (cut_length _ hx)]
    exact hagree.trans hlabel

noncomputable def scheme {l : Nat} (hl : ∀ a ∈ A, a.length = l) :
    InsertionScheme A where
  height := P.height
  strict := P.strict
  label := fun r j => if h : j < P.height r ∧ (∀ i < r, P.height i < j)
    then Classical.choose (P.exists_gap_extension hl r j h.1 h.2)
    else fun _ => 1
  nonexpansive := by
    intro r j hj hp
    rw [dif_pos ⟨hj,hp⟩]
    exact (Classical.choose_spec (P.exists_gap_extension hl r j hj hp)).1

theorem scheme_label_agrees {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    {r j : Nat} (hj : j < P.height r) (hp : ∀ i < r, P.height i < j)
    (x : S) (hx : r ≤ x.val.tail.length) :
    (P.scheme hl).label r j (cut x.val r) = letterAt (g x).tail j := by
  change (if h : j < P.height r ∧ (∀ i < r, P.height i < j)
    then Classical.choose (P.exists_gap_extension hl r j h.1 h.2)
    else fun _ => 1) (cut x.val r) = _
  rw [dif_pos ⟨hj,hp⟩]
  exact (Classical.choose_spec (P.exists_gap_extension hl r j hj hp)).2 x hx

/-- A complete ambient lifting theorem for partial insertion data.
The remaining diary-specific step is to derive these data from equality
of relative embedding types. -/
include P in
theorem exists_isometric_extension {l : Nat} (hl : ∀ a ∈ A, a.length = l) :
    ∃ F : AmbientShape (A := A), F ∈ isometricMaps (A := A) ∧
      ∀ x : S, F x.val = g x := by
  let D := P.scheme hl
  refine ⟨D.toShapeMap,D.toShapeMap_mem hl,?_⟩
  intro x
  change D.build x.val = g x
  apply RootedWord.ext
  · exact (P.roots x).symm
  · have hlen : (D.build x.val).tail.length = (g x).tail.length :=
      (D.build_length x.val).trans (P.lengths x).symm
    apply List.ext_getElem hlen
    intro j hj hj'
    have hlt : j < D.height x.val.tail.length := by
      rwa [D.build_length] at hj
    let r := D.first j
    have hr : j ≤ D.height r := D.first_spec j
    have hrx : r ≤ x.val.tail.length := D.first_le hlt.le
    have hp : ∀ i < r, D.height i < j := fun i hi => D.before_first j hi
    rw [← letterAt_get (D.build x.val).tail j hj,← letterAt_get (g x).tail j hj']
    rcases hr.eq_or_lt with he | he
    · have hrc : r < x.val.tail.length := by
        by_contra! hn
        have h := congrArg D.height (show r = x.val.tail.length by omega)
        omega
      rw [he,D.build_copy x.val hrc]
      exact (P.copied x r hrc).symm
    · rw [D.build_gap x.val hrx he hp]
      exact P.scheme_label_agrees hl he hp x hrx

end PartialInsertion
end PosetDiariesFatTrees.RootedWord
