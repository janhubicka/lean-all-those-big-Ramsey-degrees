import PosetDiariesFatTrees.PrefixSplicing
import PosetDiariesFatTrees.RootedAmalgamation

/-! Turn the rooted synchronisation theorem into a word-valued
replacement map. Retain the precise rootwise containment of the
original map; this is the additional ingredient needed by A.3(2). -/
namespace PosetDiariesFatTrees.CodedPoset

open RootedWord
open scoped PosetDiariesFatTrees.CodedOrder

structure RootedReplacement (A : Set Word) (l : Nat) (Y : Set Word) where
  map : Word → Word
  mem_target : ∀ w ∈ coneWords A, map w ∈ Y
  long : ∀ w ∈ coneWords A, l < (map w).length
  root : ∀ w ∈ coneWords A, (map w).take l = w.take l
  compression : ∀ T : Set Word, T ⊆ coneWords A →
    PairwiseCompatible T → PrefixAntichain T →
    (∃ e : Nat → Option DiaryEvent, ∀ n, traceStep T n (e n)) →
    ∀ w ∈ T, relativeShape T l w = relativeShape (map '' T) l (map w)

noncomputable def onCones {A : Set Word} {l : Nat}
    (hl : ∀ a ∈ A, a.length = l) (J : RootedWord A → Word) (w : Word) : Word := by
  classical
  exact if h : w ∈ coneWords A then J ((rootedConeEquiv hl).symm ⟨w,h⟩) else w

theorem onCones_absolute {A : Set Word} {l : Nat}
    (hl : ∀ a ∈ A, a.length = l) (J : RootedWord A → Word) (x : RootedWord A) :
    onCones hl J x.absolute = J x := by
  classical
  have hx : x.absolute ∈ coneWords A := x.absolute_mem
  unfold onCones
  rw [dif_pos hx]
  have he : rootedConeEquiv hl x = ⟨x.absolute,hx⟩ := rfl
  rw [← he,Equiv.symm_apply_apply]

/-- Eliminate the cone subtype before rewriting a word-valued
identity. This avoids dependent casts of a membership proof. -/
theorem absolute_of_cone {A : Set Word} {w : Word} (hw : w ∈ coneWords A) :
    ∃ x : RootedWord A, x.absolute = w :=
  absolute_surjective (⟨w,hw⟩ : RootCone A)

theorem absolute_preimage_eq {A T : Set Word} (hT : T ⊆ coneWords A) :
    absolute '' {x : RootedWord A | x.absolute ∈ T} = T := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hw
    obtain ⟨x,hx⟩ := absolute_of_cone (hT hw)
    exact ⟨x,show x.absolute ∈ T by rw [hx]; exact hw,hx⟩

theorem onCones_image {A T : Set Word} {l : Nat}
    (hl : ∀ a ∈ A, a.length = l) (J : RootedWord A → Word)
    (hT : T ⊆ coneWords A) :
    J '' {x : RootedWord A | x.absolute ∈ T} = onCones hl J '' T := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.absolute,hx,onCones_absolute hl J x⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨x,hx⟩ := absolute_of_cone (hT hv)
    refine ⟨x,show x.absolute ∈ T by rw [hx]; exact hv,?_⟩
    rw [← hx,onCones_absolute hl J x]

theorem cone_take {A : Set Word} {l : Nat}
    (hl : ∀ a ∈ A, a.length = l) {a w : Word} (ha : a ∈ A) (hp : a <+: w) :
    w.take l = a := by
  have he := List.prefix_iff_eq_take.mp hp
  rw [hl a ha] at he
  exact he.symm

theorem cone_of_take_mem {A : Set Word} {l : Nat} {w : Word}
    (h : w.take l ∈ A) : w ∈ coneWords A :=
  ⟨w.take l,h,List.take_prefix _ _⟩

theorem long_of_cone {A : Set Word} {l : Nat}
    (hl : ∀ a ∈ A, a.length = l) {w : Word} (hw : w ∈ coneWords A) :
    l ≤ w.length := by
  obtain ⟨a,ha,hp⟩ := hw
  rw [← hl a ha]
  exact hp.length_le

/-- The word-valued version of rooted synchronisation, with an
arbitrary protected set of roots. The only external structural
premise is the literal subdiary theorem. -/
theorem exists_replacement {A Y X B : Set Word} {l : Nat}
    [Finite A] [Nonempty A]
    (hl : ∀ a ∈ A, a.length = l) (hBA : B ⊆ A)
    (hcY : PairwiseCompatible Y) (haY : PrefixAntichain Y)
    (hY : IsDiary (shapeType Y))
    (hsub : ∀ D : Set Word, PairwiseCompatible D → IsDiary D → ∀ E : Set Word, E ⊆ D → IsDiary (shapeType E))
    (f : RootedWord A → Word) (hf : Function.Injective f)
    (hfY : ∀ x, f x ∈ Y)
    (hprec : ∀ x y, wordPrec (f x) (f y) ↔ wordPrec x.absolute y.absolute)
    (hroot : ∀ x, x.root.val <+: f x)
    (hlong : ∀ x, l < (f x).length)
    (hprotect : ∀ x, x.root.val ∈ B → f x ∈ X) :
    ∃ R : RootedReplacement A l Y,
      ∀ w ∈ coneWords B, w ∈ coneWords A → R.map w ∈ X := by
  classical
  obtain ⟨J,hJ,hprecJ,hcontain,hcompress⟩ :=
    exists_rooted_compression hl Y hcY haY hY hsub f hf hfY hprec hroot
  have hJY (x : RootedWord A) : J x ∈ Y := by
    obtain ⟨y,_,he⟩ := hcontain x
    rw [he]
    exact hfY y
  have hJl (x : RootedWord A) : l < (J x).length := by
    obtain ⟨y,_,he⟩ := hcontain x
    rw [he]
    exact hlong y
  have hJr (x : RootedWord A) : x.root.val <+: J x := by
    obtain ⟨y,hy,he⟩ := hcontain x
    rw [he,← hy]
    exact hroot y
  let R : RootedReplacement A l Y :=
    { map := onCones hl J
      mem_target := by
        intro w hw
        obtain ⟨x,rfl⟩ := absolute_of_cone (hw)
        rw [onCones_absolute hl J x]
        exact hJY x
      long := by
        intro w hw
        obtain ⟨x,rfl⟩ := absolute_of_cone (hw)
        rw [onCones_absolute hl J x]
        exact hJl x
      root := by
        intro w hw
        obtain ⟨x,rfl⟩ := absolute_of_cone (hw)
        rw [onCones_absolute hl J x,
          cone_take hl x.root.property (hJr x),
          cone_take hl x.root.property (show x.root.val <+: x.absolute from List.prefix_append _ _)]
      compression := by
        intro T hT hc ha htrace w hw
        let S : Set (RootedWord A) := {x | x.absolute ∈ T}
        have hS : absolute '' S = T := absolute_preimage_eq hT
        have hI : J '' S = onCones hl J '' T := onCones_image hl J hT
        obtain ⟨e,he⟩ := htrace
        obtain ⟨x,hx⟩ := absolute_of_cone (hT hw)
        have hx' : x ∈ S := by
          change x.absolute ∈ T
          rwa [hx]
        have htrace' : ∃ e : Nat → Option DiaryEvent,
            ∀ i, traceStep (absolute '' S) (l+i) (e i) := by
          refine ⟨fun i => e (l+i),?_⟩
          intro i
          rw [hS]
          exact he _
        have h := hcompress S (by rwa [hS]) (by rwa [hS]) htrace' x hx'
        rw [hS,hI,← onCones_absolute hl J x,hx] at h
        exact h }
  refine ⟨R,?_⟩
  intro w hw hwA
  obtain ⟨x,hx⟩ := absolute_of_cone (hwA)
  have hb : x.root.val ∈ B := by
    obtain ⟨b,hb,hp⟩ := hw
    -- Both roots are at the cut, so they agree. The protected roots
    -- need not form the whole ambient level.
    have he : w.take l = b := cone_take hl (hBA hb) hp
    have he' : x.absolute.take l = x.root.val :=
      cone_take hl x.root.property (show x.root.val <+: x.absolute from List.prefix_append _ _)
    rw [hx,he] at he'
    exact he' ▸ hb
  change onCones hl J w ∈ X
  rw [← hx,onCones_absolute hl J x]
  obtain ⟨y,hy,he⟩ := hcontain x
  rw [he]
  exact hprotect y (hy.symm ▸ hb)

end PosetDiariesFatTrees.CodedPoset
