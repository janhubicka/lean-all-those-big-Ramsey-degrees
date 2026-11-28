import PosetDiariesFatTrees.MetricRelations
import PosetDiariesFatTrees.Shapes

/-! An intermediate image level is canonically isomorphic to its source
level. This is the whole-level version of the directed isometry, valid
at a skipped cut as well as at a copied cut. -/
namespace PosetDiariesFatTrees

def PairwiseCompatible (S : Set Word) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, lexLT u v → compatible u v

theorem compatible_prefix {u v U V : Word} (h : compatible U V)
    (hu : u <+: U) (hv : v <+: V) : compatible u v := by
  have hU := hu.length_le
  have hV := hv.length_le
  constructor
  · intro i hi hj
    rw [coord_prefix hu hi,coord_prefix hv hj]
    exact h.1 i (by omega) (by omega)
  · intro i hi hj h0 h2 j hju hjv
    rw [coord_prefix hu hi] at h0
    rw [coord_prefix hv hj] at h2
    rw [coord_prefix hu hju,coord_prefix hv hjv]
    exact h.2 i (by omega) (by omega) h0 h2 j (by omega) (by omega)

theorem compatible_level {S : Set Word} (h : PairwiseCompatible S) (n : Nat) :
    PairwiseCompatible (level S n) := by
  intro u hu v hv huv
  obtain ⟨⟨U,hU,hup⟩,hlenU⟩ := hu
  obtain ⟨⟨V,hV,hvp⟩,hlenV⟩ := hv
  exact compatible_prefix (h U hU V hV
    (lexLT_extend_prefix (hlenU.trans hlenV.symm) huv hup hvp)) hup hvp

namespace LevelIso

def refl (A : Set Word) : LevelIso A A :=
  ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

def symm {A B : Set Word} (e : LevelIso A B) : LevelIso B A where
  equiv := e.equiv.symm
  lex_iff := by
    intro u v
    simpa only [Equiv.apply_symm_apply] using
      (e.lex_iff (e.equiv.symm u) (e.equiv.symm v)).symm
  prec_iff := by
    intro u v
    simpa only [Equiv.apply_symm_apply] using
      (e.prec_iff (e.equiv.symm u) (e.equiv.symm v)).symm
  coord_iff := by
    intro u v
    simpa only [Equiv.apply_symm_apply] using
      (e.coord_iff (e.equiv.symm u) (e.equiv.symm v)).symm

def trans {A B C : Set Word} (e : LevelIso A B) (f : LevelIso B C) :
    LevelIso A C :=
  ⟨e.equiv.trans f.equiv,fun u v => (e.lex_iff u v).trans (f.lex_iff _ _),
    fun u v => (e.prec_iff u v).trans (f.prec_iff _ _),
    fun u v => (e.coord_iff u v).trans (f.coord_iff _ _)⟩

end LevelIso

namespace RootedWord

variable {A : Set Word} [Finite A] [Nonempty A]

def rootedLevel (S : Set (RootedWord A)) (r : Nat) : Set (RootedWord A) :=
  {x | x.tail.length = r ∧ ∃ y ∈ S, x ≤ y}

theorem cut_eq_at_level {x y : RootedWord A} (h : x ≤ y)
    {j : Nat} (hj : x.tail.length = j) : cut y j = x := by
  have he := cut_agrees_of_le h hj.ge
  rw [← he]
  apply RootedWord.ext
  · rfl
  · exact List.take_of_length_le hj.le

/-- Absolute words in a rooted prefix level are exactly the actual
prefix level of the corresponding leaf set. -/
noncomputable def absoluteLevelEquiv {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (S : Set (RootedWord A)) (r : Nat) :
    rootedLevel S r ≃ level (absolute '' S) (l+r) := by
  let f : rootedLevel S r → level (absolute '' S) (l+r) := fun x =>
    ⟨x.val.absolute, by
      obtain ⟨hx,y,hy,hxy⟩ := x.property
      exact ⟨⟨y.absolute,⟨y,hy,rfl⟩,(absolute_prefix hl _ _).mp hxy⟩,
        by rw [absolute_length hl,hx]⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    apply Subtype.ext
    exact absolute_injective hl (congrArg Subtype.val he)
  · intro w
    obtain ⟨⟨v,⟨y,hy,rfl⟩,hp⟩,hwl⟩ := w.property
    have hyl := hp.length_le
    rw [absolute_length hl,hwl] at hyl
    have hr : r ≤ y.tail.length := by omega
    let x := cut y r
    have hx : x.tail.length = r := cut_length y hr
    have hmem : x ∈ rootedLevel S r := ⟨hx,y,hy,cut_le y r⟩
    refine ⟨⟨x,hmem⟩,?_⟩
    apply Subtype.ext
    change x.absolute = w.val
    have hxp := (absolute_prefix hl x y).mp (cut_le y r)
    have hxe : x.absolute.length = w.val.length := by rw [absolute_length hl,hx,hwl]
    exact (List.prefix_of_prefix_length_le hxp hp hxe.le).eq_of_length hxe

theorem image_compatible {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    {S : Set (RootedWord A)} (hc : PairwiseCompatible (absolute '' S)) :
    PairwiseCompatible (absolute '' (F '' S)) := by
  intro u hu v hv huv
  obtain ⟨x',⟨x,hx,rfl⟩,rfl⟩ := hu
  obtain ⟨y',⟨y,hy,rfl⟩,rfl⟩ := hv
  apply (isometric_compatible_iff hl F hF x y).mpr
  exact hc x.absolute ⟨x,hx,rfl⟩ y.absolute ⟨y,hy,rfl⟩
    ((isometric_lex_iff hl F hF x y).mp huv)

noncomputable def cutLevelMap (F : AmbientShape (A := A))
    (S : Set (RootedWord A)) (r j : Nat) (hj : j ≤ imageHeight F r) :
    rootedLevel S r → rootedLevel (F '' S) j := fun x =>
  ⟨cut (F x.val) j, by
    obtain ⟨hx,y,hy,hxy⟩ := x.property
    have hFx := imageHeight_eq F x.val
    rw [hx] at hFx
    exact ⟨cut_length _ (by omega),F y,⟨y,hy,rfl⟩,
      (cut_le _ _).trans (F.map_le_of_le hxy)⟩⟩

theorem cutLevelMap_bijective {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (r j : Nat) (hj : j ≤ imageHeight F r)
    (hprior : ∀ i < r, imageHeight F i < j) :
    Function.Bijective (cutLevelMap F S r j hj) := by
  constructor
  · intro x y he
    have hx := x.property.1
    have hy := y.property.1
    have e : cut (F x.val) j = cut (F y.val) j := congrArg Subtype.val he
    have hd := image_cut_isometric hl F hF x.val y.val hx hy hj hprior
    have hd' := image_cut_isometric hl F hF y.val x.val hy hx hj hprior
    rw [e,wordDelta_self] at hd
    rw [e,wordDelta_self] at hd'
    apply Subtype.ext
    apply absolute_injective hl
    apply equal_of_zero_distances
    · rw [absolute_length hl,absolute_length hl,hx,hy]
    · exact hd.symm
    · exact hd'.symm
  · intro z
    obtain ⟨hz,w,⟨y,hy,rfl⟩,hzy⟩ := z.property
    have hlen := (le_iff.mp hzy).2.length_le
    rw [hz,← imageHeight_eq F y] at hlen
    have hry : r ≤ y.tail.length := by
      by_contra! h
      have h' := hprior y.tail.length h
      omega
    let x := cut y r
    have hx : x.tail.length = r := cut_length y hry
    refine ⟨⟨x,hx,y,hy,cut_le y r⟩,?_⟩
    apply Subtype.ext
    change cut (F x) j = z.val
    have hFx := imageHeight_eq F x
    rw [hx] at hFx
    rw [cut_agrees_of_le (F.map_le_of_le (cut_le y r)) (show j ≤ (F x).tail.length by omega)]
    exact cut_eq_at_level hzy hz

/-- At a cut containing every earlier copied coordinate, lex order is
unchanged. Distinct nodes remain distinct by the intermediate isometry. -/
theorem cut_lex_iff {l r j : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (x y : RootedWord A) (hx : x.tail.length = r) (hy : y.tail.length = r)
    (hj : j ≤ imageHeight F r) (hprior : ∀ i < r, imageHeight F i < j) :
    lexLT (cut (F x) j).absolute (cut (F y) j).absolute ↔
      lexLT x.absolute y.absolute := by
  have hFx := imageHeight_eq F x
  have hFy := imageHeight_eq F y
  rw [hx] at hFx
  rw [hy] at hFy
  have hlen : (cut (F x) j).absolute.length = (cut (F y) j).absolute.length := by
    rw [absolute_length hl,absolute_length hl,cut_length _ (by omega),
      cut_length _ (by omega)]
  have hp := (absolute_prefix hl (cut (F x) j) (F x)).mp (cut_le _ _)
  have hq := (absolute_prefix hl (cut (F y) j) (F y)).mp (cut_le _ _)
  constructor
  · intro h
    exact (isometric_lex_iff hl F hF x y).mp (lexLT_extend_prefix hlen h hp hq)
  · intro h
    have hne : (cut (F x) j).absolute ≠ (cut (F y) j).absolute := by
      intro e
      have hd := image_cut_isometric hl F hF x y hx hy hj hprior
      have hd' := image_cut_isometric hl F hF y x hy hx hj hprior
      rw [e,wordDelta_self] at hd hd'
      apply lexLT_ne h
      apply equal_of_zero_distances
      · rw [absolute_length hl,absolute_length hl,hx,hy]
      · exact hd.symm
      · exact hd'.symm
    exact lexLT_reflect_prefix hlen hne ((isometric_lex_iff hl F hF x y).mpr h) hp hq

/-- The actual level structures, not just the cardinalities, are
isomorphic at every intermediate cut. -/
noncomputable def cutLevelIso {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (r j : Nat) (hj : j ≤ imageHeight F r)
    (hprior : ∀ i < r, imageHeight F i < j) :
    LevelIso (level (absolute '' S) (l+r)) (level (absolute '' (F '' S)) (l+j)) := by
  classical
  let e0 := absoluteLevelEquiv hl S r
  let e1 := absoluteLevelEquiv hl (F '' S) j
  let e := Equiv.ofBijective (cutLevelMap F S r j hj)
    (cutLevelMap_bijective hl F hF S r j hj hprior)
  let E := (e0.symm.trans e).trans e1
  have hsrc (u : level (absolute '' S) (l+r)) :
      (e0.symm u).val.absolute = u.val :=
    congrArg Subtype.val (e0.apply_symm_apply u)
  have htgt (u : level (absolute '' S) (l+r)) :
      (E u).val = (cut (F (e0.symm u).val) j).absolute := rfl
  refine ⟨E,?_,?_,?_⟩
  · intro u v
    rw [htgt u,htgt v,← hsrc u,← hsrc v]
    exact (cut_lex_iff hl F hF _ _ (e0.symm u).property.1
      (e0.symm v).property.1 hj hprior).symm
  · intro u v
    let x := (e0.symm u).val
    let y := (e0.symm v).val
    have hx := (e0.symm u).property.1
    have hy := (e0.symm v).property.1
    have hlex : lexLT (E u).val (E v).val ↔ lexLT u.val v.val := by
      rw [htgt u,htgt v,← hsrc u,← hsrc v]
      exact cut_lex_iff hl F hF x y hx hy hj hprior
    by_cases h : lexLT u.val v.val
    · have hc0 := compatible_level hc (l+r) u.val u.property v.val v.property h
      have hc1 := compatible_level (image_compatible hl F hF hc) (l+j)
        (E u).val (E u).property (E v).val (E v).property (hlex.mpr h)
      rw [compatible_prec_iff_wordDelta hc0,compatible_prec_iff_wordDelta hc1,
        htgt u,htgt v,← hsrc u,← hsrc v,
        image_cut_isometric hl F hF x y hx hy hj hprior]
    · exact ⟨fun hp => False.elim (h (wordPrec_lexLT hp)),
        fun hp => False.elim (h (hlex.mp (wordPrec_lexLT hp)))⟩
  · intro u v
    have hlen0 := u.property.2.trans v.property.2.symm
    have hlen1 := (E u).property.2.trans (E v).property.2.symm
    rw [coordLE_iff_wordDelta hlen0,coordLE_iff_wordDelta hlen1,
      htgt u,htgt v,← hsrc u,← hsrc v,
      image_cut_isometric hl F hF _ _ (e0.symm v).property.1
        (e0.symm u).property.1 hj hprior]

end RootedWord
end PosetDiariesFatTrees
