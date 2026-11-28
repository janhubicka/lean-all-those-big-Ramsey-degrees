import PosetDiariesFatTrees.RootedUniversality
import Mathlib.SetTheory.Cardinal.Finite

/-! The manuscript's cardinality definition of a type-complete level
is equivalent to the uniqueness of the prefix representing a type.
Surjectivity follows from the one-point extension property; it is
not part of the definition of the cut. -/
namespace PosetDiariesFatTrees.CodedPoset

local instance : PartialOrder Word := codedWordOrder

def rootType (Y : Set Word) (l : Nat) (a : level Y l) :
    OneType (shortLeaves Y l) :=
  OneType.ofPoint (shortLeaves Y l) a.val

theorem rootType_eq_iff (Y : Set Word) (l : Nat) (a b : level Y l) :
    rootType Y l a = rootType Y l b ↔
      ∀ w ∈ shortLeaves Y l,
        (wordPrec w a.val ↔ wordPrec w b.val) ∧
        (wordPrec a.val w ↔ wordPrec b.val w) := by
  constructor
  · intro h w hw
    let z : shortLeaves Y l := ⟨w,hw⟩
    have hl := congrArg (fun t : OneType (shortLeaves Y l) => t.lower) h
    have hu := congrArg (fun t : OneType (shortLeaves Y l) => t.upper) h
    have hl' : z ∈ (rootType Y l a).lower ↔ z ∈ (rootType Y l b).lower := by rw [hl]
    have hu' : z ∈ (rootType Y l a).upper ↔ z ∈ (rootType Y l b).upper := by rw [hu]
    change (w < a.val ↔ w < b.val) at hl'
    change (a.val < w ↔ b.val < w) at hu'
    simpa only [lt_iff_prec] using And.intro hl' hu'
  · intro h
    apply OneType.ext_sets
    · ext z
      change (z.val < a.val ↔ z.val < b.val)
      simpa only [lt_iff_prec] using (h z.val z.property).1
    · ext z
      change (a.val < z.val ↔ b.val < z.val)
      simpa only [lt_iff_prec] using (h z.val z.property).2

theorem rootType_injective_iff (Y : Set Word) (l : Nat) :
    Function.Injective (rootType Y l) ↔ UniqueRootTypes Y l := by
  constructor
  · intro h a ha b hb he
    have hh := h ((rootType_eq_iff Y l ⟨a,ha⟩ ⟨b,hb⟩).mpr he)
    exact congrArg (fun x : level Y l => x.val) hh
  · intro h a b he
    exact Subtype.ext (h a.val a.property b.val b.property
      ((rootType_eq_iff Y l a b).mp he))

theorem rootType_surjective (Y : Set Word) (l : Nat)
    (hY : OneType.OnePointExtensionProperty Y) :
    Function.Surjective (rootType Y l) := by
  classical
  let W := shortLeaves Y l
  letI : Finite W := (shortLeaves_finite Y l).to_subtype
  let g : W ↪o Y :=
    ⟨⟨fun x => ⟨x.val,x.property.1⟩,
      fun x y he => Subtype.ext (congrArg (fun z : Y => z.val) he)⟩,
      fun {_ _} => Iff.rfl⟩
  intro t
  obtain ⟨y,hy,hrel⟩ := OneType.realize_over_embedding hY t g
  have hlong : l ≤ y.val.length := by
    by_contra! h
    exact hy ⟨⟨y.val,y.property,h⟩,Subtype.ext rfl⟩
  let a : level Y l :=
    ⟨y.val.take l,⟨⟨y.val,y.property,List.take_prefix _ _⟩,by simp [hlong]⟩⟩
  refine ⟨a,?_⟩
  apply OneType.ext_sets
  · ext z
    change z.val < y.val.take l ↔ z ∈ t.lower
    have hz : z.val.length ≤ l := z.property.2.le
    have h := (hrel z).1
    change z ∈ t.lower ↔ z.val < y.val at h
    rw [lt_iff_prec,← wordPrec_take_right hz hlong,← lt_iff_prec]
    exact h.symm
  · ext z
    change y.val.take l < z.val ↔ z ∈ t.upper
    have hz : z.val.length ≤ l := z.property.2.le
    have h := (hrel z).2
    change z ∈ t.upper ↔ y.val < z.val at h
    rw [lt_iff_prec,← wordPrec_take_left hlong hz,← lt_iff_prec]
    exact h.symm

theorem rootType_bijective_of_card (Y : Set Word) (l : Nat)
    (hY : OneType.OnePointExtensionProperty Y)
    (hcard : (level Y l).ncard = Nat.card (OneType (shortLeaves Y l))) :
    Function.Bijective (rootType Y l) := by
  have hfin : (level Y l).Finite := by
    letI : Finite (level Y l) := Finite.of_injective
      (fun x : level Y l => (⟨x.val,x.property.2.le⟩ : RootedWord.BoundedWord l))
      (fun x y h => Subtype.ext (congrArg (fun w : RootedWord.BoundedWord l => w.val) h))
    exact Set.toFinite _
  letI : Finite (level Y l) := hfin.to_subtype
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  exact ⟨rootType_surjective Y l hY,hcard⟩

theorem rootType_card_of_unique (Y : Set Word) (l : Nat)
    (hY : OneType.OnePointExtensionProperty Y)
    (hu : UniqueRootTypes Y l) :
    (level Y l).ncard = Nat.card (OneType (shortLeaves Y l)) := by
  exact Nat.card_congr (Equiv.ofBijective (rootType Y l)
    ⟨(rootType_injective_iff Y l).mpr hu,rootType_surjective Y l hY⟩)

theorem uniqueRootTypes_iff_card (Y : Set Word) (l : Nat)
    (hY : OneType.OnePointExtensionProperty Y) :
    UniqueRootTypes Y l ↔
      (level Y l).ncard = Nat.card (OneType (shortLeaves Y l)) :=
  ⟨rootType_card_of_unique Y l hY,fun h =>
    (rootType_injective_iff Y l).mp (rootType_bijective_of_card Y l hY h).1⟩

end PosetDiariesFatTrees.CodedPoset
