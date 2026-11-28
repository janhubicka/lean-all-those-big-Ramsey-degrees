import PosetDiariesFatTrees.CodedOrder
import PosetDiariesFatTrees.CountableExtensions
import PosetDiariesFatTrees.FiniteLeafWitnesses
import PosetDiariesFatTrees.PrefixSynchronisation

/-! Rooted universality is a direct application of the countable
extension lemma. First extend the identity on the short leaves to
all words; then the uniqueness of the prefix representing a type
forces cone preservation. No finite-control argument is needed for
this part of the rooted amalgamation lemma. -/
namespace PosetDiariesFatTrees.CodedPoset

open scoped PosetDiariesFatTrees.CodedOrder

theorem lt_iff_prec (u v : Word) : u < v ↔ wordPrec u v := by
  rw [CodedOrder.lt_def]
  constructor
  · rintro ⟨h,hn⟩
    rcases h with rfl | h
    · exact False.elim (hn (wordLE_refl _))
    · exact h
  · intro h
    refine ⟨Or.inr h,?_⟩
    rintro (he | he)
    · exact wordPrec_irrefl _ (by simpa only [he] using h)
    · exact wordPrec_irrefl _ (wordPrec_trans h he)

def shortLeaves (Y : Set Word) (l : Nat) : Set Word :=
  {w | w ∈ Y ∧ w.length < l}

theorem shortLeaves_finite (Y : Set Word) (l : Nat) :
    (shortLeaves Y l).Finite := by
  let B := shortLeaves Y l
  letI : Finite B := Finite.of_injective
    (fun x : B => (⟨x.val,x.property.2.le⟩ : RootedWord.BoundedWord l))
    (fun x y he => Subtype.ext (congrArg (fun w : RootedWord.BoundedWord l => w.val) he))
  exact Set.toFinite B

/-- Every countable word is enumerated; repetition is harmless. -/
def wordEnumeration (n : Nat) : Word :=
  (Encodable.decode (α := Word) n).getD []

theorem wordEnumeration_surjective : Function.Surjective wordEnumeration := by
  intro w
  exact ⟨Encodable.encode w,by simp [wordEnumeration,Encodable.encodek]⟩

/-- The exact uniqueness condition on the prefix level. It is
separated from realization of all types by the generic poset. -/
def UniqueRootTypes (Y : Set Word) (l : Nat) : Prop :=
  ∀ a ∈ level Y l, ∀ b ∈ level Y l,
    (∀ w ∈ shortLeaves Y l,
      (wordPrec w a ↔ wordPrec w b) ∧ (wordPrec a w ↔ wordPrec b w)) →
      a = b

theorem uniqueRootTypes_of_completeCut {y : Nat → Word} {n c : Nat}
    (h : CompleteCut y n c) :
    UniqueRootTypes (Set.range y) c := by
  classical
  intro a ha b hb he
  let p : CutPrefixes y c := ⟨a,ha⟩
  let q : CutPrefixes y c := ⟨b,hb⟩
  have hsig : leafSignature y n p.val = leafSignature y n q.val := by
    funext i
    have hmem : y i.val ∈ shortLeaves (Set.range y) c :=
      ⟨⟨i.val,rfl⟩,h.1 i.val i.isLt⟩
    have hh := he (y i.val) hmem
    change (decide (wordPrec (y i.val) a),decide (wordPrec a (y i.val))) =
      (decide (wordPrec (y i.val) b),decide (wordPrec b (y i.val)))
    simp only [hh.1,hh.2]
  exact congrArg (fun x : CutPrefixes y c => x.val) (h.2.2 hsig)

/-- Extend the identity on every short leaf to an embedding of the
whole countable word poset. Restricting it to the desired forest
recovers the manuscript's domain. -/
theorem universal_fixing_shortLeaves (Y : Set Word) (l : Nat)
    (hY : OneType.OnePointExtensionProperty Y) :
    ∃ f : Word ↪o Y, ∀ w ∈ shortLeaves Y l, (f w).val = w := by
  let W := shortLeaves Y l
  let g : W ↪o Y :=
    ⟨⟨fun x => ⟨x.val,x.property.1⟩,
      fun x y he => Subtype.ext (congrArg (fun z : Y => z.val) he)⟩,
      fun {_ _} => Iff.rfl⟩
  obtain ⟨G,hG⟩ := OneType.extend_finite_over_sequence
    (shortLeaves_finite Y l) wordEnumeration hY g
  have hmem (w : Word) : w ∈ W ∪ Set.range wordEnumeration :=
    Or.inr (wordEnumeration_surjective w)
  let f : Word ↪o Y :=
    ⟨⟨fun w => G ⟨w,hmem w⟩,
      fun x y he => congrArg Subtype.val (G.injective he)⟩,
      fun {_ _} => G.le_iff_le⟩
  refine ⟨f,?_⟩
  intro w hw
  exact congrArg (fun z : Y => z.val) (hG ⟨w,hw⟩)

theorem embed_prec_iff {Y : Set Word} (f : Word ↪o Y) (u v : Word) :
    wordPrec (f u).val (f v).val ↔ wordPrec u v := by
  rw [← lt_iff_prec,← lt_iff_prec]
  exact f.lt_iff_lt

theorem image_long_of_fixed {Y : Set Word} {l : Nat} (f : Word ↪o Y)
    (hf : ∀ w ∈ shortLeaves Y l, (f w).val = w)
    {w : Word} (hw : l ≤ w.length) :
    l ≤ (f w).val.length := by
  by_contra! h
  have hmem : (f w).val ∈ shortLeaves Y l := ⟨(f w).property,h⟩
  have he : f (f w).val = f w := Subtype.ext (hf (f w).val hmem)
  have he' := f.injective he
  rw [he'] at h
  omega

/-- With a type-complete cut, the order embedding automatically
respects each root cone. In addition, all forest images lie
strictly above the cut when no leaf occurs there. -/
theorem rooted_universality (Y : Set Word) (l : Nat)
    (hY : OneType.OnePointExtensionProperty Y)
    (hunique : UniqueRootTypes Y l)
    (hnoleaf : ¬ ∃ w ∈ Y, w.length = l) :
    ∃ f : Word ↪o Y,
      (∀ w ∈ shortLeaves Y l, (f w).val = w) ∧
      (∀ a ∈ level Y l, ∀ w : Word, a <+: w →
        a <+: (f w).val ∧ l < (f w).val.length) := by
  obtain ⟨f,hf⟩ := universal_fixing_shortLeaves Y l hY
  refine ⟨f,hf,?_⟩
  intro a ha w haw
  have hwl := haw.length_le
  rw [ha.2] at hwl
  have hfl := image_long_of_fixed f hf hwl
  have hlt : l < (f w).val.length := lt_of_le_of_ne hfl
    (fun he => hnoleaf ⟨(f w).val,(f w).property,he.symm⟩)
  let b := (f w).val.take l
  have hb : b ∈ level Y l :=
    ⟨⟨(f w).val,(f w).property,List.take_prefix _ _⟩,by simp [b,hfl]⟩
  have hat : a = w.take l := by
    have hh := List.prefix_iff_eq_take.mp haw
    rw [ha.2] at hh
    exact hh
  have hab : a = b := by
    apply hunique a ha b hb
    intro z hz
    have hzlen := hz.2.le
    have h₁ := embed_prec_iff f z w
    have h₂ := embed_prec_iff f w z
    rw [hf z hz] at h₁ h₂
    rw [hat]
    change (wordPrec z (w.take l) ↔ wordPrec z ((f w).val.take l)) ∧
      (wordPrec (w.take l) z ↔ wordPrec ((f w).val.take l) z)
    exact ⟨(wordPrec_take_right hzlen hwl).symm.trans
      (h₁.symm.trans (wordPrec_take_right hzlen hfl)),
      (wordPrec_take_left hwl hzlen).symm.trans
      (h₂.symm.trans (wordPrec_take_left hfl hzlen))⟩
  exact ⟨by rw [hab]; exact List.take_prefix _ _,hlt⟩

end PosetDiariesFatTrees.CodedPoset
