import PosetDiariesFatTrees.GeneralRecompression

/-! General shape-preserving maps. The compatibility-free
hereditary identity gives composition. The relation statements
are derived from compression at the shorter of two word lengths. -/
namespace PosetDiariesFatTrees

theorem raw_compatible_implies_pair {u v : Word}
    (hlen : u.length = v.length) (h : compatible u v) :
    CompatiblePair u v := by
  refine ⟨fun _ => h,?_⟩
  intro hl
  obtain ⟨h₁,h₂⟩ := (compatible_iff_wordDelta u v).mp h
  have hpos : 0 < wordDelta v u := by
    rcases lexLT_prefix_or_witness hl with ⟨hp,hn⟩ | ⟨i,hi,hj,hlt,_⟩
    · exact False.elim (hn (hp.eq_of_length hlen.symm))
    · have h := wordDelta_coordinate hi hj
      omega
  have hb := wordDelta_le_two u v
  apply (compatible_iff_wordDelta v u).mpr
  refine ⟨?_,?_⟩
  · by_contra! hn
    have he : wordDelta u v = 2 := by omega
    have hh := h₂ he
    omega
  · intro he
    omega

theorem PairRelations.rawCompatible {u v U V : Word}
    (h : PairRelations u v U V)
    (hlen : u.length = v.length) (hlen' : U.length = V.length) :
    PosetDiariesFatTrees.compatible u v ↔ PosetDiariesFatTrees.compatible U V := by
  constructor
  · intro hc
    have hc' := raw_compatible_implies_pair hlen hc
    have hd := h.distance hlen hlen' hc'
    have hd' := h.swap.distance hlen.symm hlen'.symm (compatiblePair_symm.mp hc')
    apply (compatible_iff_wordDelta U V).mpr
    rw [← hd,← hd']
    exact (compatible_iff_wordDelta _ _).mp hc
  · intro hc
    have hc' := raw_compatible_implies_pair hlen' hc
    have hd := h.symm.distance hlen' hlen hc'
    have hd' := h.symm.swap.distance hlen'.symm hlen.symm (compatiblePair_symm.mp hc')
    apply (compatible_iff_wordDelta u v).mpr
    rw [← hd,← hd']
    exact (compatible_iff_wordDelta _ _).mp hc

theorem shape_shorter_relations {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) (hlen : u.length ≤ v.length) :
    PairRelations u (v.take u.length) (shape S u)
      ((shape S v).take (shape S u).length) := by
  have h := compressed_relations_at_cut 0 hu hv u.length le_rfl hlen
  rw [List.take_of_length_le le_rfl] at h
  have he := shape_take_eq_height S v hlen
  rw [← shape_length_eq_height S u] at he
  change PairRelations u (v.take u.length) (shape S u) (shape S (v.take u.length)) at h
  rwa [← he] at h

theorem shape_general_prefix_iff {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) :
    shape S u <+: shape S v ↔ u <+: v := by
  constructor
  · intro hp
    have hlen := (shape_length_le_iff hu hv).mp hp.length_le
    have he := List.prefix_iff_eq_take.mp hp
    have he' := (shape_shorter_relations hu hv hlen).eq_iff.mpr he
    rw [he']
    exact List.take_prefix _ _
  · exact relativeShape_prefix

theorem shape_general_prec_shorter {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) (hlen : u.length ≤ v.length) :
    wordPrec (shape S u) (shape S v) ↔ wordPrec u v := by
  have h := shape_shorter_relations hu hv hlen
  rw [wordPrec_take_right le_rfl ((shape_length_le_iff hu hv).mpr hlen),
    wordPrec_take_right le_rfl hlen]
  exact h.prec.symm

theorem shape_general_prec_longer {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) (hlen : v.length ≤ u.length) :
    wordPrec (shape S u) (shape S v) ↔ wordPrec u v := by
  have h := shape_shorter_relations hv hu hlen
  rw [wordPrec_take_left ((shape_length_le_iff hv hu).mpr hlen) le_rfl,
    wordPrec_take_left hlen le_rfl]
  exact h.revPrec.symm

theorem shape_general_prec_iff {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) :
    wordPrec (shape S u) (shape S v) ↔ wordPrec u v := by
  rcases le_total u.length v.length with h | h
  · exact shape_general_prec_shorter hu hv h
  · exact shape_general_prec_longer hu hv h

/-- Compatibility only tests coordinates in the common length.
Keep the orientation explicit when one word is truncated. -/
theorem compatible_common_cut_iff (u v : Word) {k : Nat}
    (hk : k = min u.length v.length) :
    compatible (u.take k) (v.take k) ↔ compatible u v := by
  rw [compatible_iff_wordDelta,compatible_iff_wordDelta,
    wordDelta_take_common u v hk,
    wordDelta_take_common v u (hk.trans (min_comm _ _))]

theorem compatible_take_longer {u v : Word} (h : u.length ≤ v.length) :
    compatible u (v.take u.length) ↔ compatible u v := by
  have he := compatible_common_cut_iff u v (min_eq_left h).symm
  rwa [List.take_of_length_le le_rfl] at he

theorem compatible_take_longer_rev {u v : Word} (h : u.length ≤ v.length) :
    compatible (v.take u.length) u ↔ compatible v u := by
  have he := compatible_common_cut_iff v u (min_eq_right h).symm
  rwa [List.take_of_length_le le_rfl] at he

theorem shape_general_compatible_shorter {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) (hlen : u.length ≤ v.length) :
    (compatible (shape S u) (shape S v) ↔ compatible u v) ∧
      (compatible (shape S v) (shape S u) ↔ compatible v u) := by
  have h := shape_shorter_relations hu hv hlen
  have hc : (shape S u).length ≤ (shape S v).length :=
    (shape_length_le_iff hu hv).mpr hlen
  have hlen' : u.length = (v.take u.length).length := by simp [hlen]
  have hclen : (shape S u).length = ((shape S v).take (shape S u).length).length := by
    simp [hc]
  have he := h.rawCompatible hlen' hclen
  have he' := h.swap.rawCompatible hlen'.symm hclen.symm
  exact ⟨(compatible_take_longer hc).symm.trans (he.symm.trans (compatible_take_longer hlen)),
    (compatible_take_longer_rev hc).symm.trans (he'.symm.trans (compatible_take_longer_rev hlen))⟩

theorem shape_general_compatible_iff {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) :
    compatible (shape S u) (shape S v) ↔ compatible u v := by
  rcases le_total u.length v.length with h | h
  · exact (shape_general_compatible_shorter hu hv h).1
  · exact (shape_general_compatible_shorter hv hu h).2

theorem shape_general_lex_shorter {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) (hlen : u.length ≤ v.length) :
    (lexLT (shape S u) (shape S v) ↔ lexLT u v) ∧
      (lexLT (shape S v) (shape S u) ↔ lexLT v u) := by
  have h := shape_shorter_relations hu hv hlen
  have hc := (shape_length_le_iff hu hv).mpr hlen
  have hl : u.length = (v.take u.length).length := by simp [hlen]
  have hl' : (shape S u).length = ((shape S v).take (shape S u).length).length := by simp [hc]
  by_cases he : u = v.take u.length
  · have hp : u <+: v := by rw [he]; exact List.take_prefix _ _
    have hp' : shape S u <+: shape S v := relativeShape_prefix hp
    by_cases huv : u = v
    · subst v
      have he : lexLT (shape S u) (shape S u) ↔ lexLT u u :=
        ⟨fun h => False.elim (lexLT_ne h rfl),fun h => False.elim (lexLT_ne h rfl)⟩
      exact ⟨he,he⟩
    · have hneq := fun he => huv (compression_injOn S hu hv he)
      have hlex := lexLT_of_proper_prefix hp huv
      have hlex' := lexLT_of_proper_prefix hp' hneq
      exact ⟨⟨fun _ => hlex,fun _ => hlex'⟩,
        ⟨fun h => False.elim (lexLT_asymm hlex' h),
          fun h => False.elim (lexLT_asymm hlex h)⟩⟩
  · have he' := fun hh => he (h.eq_iff.mpr hh)
    have h₁ : lexLT u v ↔ lexLT u (v.take u.length) :=
      ⟨fun h => lexLT_reflect_prefix hl he h List.prefix_rfl (List.take_prefix _ _),
        fun h => lexLT_extend_prefix hl h List.prefix_rfl (List.take_prefix _ _)⟩
    have h₂ : lexLT (shape S u) (shape S v) ↔
        lexLT (shape S u) ((shape S v).take (shape S u).length) :=
      ⟨fun h => lexLT_reflect_prefix hl' he' h List.prefix_rfl (List.take_prefix _ _),
        fun h => lexLT_extend_prefix hl' h List.prefix_rfl (List.take_prefix _ _)⟩
    have h₃ : lexLT v u ↔ lexLT (v.take u.length) u :=
      ⟨fun h => lexLT_reflect_prefix hl.symm (Ne.symm he) h (List.take_prefix _ _) List.prefix_rfl,
        fun h => lexLT_extend_prefix hl.symm h (List.take_prefix _ _) List.prefix_rfl⟩
    have h₄ : lexLT (shape S v) (shape S u) ↔
        lexLT ((shape S v).take (shape S u).length) (shape S u) :=
      ⟨fun h => lexLT_reflect_prefix hl'.symm (Ne.symm he') h (List.take_prefix _ _) List.prefix_rfl,
        fun h => lexLT_extend_prefix hl'.symm h (List.take_prefix _ _) List.prefix_rfl⟩
    exact ⟨h₂.trans (h.lex.symm.trans h₁.symm),h₄.trans (h.revLex.symm.trans h₃.symm)⟩

theorem shape_general_lex_iff {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) :
    lexLT (shape S u) (shape S v) ↔ lexLT u v := by
  rcases le_total u.length v.length with h | h
  · exact (shape_general_lex_shorter hu hv h).1
  · exact (shape_general_lex_shorter hv hu h).2

namespace ShapePreserving

variable {S T : Set Word} {f : S → Word}

theorem general_prec_iff (hf : ShapePreserving S f) (x y : S) :
    wordPrec (f x) (f y) ↔ wordPrec x.val y.val := by
  rw [← shape_general_prec_iff (show f x ∈ Set.range f from ⟨x,rfl⟩)
    (show f y ∈ Set.range f from ⟨y,rfl⟩),hf x,hf y,
    shape_general_prec_iff x.property y.property]

theorem general_prefix_iff (hf : ShapePreserving S f) (x y : S) :
    f x <+: f y ↔ x.val <+: y.val := by
  rw [← shape_general_prefix_iff (show f x ∈ Set.range f from ⟨x,rfl⟩)
    (show f y ∈ Set.range f from ⟨y,rfl⟩),hf x,hf y,
    shape_general_prefix_iff x.property y.property]

theorem general_lex_iff (hf : ShapePreserving S f) (x y : S) :
    lexLT (f x) (f y) ↔ lexLT x.val y.val := by
  rw [← shape_general_lex_iff (show f x ∈ Set.range f from ⟨x,rfl⟩)
    (show f y ∈ Set.range f from ⟨y,rfl⟩),hf x,hf y,
    shape_general_lex_iff x.property y.property]

theorem general_compatible_iff (hf : ShapePreserving S f) (x y : S) :
    compatible (f x) (f y) ↔ compatible x.val y.val := by
  rw [← shape_general_compatible_iff (show f x ∈ Set.range f from ⟨x,rfl⟩)
    (show f y ∈ Set.range f from ⟨y,rfl⟩),hf x,hf y,
    shape_general_compatible_iff x.property y.property]

theorem general_comp {g : T → Word} (hf : ShapePreserving S f)
    (hg : ShapePreserving T g) (hsub : ∀ x, f x ∈ T) :
    ShapePreserving S (fun x => g ⟨f x,hsub x⟩) := by
  let Z := Set.range f
  let V := Set.range (fun x : S => g ⟨f x,hsub x⟩)
  have hZ : Z ⊆ T := by rintro _ ⟨x,rfl⟩; exact hsub x
  have hV : V ⊆ Set.range g := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨f x,hsub x⟩,rfl⟩
  have he : shape T '' Z = shape (Set.range g) '' V := by
    ext w
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨g ⟨f x,hsub x⟩,⟨x,rfl⟩,hg ⟨f x,hsub x⟩⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨f x,⟨x,rfl⟩,(hg ⟨f x,hsub x⟩).symm⟩
  intro x
  change shape V (g ⟨f x,hsub x⟩) = shape S x.val
  rw [← general_shape_subset_transfer hV (g ⟨f x,hsub x⟩) ⟨x,rfl⟩,
    ← he,hg ⟨f x,hsub x⟩,general_shape_subset_transfer hZ (f x) ⟨x,rfl⟩]
  exact hf x

end ShapePreserving
end PosetDiariesFatTrees
