import PosetDiariesFatTrees.CompressionReflection

/-! Level structure and the exact boring-extension criterion.
The distinction between a compatible level and the full ternary
level is explicit throughout. -/
namespace PosetDiariesFatTrees

def lexLE (u v : Word) : Prop := u = v ∨ lexLT u v

theorem lexLE_refl (u : Word) : lexLE u u := Or.inl rfl

theorem lexLE_trans {u v w : Word} (h : lexLE u v) (h' : lexLE v w) :
    lexLE u w := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact Or.inr h
    · exact Or.inr (lexLT_trans h h')

theorem lexLE_antisymm {u v : Word} (h : lexLE u v) (h' : lexLE v u) :
    u = v := by
  rcases h with h | h
  · exact h
  · rcases h' with h' | h'
    · exact h'.symm
    · exact False.elim (lexLT_asymm h h')

theorem lexLE_total (u v : Word) : lexLE u v ∨ lexLE v u := by
  rcases lexLT_trichotomy u v with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)

def lexWordOrder : PartialOrder Word where
  le := lexLE
  lt := lexLT
  le_refl := lexLE_refl
  le_trans _ _ _ := lexLE_trans
  le_antisymm _ _ := lexLE_antisymm
  lt_iff_le_not_ge u v := by
    refine ⟨fun h => ⟨Or.inr h,?_⟩,?_⟩
    · rintro (he | he)
      · exact lexLT_ne h he.symm
      · exact lexLT_asymm h he
    · rintro ⟨he,hn⟩
      rcases he with he | he
      · exact False.elim (hn (Or.inl he.symm))
      · exact he

def coordinateWordOrder : PartialOrder Word where
  le := coordLE
  lt u v := coordLE u v ∧ ¬ coordLE v u
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl := coordLE_refl
  le_trans _ _ _ := coordLE_trans
  le_antisymm _ _ := coordLE_antisymm

theorem coded_le_lex {u v : Word} (h : wordLE u v) : lexLE u v :=
  h.elim Or.inl (fun h => Or.inr (wordPrec_lexLT h))

theorem coordinate_le_lex {u v : Word} (h : coordLE u v) : lexLE u v :=
  coordLE_lex_or_eq h

theorem coded_le_coordinate {B : Set Word} {n : Nat}
    (hlen : ∀ w ∈ B, w.length = n) (hc : PairwiseCompatible B)
    {u v : Word} (hu : u ∈ B) (hv : v ∈ B) (h : wordLE u v) :
    coordLE u v := by
  rcases h with rfl | hp
  · exact coordLE_refl _
  · exact compatible_prec_coordLE ((hlen u hu).trans (hlen v hv).symm)
      (hc _ hu _ hv (wordPrec_lexLT hp)) hp

/-- The three disjoint cases of an ordered compatible pair. -/
theorem compatible_order_cases {u v : Word} (hlen : u.length = v.length)
    (hlex : lexLT u v) (hc : compatible u v) :
    (wordPrec u v ∧ ¬ perp u v ∧ ¬ (coordLE u v ∧ ¬ wordPrec u v)) ∨
      (perp u v ∧ ¬ wordPrec u v ∧ ¬ (coordLE u v ∧ ¬ wordPrec u v)) ∨
      ((coordLE u v ∧ ¬ wordPrec u v) ∧ ¬ wordPrec u v ∧ ¬ perp u v) := by
  classical
  by_cases hp : wordPrec u v
  · have h := compatible_prec_coordLE hlen hc hp
    exact Or.inl ⟨hp,fun he => he.1 h,fun he => he.2 hp⟩
  · by_cases hperp : perp u v
    · exact Or.inr (Or.inl ⟨hperp,hp,fun h => hperp.1 h.1⟩)
    · exact Or.inr (Or.inr ⟨⟨coord_of_lex_not_perp hlex hperp,hp⟩,hp,hperp⟩)

theorem append_distance_of_nonexpansive {B : Set Word} {n : Nat}
    (hlen : ∀ w ∈ B, w.length = n) (e : Word → Letter)
    (he : ∀ u ∈ B, ∀ v ∈ B, (e v).val ≤ (e u).val + wordDelta u v)
    {u v : Word} (hu : u ∈ B) (hv : v ∈ B) :
    wordDelta (u ++ [e u]) (v ++ [e v]) = wordDelta u v := by
  rw [wordDelta_append_letter ((hlen u hu).trans (hlen v hv).symm)]
  exact max_eq_left (by have h := he u hu v hv; omega)

theorem append_level_self {B : Set Word} {n : Nat}
    (hlen : ∀ w ∈ B, w.length = n) (e : Word → Letter) :
    level (appendBy B e) n = B := by
  ext w
  constructor
  · rintro ⟨⟨v,⟨u,hu,rfl⟩,hp⟩,hl⟩
    have h : w <+: u := List.prefix_of_prefix_length_le hp (List.prefix_append _ _)
      (by rw [hl,hlen u hu])
    rw [h.eq_of_length (hl.trans (hlen u hu).symm)]
    exact hu
  · intro hw
    exact ⟨⟨w ++ [e w],⟨w,hw,rfl⟩,List.prefix_append _ _⟩,hlen w hw⟩

theorem append_level_next {B : Set Word} {n : Nat}
    (hlen : ∀ w ∈ B, w.length = n) (e : Word → Letter) :
    level (appendBy B e) (n+1) = appendBy B e := by
  ext w
  constructor
  · rintro ⟨⟨v,⟨u,hu,rfl⟩,hp⟩,hl⟩
    have h : w.length = (u ++ [e u]).length := by simp [hl,hlen u hu]
    rw [hp.eq_of_length h]
    exact ⟨u,hu,rfl⟩
  · intro hw
    obtain ⟨u,hu,rfl⟩ := hw
    exact ⟨⟨_,⟨u,hu,rfl⟩,List.prefix_rfl⟩,by simp [hlen u hu]⟩

theorem append_no_leaf {B : Set Word} {n : Nat}
    (hlen : ∀ w ∈ B, w.length = n) (e : Word → Letter) :
    ¬ ∃ w ∈ appendBy B e, w.length = n := by
  rintro ⟨w,⟨u,hu,rfl⟩,h⟩
  simp [hlen u hu] at h

theorem append_lex_iff {u v : Word} {a b : Letter}
    (hlen : u.length = v.length) (hne : u ≠ v) :
    lexLT (u ++ [a]) (v ++ [b]) ↔ lexLT u v :=
  ⟨fun h => lexLT_reflect_prefix hlen hne h (List.prefix_append _ _) (List.prefix_append _ _),
    fun h => lexLT_extend_prefix hlen h (List.prefix_append _ _) (List.prefix_append _ _)⟩

/-- Non-expansive appendings preserve compatible levels and all
three relations of their level structures. -/
theorem nonexpansive_levelIso {B : Set Word} {n : Nat}
    (hlen : ∀ w ∈ B, w.length = n) (hc : PairwiseCompatible B)
    (e : Word → Letter)
    (he : ∀ u ∈ B, ∀ v ∈ B, (e v).val ≤ (e u).val + wordDelta u v) :
    PairwiseCompatible (appendBy B e) ∧ Nonempty (LevelIso B (appendBy B e)) := by
  classical
  let f (x : B) := x.val ++ [e x.val]
  have hinj : Function.Injective f := fun x y h =>
    Subtype.ext ((List.append_inj h ((hlen _ x.property).trans (hlen _ y.property).symm)).1)
  have hlex (x y : B) : lexLT x.val y.val ↔ lexLT (f x) (f y) := by
    by_cases hEq : x.val = y.val
    · have heq : x = y := Subtype.ext hEq
      subst y
      exact ⟨fun h => False.elim (lexLT_ne h rfl),fun h => False.elim (lexLT_ne h rfl)⟩
    · exact (append_lex_iff ((hlen _ x.property).trans (hlen _ y.property).symm) hEq).symm
  have hd (x y : B) : wordDelta (f x) (f y) = wordDelta x.val y.val :=
    append_distance_of_nonexpansive hlen e he x.property y.property
  have hcp (x y : B) (h : lexLT x.val y.val) : compatible (f x) (f y) := by
    rw [compatible_iff_wordDelta,hd,hd]
    exact (compatible_iff_wordDelta _ _).mp (hc _ x.property _ y.property h)
  have hr : Set.range f = appendBy B e := by
    ext w
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  refine ⟨?_,?_⟩
  · rw [← hr]
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    exact hcp x y ((hlex x y).mpr h)
  · let E : Set.range f ≃ appendBy B e :=
      { toFun := fun x => ⟨x.val,by rw [← hr]; exact x.property⟩
        invFun := fun x => ⟨x.val,by rw [hr]; exact x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let F : B ≃ appendBy B e := (Equiv.ofInjective f hinj).trans E
    refine ⟨⟨F,?_ ,?_ ,?_⟩⟩
    · intro x y
      exact hlex x y
    · intro x y
      change wordPrec x.val y.val ↔ wordPrec (f x) (f y)
      by_cases h : lexLT x.val y.val
      · rw [compatible_prec_iff_wordDelta (hc _ x.property _ y.property h),
          compatible_prec_iff_wordDelta (hcp x y h),hd]
      · exact ⟨fun hp => False.elim (h (wordPrec_lexLT hp)),
          fun hp => False.elim (h ((hlex x y).mpr (wordPrec_lexLT hp)))⟩
    · intro x y
      change coordLE x.val y.val ↔ coordLE (f x) (f y)
      rw [coordLE_iff_wordDelta ((hlen _ x.property).trans (hlen _ y.property).symm),
        coordLE_iff_wordDelta (by simp [f,hlen _ x.property,hlen _ y.property]),hd]

/-- Lemma 3.2 in the literal definition of a boring extension:
not interesting at the old height, with the new words as leaves. -/
theorem boring_extension_iff {B : Set Word} {n : Nat}
    (hlen : ∀ w ∈ B, w.length = n) (hc : PairwiseCompatible B)
    (e : Word → Letter) :
    (¬ Interesting (appendBy B e) n) ↔
      ∀ u ∈ B, ∀ v ∈ B, (e v).val ≤ (e u).val + wordDelta u v := by
  classical
  let S := appendBy B e
  have h₀ : level S n = B := append_level_self hlen e
  have h₁ : level S (n+1) = S := append_level_next hlen e
  have hn : ¬ ∃ w ∈ S, w.length = n := append_no_leaf hlen e
  constructor
  · intro hb u hu v hv
    let x : level S (n+1) := ⟨u ++ [e u],by rw [h₁]; exact ⟨u,hu,rfl⟩⟩
    let y : level S (n+1) := ⟨v ++ [e v],by rw [h₁]; exact ⟨v,hv,rfl⟩⟩
    have ht : x.val.take n = u := by
      change (u ++ [e u]).take n = u
      rw [← hlen u hu,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
    have ht' : y.val.take n = v := by
      change (v ++ [e v]).take n = v
      rw [← hlen v hv,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
    have hcp : CompatiblePair (x.val.take n) (y.val.take n) := by
      rw [ht,ht']
      exact compatiblePair_of_family hc hu hv
    have hd := boring_pair_distance hb x y hcp
    rw [ht,ht'] at hd
    change wordDelta (u ++ [e u]) (v ++ [e v]) = wordDelta u v at hd
    rw [wordDelta_append_letter ((hlen u hu).trans (hlen v hv).symm)] at hd
    have hh := le_max_right (wordDelta u v) ((e v).val-(e u).val)
    omega
  · intro he
    obtain ⟨hcomp,hiso⟩ := nonexpansive_levelIso hlen hc e he
    intro hi
    rcases (interesting_iff_of_compatible hcomp n).mp hi with h | h
    · apply h
      rw [h₀,h₁]
      exact hiso
    · exact hn h

/-- Unit steps of the reflexive directed path, on the full finite
coordinate level. -/
def pathRel (a b : Letter) : Prop := a.val ≤ b.val ∧ b.val ≤ a.val+1

def PreservesPath {n : Nat} (e : LevelWord n → Letter) : Prop :=
    ∀ u v, (∀ i, pathRel (u i) (v i)) → pathRel (e u) (e v)

theorem nonexpansive_iff_preservesPath {n : Nat} (e : LevelWord n → Letter) :
    (∀ u v, (e v).val ≤ (e u).val+delta u v) ↔ PreservesPath e := by
  classical
  constructor
  · intro h u v huv
    have hzero : delta v u = 0 := (delta_zero_iff v u).mpr (fun i => (huv i).1)
    have hone : delta u v ≤ 1 := by
      unfold delta
      apply Finset.sup_le_iff.mpr
      intro i _
      have hi := (huv i).2
      omega
    have h₁ := h v u
    have h₂ := h u v
    exact ⟨by omega,by omega⟩
  · intro h
    have hmono (u v : LevelWord n) (huv : levelCoordLE u v) : (e u).val ≤ (e v).val := by
      let w : LevelWord n := fun i => ⟨min ((u i).val+1) (v i).val,
        lt_of_le_of_lt (min_le_right _ _) (v i).isLt⟩
      have h₁ : ∀ i, pathRel (u i) (w i) := by
        intro i
        have hi := huv i
        change (u i).val ≤ min ((u i).val+1) (v i).val ∧
          min ((u i).val+1) (v i).val ≤ (u i).val+1
        omega
      have h₂ : ∀ i, pathRel (w i) (v i) := by
        intro i
        have hi := huv i
        have hb := (v i).isLt
        change min ((u i).val+1) (v i).val ≤ (v i).val ∧
          (v i).val ≤ min ((u i).val+1) (v i).val+1
        omega
      exact ((h u w h₁).1).trans (h w v h₂).1
    intro u v
    by_cases hzero : delta u v = 0
    · have hm := hmono v u ((delta_zero_iff u v).mp hzero)
      omega
    · by_cases hone : delta u v = 1
      · let w : LevelWord n := fun i => ⟨max (u i).val (v i).val,
          max_lt (u i).isLt (v i).isLt⟩
        have h₁ : ∀ i, pathRel (u i) (w i) := by
          intro i
          have hi := coordinate_le_delta u v i
          change (u i).val ≤ max (u i).val (v i).val ∧
            max (u i).val (v i).val ≤ (u i).val+1
          omega
        have h₂ := hmono v w (fun i => le_max_right _ _)
        have h₃ := (h u w h₁).2
        omega
      · have h₁ := delta_le_two u v
        have h₂ := (e v).isLt
        omega


/-- A non-expansive append preserves the coded order even for a
pair of incompatible parents. A newly appended witness would
require an old extreme coordinate; the witness side condition
then makes that old coordinate a witness already. -/
theorem prec_append_iff_of_distance {u v : Word} {a b : Letter}
    (hlen : u.length = v.length)
    (hd : b.val-a.val ≤ wordDelta u v) :
    wordPrec (u ++ [a]) (v ++ [b]) ↔ wordPrec u v := by
  constructor
  · rintro ⟨i,hi,hj,hL,hR,hprev⟩
    by_cases hk : i < u.length
    · have hk' : i < v.length := by omega
      rw [coord_append_left _ _ hk] at hL
      rw [coord_append_left _ _ hk'] at hR
      refine ⟨i,hk,hk',hL,hR,?_⟩
      intro j hj
      have h := hprev j hj
      rwa [coord_append_left _ _ (by omega),coord_append_left _ _ (by omega)] at h
    · have he : i = u.length := by simp at hi; omega
      subst i
      have hlen' := hlen
      rw [coord_append_right _ _ le_rfl,Nat.sub_self] at hL
      rw [hlen',coord_append_right _ _ le_rfl,Nat.sub_self] at hR
      change a.val = 0 at hL
      change b.val = 2 at hR
      have htwo := wordDelta_le_two u v
      have ht : wordDelta u v = 2 := by omega
      obtain ⟨k,hku,hkv,h0,h2⟩ := (wordDelta_two_iff_common u v).mp ht
      refine ⟨k,hku,hkv,h0,h2,?_⟩
      intro j hj
      have h := hprev j (by omega)
      rwa [coord_append_left _ _ (by omega),coord_append_left _ _ (by omega)] at h
  · rintro ⟨i,hi,hj,h0,h2,hprev⟩
    refine ⟨i,by simp; omega,by simp; omega,?_,?_,?_⟩
    · rwa [coord_append_left _ _ hi]
    · rwa [coord_append_left _ _ hj]
    · intro j hj'
      rw [coord_append_left _ _ (by omega),coord_append_left _ _ (by omega)]
      exact hprev j hj'

/-- Non-expansive append preserves the whole level structure, and
the compatibility of each oriented pair, without any compatibility
assumption on the level. -/
theorem nonexpansive_full_levelIso {B : Set Word} {n : Nat}
    (hlen : ∀ w ∈ B, w.length = n) (e : Word → Letter)
    (he : ∀ u ∈ B, ∀ v ∈ B, (e v).val ≤ (e u).val+wordDelta u v) :
    Nonempty (LevelIso B (appendBy B e)) ∧
      ∀ u ∈ B, ∀ v ∈ B, CompatiblePair (u ++ [e u]) (v ++ [e v]) ↔ CompatiblePair u v := by
  classical
  let f (x : B) := x.val ++ [e x.val]
  have hinj : Function.Injective f := fun x y h =>
    Subtype.ext ((List.append_inj h ((hlen _ x.property).trans (hlen _ y.property).symm)).1)
  have hr : Set.range f = appendBy B e := by
    ext w
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  have hlex (x y : B) : lexLT x.val y.val ↔ lexLT (f x) (f y) := by
    by_cases h : x.val = y.val
    · have h' : x = y := Subtype.ext h
      subst y
      exact ⟨fun h => False.elim (lexLT_ne h rfl),fun h => False.elim (lexLT_ne h rfl)⟩
    · exact (append_lex_iff ((hlen _ x.property).trans (hlen _ y.property).symm) h).symm
  have hd (x y : B) : wordDelta (f x) (f y) = wordDelta x.val y.val :=
    append_distance_of_nonexpansive hlen e he x.property y.property
  let E : Set.range f ≃ appendBy B e :=
    { toFun := fun x => ⟨x.val,by rw [← hr]; exact x.property⟩
      invFun := fun x => ⟨x.val,by rw [hr]; exact x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let F : B ≃ appendBy B e := (Equiv.ofInjective f hinj).trans E
  refine ⟨⟨⟨F,?_,?_,?_⟩⟩,?_⟩
  · exact hlex
  · intro x y
    change wordPrec x.val y.val ↔ wordPrec (f x) (f y)
    exact (prec_append_iff_of_distance ((hlen _ x.property).trans (hlen _ y.property).symm)
      (by have h := he _ x.property _ y.property; omega)).symm
  · intro x y
    change coordLE x.val y.val ↔ coordLE (f x) (f y)
    rw [coordLE_iff_wordDelta ((hlen _ x.property).trans (hlen _ y.property).symm),
      coordLE_iff_wordDelta (by simp [f,hlen _ x.property,hlen _ y.property]),hd]
  · intro u hu v hv
    let x : B := ⟨u,hu⟩
    let y : B := ⟨v,hv⟩
    change CompatiblePair (f x) (f y) ↔ CompatiblePair x.val y.val
    unfold CompatiblePair
    rw [← hlex x y,← hlex y x,compatible_iff_wordDelta (f x) (f y),
      compatible_iff_wordDelta (f y) (f x),hd,hd,
      compatible_iff_wordDelta x.val y.val,compatible_iff_wordDelta y.val x.val]

theorem boring_of_nonexpansive {B : Set Word} {n : Nat}
    (hlen : ∀ w ∈ B, w.length = n) (e : Word → Letter)
    (he : ∀ u ∈ B, ∀ v ∈ B, (e v).val ≤ (e u).val+wordDelta u v) :
    ¬ Interesting (appendBy B e) n := by
  obtain ⟨hiso,hcompat⟩ := nonexpansive_full_levelIso hlen e he
  have h₀ := append_level_self hlen e
  have h₁ := append_level_next hlen e
  intro hi
  rcases hi with hi | hi | hi
  · apply hi
    rwa [h₀,h₁]
  · obtain ⟨u,hu,v,hv,hbad,hgood⟩ := hi
    rw [h₁] at hu hv
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,rfl⟩ := hv
    apply hbad
    apply (hcompat x hx y hy).mpr
    have ht : (x ++ [e x]).take n = x := by
      rw [← hlen x hx,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
    have ht' : (y ++ [e y]).take n = y := by
      rw [← hlen y hy,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
    rwa [ht,ht'] at hgood
  · exact append_no_leaf hlen e hi

def fullLevel (n : Nat) : Set Word := {w | w.length = n}

theorem ofFn_unit_compatible {n : Nat} {u v : LevelWord n}
    (h : ∀ i, pathRel (u i) (v i)) : CompatiblePair (List.ofFn u) (List.ofFn v) := by
  have hcoord : coordLE (List.ofFn u) (List.ofFn v) :=
    (coordLE_ofFn_iff u v).mpr (fun i => (h i).1)
  have hcomp : compatible (List.ofFn u) (List.ofFn v) := by
    apply (compatible_ofFn_iff u v).mpr
    refine ⟨?_,?_⟩
    · rintro i ⟨h₁,h₂⟩
      have hi := (h i).1
      omega
    · intro i h₁ h₂
      have hi := (h i).2
      omega
  refine ⟨fun _ => hcomp,?_⟩
  intro hl
  rcases coordLE_lex_or_eq hcoord with he | he
  · exact False.elim (lexLT_ne hl he.symm)
  · exact False.elim (lexLT_asymm hl he)

theorem full_boring_iff_nonexpansive (n : Nat) (e : Word → Letter) :
    (¬ Interesting (appendBy (fullLevel n) e) n) ↔
      ∀ u ∈ fullLevel n, ∀ v ∈ fullLevel n, (e v).val ≤ (e u).val+wordDelta u v := by
  constructor
  · intro hb
    let f (u : LevelWord n) := e (List.ofFn u)
    have hpath : PreservesPath f := by
      intro u v h
      let S := appendBy (fullLevel n) e
      have hu : List.ofFn u ∈ fullLevel n := by simp [fullLevel]
      have hv : List.ofFn v ∈ fullLevel n := by simp [fullLevel]
      have he := append_level_next (B := fullLevel n) (fun _ h => h) e
      let x : level S (n+1) := ⟨List.ofFn u ++ [f u],by rw [he]; exact ⟨_,hu,rfl⟩⟩
      let y : level S (n+1) := ⟨List.ofFn v ++ [f v],by rw [he]; exact ⟨_,hv,rfl⟩⟩
      have hx : x.val.take n = List.ofFn u := by simp [x]
      have hy : y.val.take n = List.ofFn v := by simp [y]
      have hc : CompatiblePair (x.val.take n) (y.val.take n) := by
        rw [hx,hy]
        exact ofFn_unit_compatible h
      have hd := boring_pair_distance hb x y hc
      have hd' := boring_pair_distance hb y x (compatiblePair_symm.mp hc)
      rw [hx,hy] at hd hd'
      change wordDelta (List.ofFn u ++ [f u]) (List.ofFn v ++ [f v]) = _ at hd
      change wordDelta (List.ofFn v ++ [f v]) (List.ofFn u ++ [f u]) = _ at hd'
      rw [wordDelta_append_letter (by simp),wordDelta_ofFn] at hd hd'
      have hz : delta v u = 0 := (delta_zero_iff v u).mpr (fun i => (h i).1)
      have hone : delta u v ≤ 1 := by
        unfold delta
        apply Finset.sup_le_iff.mpr
        intro i _
        have hi := (h i).2
        omega
      have hm := le_max_right (delta u v) ((f v).val-(f u).val)
      have hm' := le_max_right (delta v u) ((f u).val-(f v).val)
      exact ⟨by omega,by omega⟩
    have hne := (nonexpansive_iff_preservesPath f).mpr hpath
    intro u hu v hv
    let U : LevelWord n := fun i => u[i.val]'(by have h : u.length = n := hu; omega)
    let V : LevelWord n := fun i => v[i.val]'(by have h : v.length = n := hv; omega)
    have hU : List.ofFn U = u := by
      apply List.ext_getElem (by simp [show u.length = n from hu])
      intro i hi hj
      rw [List.getElem_ofFn]
      rfl
    have hV : List.ofFn V = v := by
      apply List.ext_getElem (by simp [show v.length = n from hv])
      intro i hi hj
      rw [List.getElem_ofFn]
      rfl
    have h := hne U V
    change (e (List.ofFn V)).val ≤ (e (List.ofFn U)).val+delta U V at h
    rw [← wordDelta_ofFn,hU,hV] at h
    exact h
  · exact boring_of_nonexpansive (B := fullLevel n) (fun _ h => h) e

end PosetDiariesFatTrees
