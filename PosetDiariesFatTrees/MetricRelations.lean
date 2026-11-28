import PosetDiariesFatTrees.PrefixDistances

/-! The three relations on words, and their preservation under the
isometric rooted monoid. The comparison of compatible pairs uses the
terminal directed distances. Lex order uses the first nonzero pair,
and the coded partial order uses a prefix pair (2,0). -/
namespace PosetDiariesFatTrees

theorem compatible_iff_wordDelta (u v : Word) :
    compatible u v ↔ wordDelta v u ≤ 1 ∧
      (wordDelta u v = 2 → wordDelta v u = 0) := by
  constructor
  · intro h
    constructor
    · have hb := wordDelta_le_two v u
      by_contra! hn
      have he : wordDelta v u = 2 := by omega
      obtain ⟨i,hi,hj,h0,h2⟩ := (wordDelta_two_iff_common v u).mp he
      exact h.1 i hj hi ⟨h2,h0⟩
    · intro h2
      obtain ⟨i,hi,hj,h0,hr⟩ := (wordDelta_two_iff_common u v).mp h2
      apply (wordDelta_zero_iff_common v u).mpr
      intro j hjv hju
      exact h.2 i hi hj h0 hr j hju hjv
  · rintro ⟨h1,h2⟩
    constructor
    · intro i hi hj hh
      have he := (wordDelta_two_iff_common v u).mpr ⟨i,hj,hi,hh.2,hh.1⟩
      omega
    · intro i hi hj h0 hr j hju hjv
      exact (wordDelta_zero_iff_common v u).mp
        (h2 ((wordDelta_two_iff_common u v).mpr ⟨i,hi,hj,h0,hr⟩)) j hjv hju

theorem coordLE_iff_wordDelta {u v : Word} (hlen : u.length = v.length) :
    coordLE u v ↔ wordDelta v u = 0 := by
  rw [wordDelta_zero_iff_common]
  exact ⟨fun h i _ hi => h.2 i hi,
    fun h => ⟨hlen,fun i hi => h i (by omega) hi⟩⟩

theorem compatible_prec_iff_wordDelta {u v : Word} (h : compatible u v) :
    wordPrec u v ↔ wordDelta u v = 2 := by
  constructor
  · rintro ⟨i,hi,hj,h0,h2,_⟩
    exact (wordDelta_two_iff_common u v).mpr ⟨i,hi,hj,h0,h2⟩
  · intro h2
    obtain ⟨i,hi,hj,h0,hr⟩ := (wordDelta_two_iff_common u v).mp h2
    refine ⟨i,hi,hj,h0,hr,?_⟩
    intro j hj'
    exact h.2 i hi hj h0 hr j (by omega) (by omega)

/-- Both directed distances being zero separates words of equal length. -/
theorem equal_of_zero_distances {u v : Word} (hlen : u.length = v.length)
    (h : wordDelta u v = 0) (h' : wordDelta v u = 0) : u = v :=
  coordLE_antisymm ((coordLE_iff_wordDelta hlen).mpr h')
    ((coordLE_iff_wordDelta hlen.symm).mpr h)

/-- Lex comparison is either proper prefix or a witness of a strict
increase following a weakly increasing prefix. -/
theorem lexLT_prefix_or_witness {u v : Word} (h : lexLT u v) :
    (u <+: v ∧ u ≠ v) ∨
      ∃ i : Nat, i < u.length ∧ i < v.length ∧ coord u i < coord v i ∧
        ∀ j < i, coord u j ≤ coord v j := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact False.elim (lexLT_ne h rfl)
    | cons b v => exact Or.inl ⟨List.nil_prefix,by simp⟩
  | cons a u ih =>
    cases v with
    | nil => cases h
    | cons b v =>
      change List.Lex (fun a b : Letter => a.val < b.val) (a::u) (b::v) at h
      rcases List.cons_lex_cons_iff.mp h with hlt | ⟨he,ht⟩
      · exact Or.inr ⟨0,by simp,by simp,by simpa using hlt,fun j hj => by omega⟩
      · subst b
        rcases ih ht with ⟨hp,hn⟩ | ⟨i,hi,hj,hd,ha⟩
        · exact Or.inl ⟨List.cons_prefix_cons.mpr ⟨rfl,hp⟩,
            fun e => hn (List.cons.inj e).2⟩
        · refine Or.inr ⟨i+1,by simpa using hi,by simpa using hj,
            by simpa using hd,?_⟩
          intro j hj'
          cases j with
          | zero => simp
          | succ j => simpa using ha j (by omega)

theorem lexLT_of_proper_prefix {u v : Word} (h : u <+: v) (hne : u ≠ v) :
    lexLT u v := by
  obtain ⟨w,rfl⟩ := h
  cases w with
  | nil => exact False.elim (hne (by simp))
  | cons c w =>
    induction u with
    | nil => exact List.Lex.nil
    | cons a u ih =>
      exact List.Lex.cons (ih (by
        intro he
        apply hne
        exact congrArg (List.cons a) he))

theorem lexLT_trichotomy (u v : Word) : lexLT u v ∨ u = v ∨ lexLT v u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b v => exact Or.inl List.Lex.nil
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons b v =>
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact Or.inl (List.Lex.rel h)
      · have he : a = b := Fin.ext h
        subst b
        rcases ih v with hh | hh | hh
        · exact Or.inl (List.Lex.cons hh)
        · exact Or.inr (Or.inl (congrArg (List.cons a) hh))
        · exact Or.inr (Or.inr (List.Lex.cons hh))
      · exact Or.inr (Or.inr (List.Lex.rel h))

/-- Prefix distances give a second comparison criterion, for lex order. -/
theorem lexLT_iff_prefixDistances (u v : Word) :
    lexLT u v ↔ (u <+: v ∧ u ≠ v) ∨
      ∃ k : Nat, k ≤ u.length ∧ k ≤ v.length ∧
        0 < (prefixDistances u v k).1 ∧ (prefixDistances u v k).2 = 0 := by
  constructor
  · intro h
    rcases lexLT_prefix_or_witness h with hp | ⟨i,hi,hj,hd,ha⟩
    · exact Or.inl hp
    · have hu : (u.take (i+1)).length = i+1 := by simp [show i+1 ≤ u.length by omega]
      have hv : (v.take (i+1)).length = i+1 := by simp [show i+1 ≤ v.length by omega]
      refine Or.inr ⟨i+1,by omega,by omega,?_,?_⟩
      · change 0 < wordDelta (u.take (i+1)) (v.take (i+1))
        have h := wordDelta_coordinate (u := u.take (i+1)) (v := v.take (i+1))
          (i := i) (by omega) (by omega)
        rw [coord_take _ (by omega : i < i+1),coord_take _ (by omega : i < i+1)] at h
        omega
      · change wordDelta (v.take (i+1)) (u.take (i+1)) = 0
        apply (wordDelta_zero_iff_common _ _).mpr
        intro j hjv hju
        have hji : j < i+1 := by omega
        rw [coord_take _ hji,coord_take _ hji]
        by_cases h : j < i
        · exact ha j h
        · have he : j = i := by omega
          rw [he]
          exact hd.le
  · rintro (⟨hp,hn⟩ | ⟨k,hku,hkv,hpos,hzero⟩)
    · exact lexLT_of_proper_prefix hp hn
    · change 0 < wordDelta (u.take k) (v.take k) at hpos
      change wordDelta (v.take k) (u.take k) = 0 at hzero
      have hu : (u.take k).length = k := by simp [hku]
      have hv : (v.take k).length = k := by simp [hkv]
      have he : ∃ i : Nat, i < k ∧ coord u i < coord v i := by
        by_contra! h
        have hz : wordDelta (u.take k) (v.take k) = 0 := by
          apply (wordDelta_zero_iff_common _ _).mpr
          intro i hi hj
          have hik : i < k := by omega
          rw [coord_take _ hik,coord_take _ hik]
          exact h i hik
        omega
      obtain ⟨i,hi,hd⟩ := he
      apply lexLT_of_witness (by omega : i < u.length) (by omega : i < v.length) hd
      intro j hj
      have h := (wordDelta_zero_iff_common _ _).mp hzero j (by omega) (by omega)
      rw [coord_take _ (by omega : j < k),coord_take _ (by omega : j < k)] at h
      exact h

theorem lexLT_extend_prefix {u v U V : Word} (hlen : u.length = v.length)
    (h : lexLT u v) (hu : u <+: U) (hv : v <+: V) : lexLT U V := by
  rcases lexLT_prefix_or_witness h with ⟨hp,hn⟩ | ⟨i,hi,hj,hd,ha⟩
  · exact False.elim (hn (hp.eq_of_length hlen))
  · have hU := hu.length_le
    have hV := hv.length_le
    apply lexLT_of_witness (by omega : i < U.length) (by omega : i < V.length)
    · rwa [← coord_prefix hu hi,← coord_prefix hv hj]
    · intro j hj'
      rw [← coord_prefix hu (by omega : j < u.length),
        ← coord_prefix hv (by omega : j < v.length)]
      exact ha j hj'

theorem lexLT_reflect_prefix {u v U V : Word} (hlen : u.length = v.length)
    (hne : u ≠ v) (h : lexLT U V) (hu : u <+: U) (hv : v <+: V) : lexLT u v := by
  rcases lexLT_trichotomy u v with ht | he | ht
  · exact ht
  · exact False.elim (hne he)
  · exact False.elim (lexLT_asymm h (lexLT_extend_prefix hlen.symm ht hv hu))

theorem wordDelta_take_common (u v : Word) {k : Nat}
    (hk : k = min u.length v.length) :
    wordDelta (u.take k) (v.take k) = wordDelta u v := by
  have hu : k ≤ u.length := by rw [hk]; exact min_le_left _ _
  have hv : k ≤ v.length := by rw [hk]; exact min_le_right _ _
  unfold wordDelta
  simp only [List.length_take,Nat.min_eq_left hu,Nat.min_eq_left hv,min_self]
  apply Finset.sup_congr (by rw [hk])
  intro i hi
  have h : i < k := by rw [hk]; exact Finset.mem_range.mp hi
  rw [coord_take _ h,coord_take _ h]

namespace RootedWord

variable {A : Set Word} [Finite A] [Nonempty A]

theorem shape_reflect_prefix (F : AmbientShape (A := A)) (x y : RootedWord A)
    (h : F x ≤ F y) : x ≤ y := by
  have hlen := (le_iff.mp h).2.length_le
  have hxy : x.tail.length ≤ y.tail.length := by
    by_contra! hh
    have ht := shape_level_strict F hh
    omega
  let z := cut y x.tail.length
  have hz : z.tail.length = x.tail.length := cut_length y hxy
  have hFz : F z ≤ F y := F.map_le_of_le (cut_le y _)
  have he : (F z).tail.length = (F x).tail.length := shape_level_eq F hz
  have hh : F x = F z := by
    apply RootedWord.ext
    · exact (le_iff.mp h).1.trans (le_iff.mp hFz).1.symm
    · exact (List.prefix_of_prefix_length_le (le_iff.mp h).2 (le_iff.mp hFz).2
        he.ge).eq_of_length he.symm
  have hxz : x = z := F.injective hh
  rw [hxz]
  exact cut_le y _

theorem isometric_lex_iff {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (x y : RootedWord A) :
    lexLT (F x).absolute (F y).absolute ↔ lexLT x.absolute y.absolute := by
  rw [lexLT_iff_prefixDistances,lexLT_iff_prefixDistances]
  constructor
  · rintro (⟨hp,hn⟩ | ⟨k,hx,hy,hpos,hzero⟩)
    · refine Or.inl ⟨(absolute_prefix hl x y).mp
          (shape_reflect_prefix F x y ((absolute_prefix hl (F x) (F y)).mpr hp)),?_⟩
      intro he
      exact hn (congrArg (fun z : RootedWord A => (F z).absolute) (absolute_injective hl he))
    · obtain ⟨j,hjx,hjy,he⟩ := target_prefixDistances hl F hF x y k hx hy
      rw [he] at hpos hzero
      exact Or.inr ⟨j,hjx,hjy,hpos,hzero⟩
  · rintro (⟨hp,hn⟩ | ⟨k,hx,hy,hpos,hzero⟩)
    · refine Or.inl ⟨(absolute_prefix hl (F x) (F y)).mp
          (F.map_le_of_le ((absolute_prefix hl x y).mpr hp)),?_⟩
      intro he
      exact hn (congrArg absolute (F.injective (absolute_injective hl he)))
    · obtain ⟨j,hjx,hjy,he⟩ := source_prefixDistances hl F hF x y k hx hy
      rw [← he] at hpos hzero
      exact Or.inr ⟨j,hjx,hjy,hpos,hzero⟩

theorem isometric_wordDelta {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (x y : RootedWord A) :
    wordDelta (F x).absolute (F y).absolute = wordDelta x.absolute y.absolute := by
  let r := min x.tail.length y.tail.length
  have hrx : r ≤ x.tail.length := min_le_left _ _
  have hry : r ≤ y.tail.length := min_le_right _ _
  have h := cut_pair_distances hl F hF x y hrx hry (j := imageHeight F r)
    le_rfl (fun i hi => imageHeight_mono F hi)
  have hxl := absolute_length hl x
  have hyl := absolute_length hl y
  have hFx := absolute_length hl (F x)
  have hFy := absolute_length hl (F y)
  have hmin : l+r = min x.absolute.length y.absolute.length := by
    dsimp [r]
    omega
  have hminF : l+imageHeight F r = min (F x).absolute.length (F y).absolute.length := by
    rcases le_total x.tail.length y.tail.length with hxy | hyx
    · have hFxy := (imageHeight_mono F).monotone hxy
      rw [imageHeight_eq F x,imageHeight_eq F y] at hFxy
      dsimp [r]
      rw [min_eq_left hxy,imageHeight_eq F x]
      omega
    · have hFyx := (imageHeight_mono F).monotone hyx
      rw [imageHeight_eq F y,imageHeight_eq F x] at hFyx
      dsimp [r]
      rw [min_eq_right hyx,imageHeight_eq F y]
      omega
  have hp := congrArg Prod.fst h
  change wordDelta ((F x).absolute.take (l+imageHeight F r))
    ((F y).absolute.take (l+imageHeight F r)) =
      wordDelta (x.absolute.take (l+r)) (y.absolute.take (l+r)) at hp
  rw [wordDelta_take_common _ _ hminF,wordDelta_take_common _ _ hmin] at hp
  exact hp

theorem isometric_compatible_iff {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (x y : RootedWord A) :
    compatible (F x).absolute (F y).absolute ↔ compatible x.absolute y.absolute := by
  rw [compatible_iff_wordDelta,compatible_iff_wordDelta,
    isometric_wordDelta hl F hF x y,isometric_wordDelta hl F hF y x]

end RootedWord
end PosetDiariesFatTrees
