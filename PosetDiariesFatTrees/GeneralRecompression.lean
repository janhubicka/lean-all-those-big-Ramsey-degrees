import PosetDiariesFatTrees.GeneralPairCompression

/-! The level isomorphism between a restricted family and the
image of that family under compression of a larger family.
The source family need not be compatible or a diary. -/
namespace PosetDiariesFatTrees

noncomputable def compressionHeight (S : Set Word) : Nat → Nat
  | 0 => 0
  | n+1 => compressionHeight S n + (@ite Nat (Interesting S n) (Classical.propDecidable _) 1 0)

theorem compressionHeight_succ (S : Set Word) (n : Nat) :
    compressionHeight S (n+1) =
      compressionHeight S n + (@ite Nat (Interesting S n) (Classical.propDecidable _) 1 0) := rfl

theorem compressionHeight_mono (S : Set Word) : Monotone (compressionHeight S) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [compressionHeight_succ]
  omega

theorem compressionHeight_lt_of_interesting {S : Set Word} {n m : Nat}
    (h : Interesting S n) (hnm : n < m) :
    compressionHeight S n < compressionHeight S m := by
  calc
    compressionHeight S n < compressionHeight S (n+1) := by
      rw [compressionHeight_succ,if_pos h]
      omega
    _ ≤ compressionHeight S m := compressionHeight_mono S (Nat.succ_le_of_lt hnm)

theorem shape_length_eq_height (S : Set Word) (w : Word) :
    (shape S w).length = compressionHeight S w.length := by
  classical
  have h (n : Nat) : ∀ w : Word, w.length = n →
      (shape S w).length = compressionHeight S n := by
    induction n with
    | zero =>
      intro w hw
      rw [List.length_eq_zero_iff.mp hw]
      rfl
    | succ n ih =>
      intro w hw
      have hlt : n < w.length := by omega
      have he := take_succ_letter w hlt
      rw [List.take_of_length_le (by omega : w.length ≤ n+1)] at he
      have hlen : (w.take n).length = n := by simp [show n ≤ w.length by omega]
      have hi := ih (w.take n) hlen
      calc
        (shape S w).length = (shape S (w.take n ++ [letterAt w n])).length :=
          congrArg (fun v : Word => (shape S v).length) he
        _ = compressionHeight S (n+1) := by
          unfold shape at hi ⊢
          rw [relativeShape_append_letter,hlen,compressionHeight_succ]
          by_cases hI : Interesting S n
          · simp [hI,hi]
          · simp [hI,hi]
  exact h _ w rfl

theorem shape_take_eq_height (S : Set Word) (w : Word) {n : Nat}
    (hn : n ≤ w.length) :
    (shape S w).take (compressionHeight S n) = shape S (w.take n) := by
  have hp := relativeShape_prefix (S := S) (l := 0) (List.take_prefix n w)
  change shape S (w.take n) <+: shape S w at hp
  have he := List.prefix_iff_eq_take.mp hp
  rw [shape_length_eq_height,show (w.take n).length = n by simp [hn]] at he
  exact he.symm

theorem shorter_leaf_height {S : Set Word} {w : Word} (hw : w ∈ S)
    {n : Nat} (hn : w.length < n) :
    (shape S w).length < compressionHeight S n := by
  rw [shape_length_eq_height]
  exact compressionHeight_lt_of_interesting (leaf_interesting hw) hn

/-- The actual prefix level of the compressed restricted family is
the compressed image of its original prefix level. A leaf ending
before n cannot contribute, since its terminal coordinate is
retained in the larger family. -/
theorem level_compression_image {S Z : Set Word} (hZ : Z ⊆ S) (n : Nat) :
    level (shape S '' Z) (compressionHeight S n) = shape S '' level Z n := by
  ext w
  constructor
  · rintro ⟨⟨v,⟨u,hu,rfl⟩,hp⟩,hlen⟩
    have hle := hp.length_le
    rw [hlen] at hle
    have hn : n ≤ u.length := by
      by_contra! h
      have h' := shorter_leaf_height (hZ hu) h
      omega
    have he := List.prefix_iff_eq_take.mp hp
    rw [hlen,shape_take_eq_height S u hn] at he
    exact ⟨u.take n,prefix_level_of_leaf hu hn,he.symm⟩
  · rintro ⟨u,⟨⟨v,hv,hp⟩,hlen⟩,rfl⟩
    refine ⟨⟨shape S v,⟨v,hv,rfl⟩,relativeShape_prefix hp⟩,?_⟩
    rw [shape_length_eq_height,hlen]

theorem level_subset_of_family_subset {S Z : Set Word} (hZ : Z ⊆ S) (n : Nat) :
    level Z n ⊆ level S n := by
  rintro u ⟨⟨v,hv,hp⟩,hlen⟩
  exact ⟨⟨v,hZ hv,hp⟩,hlen⟩

noncomputable def compressedLevelIso {S Z : Set Word} (hZ : Z ⊆ S) (n : Nat) :
    LevelIso (level Z n) (level (shape S '' Z) (compressionHeight S n)) := by
  let f (x : level Z n) : level (shape S '' Z) (compressionHeight S n) :=
    ⟨shape S x.val,by rw [level_compression_image hZ]; exact ⟨x.val,x.property,rfl⟩⟩
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact compression_level_injOn S 0 n
      (level_subset_of_family_subset hZ n x.property)
      (level_subset_of_family_subset hZ n y.property)
      (congrArg (fun z : level (shape S '' Z) (compressionHeight S n) => z.val) he)
  have hsurj : Function.Surjective f := by
    intro y
    have hm : y.val ∈ shape S '' level Z n :=
      (level_compression_image hZ n).le y.property
    obtain ⟨x,hx,he⟩ := hm
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hr (x y : level Z n) : PairRelations x.val y.val (f x).val (f y).val :=
    compressed_level_relations 0 n (level_subset_of_family_subset hZ n x.property)
      (level_subset_of_family_subset hZ n y.property)
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,
    fun x y => (hr x y).lex,fun x y => (hr x y).prec,fun x y => (hr x y).coord⟩

/-- A boring level of the larger family is boring for every
subfamily. The parent's bijection restricts to the surviving
prefixes, because no leaf occurs at that level. -/
theorem boring_subset {S Z : Set Word} (hZ : Z ⊆ S) {n : Nat}
    (hb : ¬ Interesting S n) : ¬ Interesting Z n := by
  classical
  have hn : ¬ ∃ w ∈ S, w.length = n := fun h => hb (Or.inr (Or.inr h))
  have hnZ : ¬ ∃ w ∈ Z, w.length = n := by
    rintro ⟨w,hw,hlen⟩
    exact hn ⟨w,hZ hw,hlen⟩
  have hiso : Nonempty (LevelIso (level S n) (level S (n+1))) := by
    by_contra h
    exact hb (Or.inl h)
  obtain ⟨e⟩ := hiso
  let j (x : level Z (n+1)) : level S (n+1) :=
    ⟨x.val,level_subset_of_family_subset hZ _ x.property⟩
  have hi : Function.Injective (levelParent Z n) := by
    intro x y he
    have h : levelParent S n (j x) = levelParent S n (j y) :=
      Subtype.ext (congrArg (fun z : level Z n => z.val) he)
    have he' : e.equiv.symm (j x) = e.equiv.symm (j y) :=
      (boring_parent_eq e hn (j x)).symm.trans
        (h.trans (boring_parent_eq e hn (j y)))
    exact Subtype.ext (congrArg (fun z : level S (n+1) => z.val) (e.equiv.symm.injective he'))
  let E := Equiv.ofBijective (levelParent Z n) ⟨hi,levelParent_surjective hnZ⟩
  have hr (x y : level Z (n+1)) :
      PairRelations x.val y.val (E x).val (E y).val :=
    boring_relations hb (j x) (j y)
  let I : LevelIso (level Z (n+1)) (level Z n) :=
    ⟨E,fun x y => (hr x y).lex,fun x y => (hr x y).prec,fun x y => (hr x y).coord⟩
  intro h
  rcases h with h | h | h
  · exact h ⟨I.symm⟩
  · obtain ⟨u,hu,v,hv,hbad,hgood⟩ := h
    exact hbad ((hr ⟨u,hu⟩ ⟨v,hv⟩).compatible.mpr hgood)
  · exact hnZ h

theorem leaf_at_compressionHeight {S Z : Set Word} (hZ : Z ⊆ S)
    {n : Nat} (hI : Interesting S n) :
    (∃ w ∈ shape S '' Z, w.length = compressionHeight S n) ↔
      ∃ w ∈ Z, w.length = n := by
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,hlen⟩
    rw [shape_length_eq_height] at hlen
    have he : w.length = n := by
      rcases lt_trichotomy w.length n with h | h | h
      · have h' := compressionHeight_lt_of_interesting (leaf_interesting (hZ hw)) h
        omega
      · exact h
      · have h' := compressionHeight_lt_of_interesting hI h
        omega
    exact ⟨w,hw,he⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨shape S w,⟨w,hw,rfl⟩,shape_length_eq_height S w⟩

/-- At every retained coordinate the interesting-level predicate
of a subfamily is exactly the predicate in its compressed image.
The second disjunct is compared on both consecutive levels via
the same parent, not merely by an abstract level isomorphism. -/
theorem interesting_at_compressionHeight {S Z : Set Word} (hZ : Z ⊆ S)
    {n : Nat} (hI : Interesting S n) :
    Interesting Z n ↔ Interesting (shape S '' Z) (compressionHeight S n) := by
  let k := compressionHeight S n
  have hk : compressionHeight S (n+1) = k+1 := by
    rw [compressionHeight_succ,if_pos hI]
  let e := compressedLevelIso hZ n
  let f := compressedLevelIso hZ (n+1)
  have hIso : Nonempty (LevelIso (level Z n) (level Z (n+1))) ↔
      Nonempty (LevelIso (level (shape S '' Z) k) (level (shape S '' Z) (k+1))) := by
    rw [← hk]
    exact levelIso_nonempty_congr e f
  have hpair (u v : level Z (n+1)) :
      CompatiblePair u.val v.val ↔ CompatiblePair (shape S u.val) (shape S v.val) :=
    (compressed_level_relations 0 _ (level_subset_of_family_subset hZ _ u.property)
      (level_subset_of_family_subset hZ _ v.property)).compatible
  have hparent (u : level Z (n+1)) :
      (shape S u.val).take k = shape S (u.val.take n) :=
    shape_take_eq_height S u.val (by rw [u.property.2]; omega)
  have hp (u v : level Z (n+1)) :
      CompatiblePair (u.val.take n) (v.val.take n) ↔
        CompatiblePair ((shape S u.val).take k) ((shape S v.val).take k) := by
    rw [hparent u,hparent v]
    exact (compressed_level_relations 0 n
      (level_subset_of_family_subset hZ _ (levelParent Z n u).property)
      (level_subset_of_family_subset hZ _ (levelParent Z n v).property)).compatible
  have hnew : (∃ u ∈ level Z (n+1), ∃ v ∈ level Z (n+1),
      ¬ CompatiblePair u v ∧ CompatiblePair (u.take n) (v.take n)) ↔
      ∃ u ∈ level (shape S '' Z) (k+1), ∃ v ∈ level (shape S '' Z) (k+1),
        ¬ CompatiblePair u v ∧ CompatiblePair (u.take k) (v.take k) := by
    rw [← hk,level_compression_image hZ]
    constructor
    · rintro ⟨u,hu,v,hv,hbad,hgood⟩
      exact ⟨shape S u,⟨u,hu,rfl⟩,shape S v,⟨v,hv,rfl⟩,
        fun hh => hbad ((hpair ⟨u,hu⟩ ⟨v,hv⟩).mpr hh),
        (hp ⟨u,hu⟩ ⟨v,hv⟩).mp hgood⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,hbad,hgood⟩
      exact ⟨u,hu,v,hv,fun hh => hbad ((hpair ⟨u,hu⟩ ⟨v,hv⟩).mp hh),
        (hp ⟨u,hu⟩ ⟨v,hv⟩).mpr hgood⟩
  unfold Interesting
  exact or_congr hIso.not (or_congr hnew (leaf_at_compressionHeight hZ hI).symm)

theorem general_shape_subset_transfer {S Z : Set Word} (hZ : Z ⊆ S)
    (w : Word) (hw : w ∈ Z) :
    shape (shape S '' Z) (shape S w) = shape Z w := by
  classical
  have h (n : Nat) (hn : n ≤ w.length) :
      shape (shape S '' Z) (shape S (w.take n)) = shape Z (w.take n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlt : n < w.length := by omega
      have hl : (w.take n).length = n := by simp [hlt.le]
      have hlen : (shape S (w.take n)).length = compressionHeight S n := by
        rw [shape_length_eq_height,hl]
      have hh := ih hlt.le
      rw [take_succ_letter w hlt]
      change shape (shape S '' Z) (relativeShape S 0 (w.take n ++ [letterAt w n])) =
        relativeShape Z 0 (w.take n ++ [letterAt w n])
      rw [relativeShape_append_letter,relativeShape_append_letter,hl]
      by_cases hI : Interesting S n
      · have hkeep : n < 0 ∨ Interesting S n := Or.inr hI
        rw [if_pos hkeep]
        change relativeShape (shape S '' Z) 0 (shape S (w.take n) ++ [letterAt w n]) = _
        rw [relativeShape_append_letter,hlen]
        by_cases hz : Interesting Z n
        · have hz' := (interesting_at_compressionHeight hZ hI).mp hz
          rw [if_pos (show n < 0 ∨ Interesting Z n from Or.inr hz),
            if_pos (show compressionHeight S n < 0 ∨
              Interesting (shape S '' Z) (compressionHeight S n) from Or.inr hz')]
          exact congrArg (fun t : Word => t ++ [letterAt w n]) hh
        · have hz' : ¬ Interesting (shape S '' Z) (compressionHeight S n) :=
            fun h => hz ((interesting_at_compressionHeight hZ hI).mpr h)
          rw [if_neg (show ¬ (n < 0 ∨ Interesting Z n) from
              fun h => h.elim (Nat.not_lt_zero _) hz),
            if_neg (show ¬ (compressionHeight S n < 0 ∨
              Interesting (shape S '' Z) (compressionHeight S n)) from
              fun h => h.elim (Nat.not_lt_zero _) hz')]
          exact hh
      · have hz := boring_subset hZ hI
        rw [if_neg (show ¬ (n < 0 ∨ Interesting S n) from
            fun h => h.elim (Nat.not_lt_zero _) hI),
          if_neg (show ¬ (n < 0 ∨ Interesting Z n) from
            fun h => h.elim (Nat.not_lt_zero _) hz)]
        exact hh
  have he := h w.length le_rfl
  rwa [List.take_of_length_le le_rfl] at he

end PosetDiariesFatTrees
