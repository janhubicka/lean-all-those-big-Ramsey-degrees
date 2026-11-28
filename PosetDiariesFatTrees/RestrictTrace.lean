import PosetDiariesFatTrees.TraceCompressionDiary
import PosetDiariesFatTrees.StepTransport

/-! A step with one child per parent is boring if it creates no
new resolved pair. Compatible ordered pairs have exactly three
possible directed-distance patterns, and a resolved pair cannot
change its pattern while compatibility is preserved. -/
namespace PosetDiariesFatTrees

theorem lex_distance_pos {u v : Word} (hlen : u.length = v.length)
    (hlex : lexLT u v) : 0 < wordDelta u v := by
  rcases lexLT_prefix_or_witness hlex with ⟨hp,hn⟩ | ⟨i,hi,hj,hlt,_⟩
  · exact False.elim (hn (hp.eq_of_length hlen))
  · have h := wordDelta_coordinate hi hj
    omega

theorem distance_preserved_of_no_new {u v U V : Word}
    (hlen : u.length = v.length) (hlen' : U.length = V.length)
    (hp : u <+: U) (hq : v <+: V)
    (hlex : lexLT u v) (hc : compatible u v) (hc' : compatible U V)
    (h : Resolved U V → Resolved u v) :
    wordDelta u v = wordDelta U V ∧ wordDelta v u = wordDelta V U := by
  have h₁ := wordDelta_prefix_le hp hq
  have h₂ := wordDelta_prefix_le hq hp
  have h₃ := lex_distance_pos hlen hlex
  have h₄ := lex_distance_pos hlen' (lexLT_extend_prefix hlen hlex hp hq)
  have h₅ := wordDelta_le_two u v
  have h₆ := wordDelta_le_two U V
  obtain ⟨h₇,h₈⟩ := (compatible_iff_wordDelta _ _).mp hc
  obtain ⟨h₉,h₁₀⟩ := (compatible_iff_wordDelta _ _).mp hc'
  unfold Resolved at h
  omega

theorem boring_of_parent_bijective {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible S)
    (hparent : Function.Bijective (levelParent S n))
    (hleaf : ¬ ∃ w ∈ S, w.length = n)
    (hnew : ∀ x y : level S (n+1), lexLT x.val y.val →
      Resolved x.val y.val → Resolved (x.val.take n) (y.val.take n)) :
    ¬ Interesting S n := by
  classical
  let E := Equiv.ofBijective (levelParent S n) hparent
  have hprefix (x : level S (n+1)) : (E x).val <+: x.val := List.take_prefix _ _
  have hlex (x y : level S (n+1)) :
      lexLT x.val y.val ↔ lexLT (E x).val (E y).val := by
    constructor
    · intro h
      have hn : (E x).val ≠ (E y).val := fun he =>
        lexLT_ne h (congrArg Subtype.val (E.injective (Subtype.ext he)))
      exact lexLT_reflect_prefix ((E x).property.2.trans (E y).property.2.symm)
        hn h (hprefix x) (hprefix y)
    · intro h
      exact lexLT_extend_prefix ((E x).property.2.trans (E y).property.2.symm)
        h (hprefix x) (hprefix y)
  have hdist (x y : level S (n+1)) :
      wordDelta (E x).val (E y).val = wordDelta x.val y.val := by
    rcases lexLT_trichotomy x.val y.val with h | h | h
    · exact (distance_preserved_of_no_new
        ((E x).property.2.trans (E y).property.2.symm)
        (x.property.2.trans y.property.2.symm) (hprefix x) (hprefix y)
        ((hlex x y).mp h)
        (compatible_level hc n _ (E x).property _ (E y).property ((hlex x y).mp h))
        (compatible_level hc (n+1) _ x.property _ y.property h)
        (hnew x y h)).1
    · have he : x = y := Subtype.ext h
      subst y
      rw [wordDelta_self,wordDelta_self]
    · exact (distance_preserved_of_no_new
        ((E y).property.2.trans (E x).property.2.symm)
        (y.property.2.trans x.property.2.symm) (hprefix y) (hprefix x)
        ((hlex y x).mp h)
        (compatible_level hc n _ (E y).property _ (E x).property ((hlex y x).mp h))
        (compatible_level hc (n+1) _ y.property _ x.property h)
        (hnew y x h)).2
  let e : LevelIso (level S (n+1)) (level S n) :=
    { equiv := E
      lex_iff := hlex
      prec_iff := by
        intro x y
        by_cases h : lexLT x.val y.val
        · rw [compatible_prec_iff_wordDelta
            (compatible_level hc (n+1) _ x.property _ y.property h),
            compatible_prec_iff_wordDelta
            (compatible_level hc n _ (E x).property _ (E y).property ((hlex x y).mp h)),
            hdist]
        · exact ⟨fun hp => False.elim (h (wordPrec_lexLT hp)),
            fun hp => False.elim (h ((hlex x y).mpr (wordPrec_lexLT hp)))⟩
      coord_iff := by
        intro x y
        rw [coordLE_iff_wordDelta (x.property.2.trans y.property.2.symm),
          coordLE_iff_wordDelta ((E x).property.2.trans (E y).property.2.symm),
          hdist] }
  intro hI
  rcases (interesting_iff_of_compatible hc n).mp hI with h | h
  · exact h ⟨e.symm⟩
  · exact hleaf h

theorem level_mono_set {Z S : Set Word} (h : Z ⊆ S) (n : Nat) :
    level Z n ⊆ level S n := by
  rintro u ⟨⟨v,hv,hp⟩,hl⟩
  exact ⟨⟨v,h hv,hp⟩,hl⟩

theorem antichain_mono_set {Z S : Set Word} (h : Z ⊆ S) (ha : PrefixAntichain S) :
    PrefixAntichain Z := fun u hu v hv hp => ha u (h hu) v (h hv) hp

theorem compatible_mono_set {Z S : Set Word} (h : Z ⊆ S) (hc : PairwiseCompatible S) :
    PairwiseCompatible Z := fun u hu v hv hp => hc u (h hu) v (h hv) hp

theorem no_leaf_mono_set {Z S : Set Word} (h : Z ⊆ S) {n : Nat}
    (hn : ¬ ∃ w ∈ S, w.length = n) :
    ¬ ∃ w ∈ Z, w.length = n := by
  rintro ⟨w,hw,hl⟩
  exact hn ⟨w,h hw,hl⟩

theorem restricted_boring {Z S : Set Word} (h : Z ⊆ S)
    (hc : PairwiseCompatible S) {n : Nat} (hn : ¬ Interesting S n) :
    ¬ Interesting Z n := by
  have hleaf : ¬ ∃ w ∈ S, w.length = n :=
    fun h => hn (Or.inr (Or.inr h))
  have hiso : Nonempty (LevelIso (level S n) (level S (n+1))) := by
    by_contra h
    exact hn (Or.inl h)
  obtain ⟨e⟩ := hiso
  have hi : Function.Injective (levelParent S n) := by
    intro x y he
    apply e.equiv.symm.injective
    rw [← boring_parent_eq e hleaf x,← boring_parent_eq e hleaf y,he]
  have hleafZ := no_leaf_mono_set h hleaf
  have hiZ : Function.Injective (levelParent Z n) := by
    intro x y he
    let x' : level S (n+1) := ⟨x.val,level_mono_set h _ x.property⟩
    let y' : level S (n+1) := ⟨y.val,level_mono_set h _ y.property⟩
    have he' : levelParent S n x' = levelParent S n y' :=
      Subtype.ext (congrArg (fun z : level Z n => z.val) he)
    exact Subtype.ext (congrArg (fun z : level S (n+1) => z.val) (hi he'))
  apply boring_of_parent_bijective (compatible_mono_set h hc)
    ⟨hiZ,levelParent_surjective hleafZ⟩ hleafZ
  intro x y _ hr
  exact traceStep_no_new hc (show traceStep S n none from hn)
    (by decide) (by decide)
    ⟨x.val,level_mono_set h _ x.property⟩
    ⟨y.val,level_mono_set h _ y.property⟩ hr

/-- Restrict an append step, allowing exactly the distinguished
leaf to be absent. The equality uses actual parent incidence,
not just the inclusion of two prefix levels. -/
theorem restrict_appendBy {Z S D : Set Word} {n : Nat}
    (h : Z ⊆ S) (ha : PrefixAntichain S)
    (hD : D ⊆ level S n) (f : Word → Letter)
    (he : level S (n+1) = appendBy D f) :
    level Z (n+1) = appendBy (level Z n ∩ D) f := by
  ext w
  constructor
  · intro hw
    obtain ⟨v,hv,hvw⟩ := he.le (level_mono_set h _ hw)
    have htake : w.take n = v := by
      rw [← hvw,← (hD hv).2,List.take_append_of_le_length le_rfl,
        List.take_of_length_le le_rfl]
    let x : level Z (n+1) := ⟨w,hw⟩
    have hx := (levelParent Z n x).property
    change w.take n ∈ level Z n at hx
    rw [htake] at hx
    exact ⟨v,⟨hx,hv⟩,hvw⟩
  · rintro ⟨v,⟨hv,hvD⟩,rfl⟩
    have hchild : v ++ [f v] ∈ level S (n+1) := he.ge ⟨v,hvD,rfl⟩
    have hn : v ∉ S := by
      intro hvS
      exact ((leaf_iff_no_child ha (hD hvD)).mp hvS)
        ⟨v ++ [f v],hchild,List.prefix_append _ _⟩
    have hvZ : v ∉ Z := fun hvZ => hn (h hvZ)
    have hex : ∃ u ∈ level Z (n+1), v <+: u := by
      by_contra hn'
      exact hvZ ((leaf_iff_no_child (antichain_mono_set h ha) hv).mpr hn')
    obtain ⟨u,hu,hp⟩ := hex
    obtain ⟨p,hpD,hpu⟩ := he.le (level_mono_set h _ hu)
    have hpv : p = v := by
      have hp' : p <+: u := hpu ▸ List.prefix_append p [f p]
      have hlen : p.length = v.length := (hD hpD).2.trans hv.2.symm
      exact (List.prefix_of_prefix_length_le hp' hp hlen.le).eq_of_length hlen
    subst p
    rwa [hpu]

theorem restricted_leaf_step {Z S : Set Word} (h : Z ⊆ S)
    (ha : PrefixAntichain S) (hc : PairwiseCompatible S)
    {n : Nat} (hs : leafEvent (level S n) (level S (n+1))) :
    ∃ e : Option DiaryEvent, traceStep Z n e := by
  obtain ⟨w,hw,hrelated,he⟩ := hs
  have hz := restrict_appendBy h ha (fun u hu => hu.1) (fun _ => 1) he
  by_cases hwZ : w ∈ level Z n
  · refine ⟨some .leaf,w,hwZ,?_ ,?_⟩
    · intro u hu hne
      exact hrelated u (level_mono_set h _ hu) hne
    · have heq : level Z n ∩ (level S n \ {w}) = level Z n \ {w} := by
        ext u
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h' => ⟨h'.1,level_mono_set h _ h'.1,h'.2⟩⟩
      rwa [heq] at hz
  · have heq : level Z n ∩ (level S n \ {w}) = level Z n := by
      ext u
      refine ⟨And.left,fun hu => ⟨hu,level_mono_set h _ hu,?_⟩⟩
      intro h'
      exact hwZ (h' ▸ hu)
    rw [heq] at hz
    have hleaf := no_leaf_of_appendBy (antichain_mono_set h ha) _ hz.ge
    have hinj : Function.Injective (levelParent Z n) := by
      intro x y hxy
      have h' : x.val.take n = y.val.take n := congrArg (fun z : level Z n => z.val) hxy
      apply Subtype.ext
      rw [appendBy_child_data hz x,appendBy_child_data hz y,h']
    refine ⟨none,boring_of_parent_bijective (compatible_mono_set h hc)
      ⟨hinj,levelParent_surjective hleaf⟩ hleaf ?_⟩
    intro x y _ hr
    have hx := appendBy_child_data hz x
    have hy := appendBy_child_data hz y
    change x.val = x.val.take n ++ [1] at hx
    change y.val = y.val.take n ++ [1] at hy
    rw [hx,hy] at hr
    rw [Resolved,wordDelta_append_letter (by simp [x.property.2,y.property.2]),
      wordDelta_append_letter (by simp [x.property.2,y.property.2])] at hr
    simpa [Resolved] using hr

/-- For a relation step the restriction is the same literal event
if both designated parents remain. Otherwise the unique new
resolved pair is absent and the step is boring. -/
theorem restricted_relation_step {Z S : Set Word} (h : Z ⊆ S)
    (ha : PrefixAntichain S) (hc : PairwiseCompatible S) {n : Nat}
    (hs : RelationAt S n) :
    ∃ e : Option DiaryEvent, traceStep Z n e := by
  classical
  have hZc := compatible_mono_set h hc
  have hZa := antichain_mono_set h ha
  rcases hs with hperp | hprec
  · obtain ⟨v,hv,w,hw,hvw,hn,hmid,he⟩ := hperp
    have heZ := restrict_appendBy h ha (fun _ h => h) (perpLetter v w) he
    have hEq : level Z n ∩ level S n = level Z n := by
      ext u
      exact ⟨And.left,fun hu => ⟨hu,level_mono_set h _ hu⟩⟩
    rw [hEq] at heZ
    by_cases hboth : v ∈ level Z n ∧ w ∈ level Z n
    · exact ⟨some .newPerp,v,hboth.1,w,hboth.2,hvw,hn,
        fun u hu hvu huw => hmid u (level_mono_set h _ hu) hvu huw,heZ⟩
    · have hleaf := no_leaf_of_appendBy hZa _ heZ.ge
      have hinj : Function.Injective (levelParent Z n) := by
        intro x y hxy
        have h' : x.val.take n = y.val.take n := congrArg (fun z : level Z n => z.val) hxy
        apply Subtype.ext
        rw [appendBy_child_data heZ x,appendBy_child_data heZ y,h']
      refine ⟨none,boring_of_parent_bijective hZc
        ⟨hinj,levelParent_surjective hleaf⟩ hleaf ?_⟩
      intro x y hxy hr
      by_contra hnot
      let a := levelParent Z n x
      let b := levelParent Z n y
      have hab : lexLT a.val b.val := appendBy_parent_lex heZ x y hxy
      have hc' := compatible_level hZc n _ a.property _ b.property hab
      have hnot' : ¬ related a.val b.val :=
        fun hr' => hnot ((resolved_iff_related_distinct
          (a.property.2.trans b.property.2.symm) hab hc').mpr hr')
      have hnew : Resolved (a.val ++ [perpLetter v w a.val])
          (b.val ++ [perpLetter v w b.val]) := by
        change Resolved (x.val.take n ++ [perpLetter v w (x.val.take n)])
          (y.val.take n ++ [perpLetter v w (y.val.take n)])
        rw [← appendBy_child_data heZ x,← appendBy_child_data heZ y]
        exact hr
      obtain ⟨h₁,h₂⟩ := newPerp_pair_unique (fun u (hu : u ∈ level S n) => hu.2)
        (compatible_level hc n) hv hw (level_mono_set h _ a.property)
        (level_mono_set h _ b.property) hvw hmid hab hnot' hnew
      exact hboth ⟨h₁ ▸ a.property,h₂ ▸ b.property⟩
  · obtain ⟨v,hv,w,hw,hvw,hn,hleft,hright,he⟩ := hprec
    have heZ := restrict_appendBy h ha (fun _ h => h) (precLetter v w) he
    have hEq : level Z n ∩ level S n = level Z n := by
      ext u
      exact ⟨And.left,fun hu => ⟨hu,level_mono_set h _ hu⟩⟩
    rw [hEq] at heZ
    by_cases hboth : v ∈ level Z n ∧ w ∈ level Z n
    · exact ⟨some .newPrec,v,hboth.1,w,hboth.2,hvw,hn,
        fun u hu hvu => hleft u (level_mono_set h _ hu) hvu,
        fun u hu hwu => hright u (level_mono_set h _ hu) hwu,heZ⟩
    · have hleaf := no_leaf_of_appendBy hZa _ heZ.ge
      have hinj : Function.Injective (levelParent Z n) := by
        intro x y hxy
        have h' : x.val.take n = y.val.take n := congrArg (fun z : level Z n => z.val) hxy
        apply Subtype.ext
        rw [appendBy_child_data heZ x,appendBy_child_data heZ y,h']
      refine ⟨none,boring_of_parent_bijective hZc
        ⟨hinj,levelParent_surjective hleaf⟩ hleaf ?_⟩
      intro x y hxy hr
      by_contra hnot
      let a := levelParent Z n x
      let b := levelParent Z n y
      have hab : lexLT a.val b.val := appendBy_parent_lex heZ x y hxy
      have hc' := compatible_level hZc n _ a.property _ b.property hab
      have hnot' : ¬ related a.val b.val :=
        fun hr' => hnot ((resolved_iff_related_distinct
          (a.property.2.trans b.property.2.symm) hab hc').mpr hr')
      have hnew : Resolved (a.val ++ [precLetter v w a.val])
          (b.val ++ [precLetter v w b.val]) := by
        change Resolved (x.val.take n ++ [precLetter v w (x.val.take n)])
          (y.val.take n ++ [precLetter v w (y.val.take n)])
        rw [← appendBy_child_data heZ x,← appendBy_child_data heZ y]
        exact hr
      obtain ⟨h₁,h₂⟩ := newPrec_pair_unique (fun u (hu : u ∈ level S n) => hu.2)
        (compatible_level hc n) (level_mono_set h _ a.property)
        (level_mono_set h _ b.property) hvw hleft hright hab hnot' hnew
      exact hboth ⟨h₁ ▸ a.property,h₂ ▸ b.property⟩


theorem restricted_split_step {Z S : Set Word} (h : Z ⊆ S)
    (ha : PrefixAntichain S) (hc : PairwiseCompatible S) {n : Nat}
    (hs : splitEvent (level S n) (level S (n+1))) :
    ∃ e : Option DiaryEvent, traceStep Z n e := by
  have hleaf := no_leaf_mono_set h (splitEvent_no_leaf ha hs)
  have hs' := hs
  obtain ⟨w,hw,he⟩ := hs
  let X (x : level Z (n+1)) : level S (n+1) :=
    ⟨x.val,level_mono_set h _ x.property⟩
  have hchild (x : level Z (n+1)) :
      SplitLabel w (levelParent Z n x).val (letterAt x.val n) :=
    split_child_label hw he (X x)
  by_cases hb : w ++ [1] ∈ level Z (n+1) ∧ w ++ [2] ∈ level Z (n+1)
  · have hwZ : w ∈ level Z n := by
      have hmem := (levelParent Z n ⟨w ++ [1],hb.1⟩).property
      change (w ++ [1]).take n ∈ level Z n at hmem
      rwa [take_level_snoc hw.2] at hmem
    refine ⟨some .split,w,hwZ,?_⟩
    ext u
    constructor
    · intro hu
      let x : level Z (n+1) := ⟨u,hu⟩
      let p := levelParent Z n x
      have hx := level_child_eq x
      rcases hchild x with ⟨hp,hc'⟩ | ⟨hp,hc'⟩
      · right
        rcases hc' with h₁ | h₂
        · left
          change x.val = w ++ [1]
          rw [hx,hp,h₁]
        · right
          change x.val = w ++ [2]
          rw [hx,hp,h₂]
      · left
        refine ⟨p.val,⟨p.property,hp⟩,?_⟩
        change (levelParent Z n x).val ++ [splitLetter w (levelParent Z n x).val] = x.val
        rw [← hc']
        exact hx.symm
    · rintro (⟨p,⟨hp,hne⟩,rfl⟩ | rfl | rfl)
      · have hno : p ∉ Z := fun hp' => hleaf ⟨p,hp',hp.2⟩
        have hsome : ∃ u ∈ level Z (n+1), p <+: u := by
          by_contra hnone
          exact hno ((leaf_iff_no_child (antichain_mono_set h ha) hp).mpr hnone)
        obtain ⟨u,hu,hpu⟩ := hsome
        let x : level Z (n+1) := ⟨u,hu⟩
        have hp' : (levelParent Z n x).val = p := by
          change u.take n = p
          have hh := List.prefix_iff_eq_take.mp hpu
          rw [hp.2] at hh
          exact hh.symm
        have hl := splitLabel_off (hchild x) (by rwa [hp'])
        have hx := level_child_eq x
        rw [hl,hp'] at hx
        change p ++ [splitLetter w p] ∈ level Z (n+1)
        rw [← hx]
        exact hu
      · exact hb.1
      · exact hb.2
  · have hinj : Function.Injective (levelParent Z n) := by
      intro x y hxy
      by_contra hne
      have hne' : X x ≠ X y := fun heq =>
        hne (Subtype.ext (congrArg (fun z : level S (n+1) => z.val) heq))
      have hxy' : levelParent S n (X x) = levelParent S n (X y) :=
        Subtype.ext (congrArg (fun z : level Z n => z.val) hxy)
      have hp := split_parent_of_two hw he (X x) (X y) hxy' hne'
      change (levelParent Z n x).val = w at hp
      have hq : (levelParent Z n y).val = w := by rw [← hxy]; exact hp
      have hx := level_child_eq x
      have hy := level_child_eq y
      rw [hp] at hx
      rw [hq] at hy
      rcases splitLabel_letters (hchild x) with h₁ | h₁ <;>
        rcases splitLabel_letters (hchild y) with h₂ | h₂
      · exact hne (Subtype.ext (by rw [hx,hy,h₁,h₂]))
      · rw [h₁] at hx
        rw [h₂] at hy
        exact hb ⟨hx ▸ x.property,hy ▸ y.property⟩
      · rw [h₁] at hx
        rw [h₂] at hy
        exact hb ⟨hy ▸ y.property,hx ▸ x.property⟩
      · exact hne (Subtype.ext (by rw [hx,hy,h₁,h₂]))
    refine ⟨none,boring_of_parent_bijective (compatible_mono_set h hc)
      ⟨hinj,levelParent_surjective hleaf⟩ hleaf ?_⟩
    intro x y _ hr
    exact splitEvent_no_new hc hs' (X x) (X y) hr

theorem restrict_trace {Z S : Set Word} (h : Z ⊆ S)
    (ha : PrefixAntichain S) (hc : PairwiseCompatible S)
    (events : Nat → Option DiaryEvent)
    (hs : ∀ n, traceStep S n (events n)) :
    ∃ e : Nat → Option DiaryEvent, ∀ n, traceStep Z n (e n) := by
  classical
  have hstep (n : Nat) : ∃ e : Option DiaryEvent, traceStep Z n e := by
    have ht := hs n
    cases he : events n with
    | none =>
      rw [he] at ht
      exact ⟨none,restricted_boring h hc ht⟩
    | some k =>
      rw [he] at ht
      cases k with
      | leaf => exact restricted_leaf_step h ha hc ht
      | split => exact restricted_split_step h ha hc ht
      | newPerp => exact restricted_relation_step h ha hc (Or.inl ht)
      | newPrec => exact restricted_relation_step h ha hc (Or.inr ht)
  exact ⟨fun n => Classical.choose (hstep n),fun n => Classical.choose_spec (hstep n)⟩

/-- The cited subdiary theorem for compatible literal diaries.
The compatibility hypothesis is explicit; the separate fact that
literal diaries are compatible is not smuggled into the definition. -/
theorem compatible_subdiary {S Z : Set Word}
    (hc : PairwiseCompatible S) (hD : IsDiary S) (hZ : Z ⊆ S) :
    IsDiary (shapeType Z) := by
  obtain ⟨e,he⟩ := exists_literal_trace S hc hD
  obtain ⟨f,hf⟩ := restrict_trace hZ hD.1 hc e he
  exact shapeType_diary_of_trace Z (compatible_mono_set hZ hc)
    (antichain_mono_set hZ hD.1) f hf

end PosetDiariesFatTrees
