import PosetDiariesFatTrees.ProtectedBounds
import PosetDiariesFatTrees.CopyPoset

/-! Rooted amalgamation, using the finite-control recursion over
the protected framed words of the smaller forest. -/
namespace PosetDiariesFatTrees.CodedPoset

open OneType
open scoped PosetDiariesFatTrees.CodedOrder

def coneWords (A : Set Word) : Set Word := {w | ∃ a ∈ A, a <+: w}

theorem level_subset_of_subset {X Y : Set Word} (h : X ⊆ Y) (l : Nat) :
    level X l ⊆ level Y l := by
  rintro w ⟨⟨v,hv,hp⟩,hlen⟩
  exact ⟨⟨v,h hv,hp⟩,hlen⟩

theorem embedding_of_prec {D Y : Set Word} (f : D → Y)
    (hf : Function.Injective f)
    (hprec : ∀ x y : D, wordPrec (f x).val (f y).val ↔ wordPrec x.val y.val) :
    ∃ g : D ↪o Y, ∀ x, g x = f x := by
  let g : D ↪o Y :=
    ⟨⟨f,hf⟩,by
      intro x y
      change wordLE (f x).val (f y).val ↔ wordLE x.val y.val
      unfold wordLE
      apply or_congr _ (hprec x y)
      constructor
      · intro h
        exact congrArg (fun z : D => z.val) (hf (Subtype.ext h))
      · intro h
        exact congrArg (fun z : Y => z.val) (congrArg f (Subtype.ext h))⟩
  exact ⟨g,fun _ => rfl⟩

/-- Embed the protected words into the smaller copy and glue this
embedding to the identity on the short leaves of the larger copy.
The two parts cannot intersect, since the protected images lie
strictly above the common cut. -/
theorem embed_protected {X Y : Set Word} {l : Nat}
    (hXY : X ⊆ Y) (hX : OnePointExtensionProperty X)
    (huniq : UniqueRootTypes X l)
    (hno : ¬ ∃ w ∈ X, w.length = l) :
    ∃ g : (shortLeaves Y l ∪ protectedWords (level X l) : Set Word) ↪o Y,
      (∀ w (hw : w ∈ shortLeaves Y l),
        (g ⟨w,Or.inl hw⟩).val = w) ∧
      (∀ w (hw : w ∈ protectedWords (level X l)),
        (g ⟨w,Or.inr hw⟩).val ∈ X) := by
  classical
  obtain ⟨g₀,_,hcone⟩ := rooted_universality X l hX huniq hno
  let W := shortLeaves Y l
  let P := protectedWords (level X l)
  let D := W ∪ P
  let f (x : D) : Y :=
    if h : x.val ∈ W then ⟨x.val,h.1⟩
    else ⟨(g₀ x.val).val,hXY (g₀ x.val).property⟩
  have hprotLong (z : Word) (hz : z ∈ P) : l ≤ z.length := by
    obtain ⟨b,hb,hp⟩ := protected_root hz
    have hh := hp.length_le
    rwa [hb.2] at hh
  have hfix (x : D) (hx : x.val ∈ W) : (f x).val = x.val := by simp [f,hx]
  have hprot (x : D) (hx : x.val ∈ P) : (f x).val = (g₀ x.val).val := by
    have hn : x.val ∉ W := fun h => (not_lt_of_ge (hprotLong x.val hx)) h.2
    simp [f,hn]
  have hprotImage (x : D) (hx : x.val ∈ P) : l < (f x).val.length := by
    obtain ⟨b,hb,hp⟩ := protected_root hx
    rw [hprot x hx]
    exact (hcone b hb x.val hp).2
  have hinj : Function.Injective f := by
    intro x y he
    have he' := congrArg (fun z : Y => z.val) he
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · apply Subtype.ext
      rwa [hfix x hx,hfix y hy] at he'
    · have h₁ := hx.2
      have h₂ := hprotImage y hy
      rw [hfix x hx] at he'
      rw [he'] at h₁
      omega
    · have h₁ := hy.2
      have h₂ := hprotImage x hx
      rw [hfix y hy] at he'
      rw [← he'] at h₁
      omega
    · rw [hprot x hx,hprot y hy] at he'
      exact Subtype.ext (g₀.injective (Subtype.ext he'))
  have hmixed (x y : D) (hx : x.val ∈ W) (hy : y.val ∈ P) :
      (wordPrec (f x).val (f y).val ↔ wordPrec x.val y.val) ∧
      (wordPrec (f y).val (f x).val ↔ wordPrec y.val x.val) := by
    obtain ⟨b,hb,hp⟩ := protected_root hy
    have hlen : x.val.length ≤ b.length := by rw [hb.2]; exact hx.2.le
    have hp' := (hcone b hb y.val hp).1
    rw [hfix x hx,hprot y hy]
    exact comparisons_common_prefix hlen hp' hp
  have hprec (x y : D) :
      wordPrec (f x).val (f y).val ↔ wordPrec x.val y.val := by
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · rw [hfix x hx,hfix y hy]
    · exact (hmixed x y hx hy).1
    · exact (hmixed y x hy hx).2
    · rw [hprot x hx,hprot y hy]
      exact embed_prec_iff g₀ x.val y.val
  obtain ⟨g,hg⟩ := embedding_of_prec f hinj hprec
  refine ⟨g,?_,?_⟩
  · intro w hw
    rw [hg]
    exact hfix ⟨w,Or.inl hw⟩ hw
  · intro w hw
    rw [hg,hprot ⟨w,Or.inr hw⟩ hw]
    exact (g₀ w).property

theorem level_nonempty_of_extension (Y : Set Word) (l : Nat)
    (hY : OnePointExtensionProperty Y) : (level Y l).Nonempty := by
  let W : Set Y := {x | x.val.length < l}
  have hW : W.Finite := by
    letI : Finite W := Finite.of_injective
      (fun x : W => (⟨x.val.val,x.property.le⟩ : RootedWord.BoundedWord l))
      (fun x y h => Subtype.ext (Subtype.ext
        (congrArg (fun z : RootedWord.BoundedWord l => z.val) h)))
    exact Set.toFinite _
  let t : OneType W :=
    { lower := ∅, upper := ∅
      lower_closed := by simp
      upper_closed := by simp
      cross := by simp }
  obtain ⟨y,hy,_⟩ := hY W hW t
  have hlen : l ≤ y.val.length := by
    by_contra! h
    exact hy h
  exact ⟨y.val.take l,⟨y.val,y.property,List.take_prefix _ _⟩,by simp [hlen]⟩

theorem framedWords_enumeration {A : Set Word} (hA : A.Nonempty) :
    ∃ q : Nat → Word, Set.range q = framedWords A := by
  classical
  obtain ⟨a,ha⟩ := hA
  have hm : a ++ framed [] ∈ framedWords A := ⟨a,ha,[],rfl⟩
  let q (i : Nat) : Word :=
    if wordEnumeration i ∈ framedWords A then wordEnumeration i else a ++ framed []
  refine ⟨q,?_⟩
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : wordEnumeration i ∈ framedWords A
    · simpa [q,h] using h
    · simpa [q,h] using hm
  · intro hw
    obtain ⟨i,hi⟩ := wordEnumeration_surjective w
    have h : wordEnumeration i ∈ framedWords A := hi.symm ▸ hw
    exact ⟨i,by change (if wordEnumeration i ∈ framedWords A then wordEnumeration i else a ++ framed []) = w; rw [if_pos h,hi]⟩

/-- A map on a domain containing the short leaves respects root
cones as soon as it fixes those leaves. This form is usable for
the extended embedding of the framed domain. -/
theorem fixed_embedding_root {D Y : Set Word} {l : Nat}
    (hW : shortLeaves Y l ⊆ D) (g : D ↪o Y)
    (hfix : ∀ w (hw : w ∈ shortLeaves Y l),
      (g ⟨w,hW hw⟩).val = w)
    (huniq : UniqueRootTypes Y l) (hno : ¬ ∃ w ∈ Y, w.length = l)
    (q : D) {a : Word} (ha : a ∈ level Y l) (hp : a <+: q.val) :
    a <+: (g q).val ∧ l < (g q).val.length := by
  have hql : l ≤ q.val.length := by
    have h := hp.length_le
    rwa [ha.2] at h
  have hgl : l ≤ (g q).val.length := by
    by_contra! h
    have hw : (g q).val ∈ shortLeaves Y l := ⟨(g q).property,h⟩
    have he : g ⟨(g q).val,hW hw⟩ = g q := Subtype.ext (hfix _ hw)
    have he' := congrArg (fun z : D => z.val) (g.injective he)
    change (g q).val = q.val at he'
    rw [he'] at h
    omega
  have hgt : l < (g q).val.length := by
    rcases lt_or_eq_of_le hgl with h | h
    · exact h
    · exact False.elim (hno ⟨(g q).val,(g q).property,h.symm⟩)
  let b := (g q).val.take l
  have hb : b ∈ level Y l :=
    ⟨⟨(g q).val,(g q).property,List.take_prefix _ _⟩,by simp [b,hgl]⟩
  have he : a = b := by
    apply huniq a ha b hb
    intro w hw
    let z : D := ⟨w,hW hw⟩
    have h₁ := g.lt_iff_lt (a := z) (b := q)
    have h₂ := g.lt_iff_lt (a := q) (b := z)
    change (g z).val < (g q).val ↔ w < q.val at h₁
    change (g q).val < (g z).val ↔ q.val < w at h₂
    rw [hfix w hw,lt_iff_prec,lt_iff_prec] at h₁ h₂
    have hat := List.prefix_iff_eq_take.mp hp
    rw [ha.2] at hat
    rw [hat]
    change (wordPrec w (q.val.take l) ↔ wordPrec w ((g q).val.take l)) ∧
      (wordPrec (q.val.take l) w ↔ wordPrec ((g q).val.take l) w)
    exact ⟨(wordPrec_take_right hw.2.le hql).symm.trans
      (h₁.symm.trans (wordPrec_take_right hw.2.le hgl)),
      (wordPrec_take_left hql hw.2.le).symm.trans
      (h₂.symm.trans (wordPrec_take_left hgl hw.2.le))⟩
  exact ⟨by rw [he]; exact List.take_prefix _ _,hgt⟩

/-- Extend the protected embedding over all framed words of the
large forest. All images of protected words are retained. -/
theorem extend_protected {X Y : Set Word} {l : Nat}
    (hXY : X ⊆ Y) (hY : OnePointExtensionProperty Y)
    (hX : OnePointExtensionProperty X)
    (huniq : UniqueRootTypes X l)
    (hno : ¬ ∃ w ∈ X, w.length = l) :
    ∃ g : ((shortLeaves Y l ∪ protectedWords (level X l)) ∪
        framedWords (level Y l) : Set Word) ↪o Y,
      (∀ w (hw : w ∈ shortLeaves Y l),
        (g ⟨w,Or.inl (Or.inl hw)⟩).val = w) ∧
      (∀ w (hw : w ∈ protectedWords (level X l)),
        (g ⟨w,Or.inl (Or.inr hw)⟩).val ∈ X) := by
  obtain ⟨g₀,hfix,hprot⟩ := embed_protected hXY hX huniq hno
  obtain ⟨q,hq⟩ := framedWords_enumeration (level_nonempty_of_extension Y l hY)
  have hq' (n : Nat) : q n ∈ framedWords (level Y l) := by
    rw [← hq]
    exact ⟨n,rfl⟩
  have hc := protected_stageControls
    (A := level Y l) (B := level X l) (W := shortLeaves Y l)
    (fun _ ha => ha.2) (fun _ hb => hb.2) (fun _ hw => hw.2) q hq'
  obtain ⟨G,hG⟩ := extend_over_sequence q hY hc g₀
  let D := shortLeaves Y l ∪ protectedWords (level X l)
  have hsub : (D ∪ framedWords (level Y l)) ⊆ D ∪ Set.range q := by
    intro w hw
    simpa only [hq] using hw
  let g : (D ∪ framedWords (level Y l) : Set Word) ↪o Y :=
    ⟨⟨fun x => G ⟨x.val,hsub x.property⟩,fun x y he =>
      Subtype.ext (congrArg (fun z : (D ∪ Set.range q : Set Word) => z.val) (G.injective he))⟩,
      fun {_ _} => G.le_iff_le⟩
  refine ⟨g,?_,?_⟩
  · intro w hw
    change (G ⟨w,Or.inl (Or.inl hw)⟩).val = w
    rw [hG ⟨w,Or.inl hw⟩]
    exact hfix w hw
  · intro w hw
    change (G ⟨w,Or.inl (Or.inr hw)⟩).val ∈ X
    rw [hG ⟨w,Or.inr hw⟩]
    exact hprot w hw


/-- Framing is performed only above the cut; the short leaves
are left unchanged. -/
def encodeForest (l : Nat) (w : Word) : Word :=
  if w.length < l then w else w.take l ++ framed (w.drop l)

theorem encodeForest_short {l : Nat} {w : Word} (h : w.length < l) :
    encodeForest l w = w := by simp [encodeForest,h]

theorem encodeForest_append {l : Nat} {a : Word}
    (ha : a.length = l) (p : Word) :
    encodeForest l (a ++ p) = a ++ framed p := by
  have hlen : ¬ (a ++ p).length < l := by simp [ha]
  have ht : (a ++ p).take l = a := by
    rw [← ha,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
  have hd : (a ++ p).drop l = p := by
    have h := List.take_append_drop l (a ++ p)
    rw [ht] at h
    exact List.append_cancel_left h
  rw [encodeForest,if_neg hlen,ht,hd]

theorem encodeForest_long {A : Set Word} {l : Nat}
    (ha : ∀ a ∈ A, a.length = l) {w : Word} (hw : w ∈ coneWords A) :
    l ≤ (encodeForest l w).length := by
  obtain ⟨a,ha',p,rfl⟩ := hw
  rw [encodeForest_append (ha a ha') p]
  simp [ha a ha']

theorem encodeForest_mem {A B W : Set Word} {l : Nat}
    (ha : ∀ a ∈ A, a.length = l)
    (hW : ∀ w ∈ W, w.length < l)
    {w : Word} (hw : w ∈ W ∪ coneWords A) :
    encodeForest l w ∈ (W ∪ protectedWords B) ∪ framedWords A := by
  rcases hw with hw | hw
  · rw [encodeForest_short (hW w hw)]
    exact Or.inl (Or.inl hw)
  · obtain ⟨a,ha',p,rfl⟩ := hw
    rw [encodeForest_append (ha a ha') p]
    exact Or.inr ⟨a,ha',p,rfl⟩

theorem encodeForest_injOn {A W : Set Word} {l : Nat}
    (ha : ∀ a ∈ A, a.length = l) (hW : ∀ w ∈ W, w.length < l) :
    Set.InjOn (encodeForest l) (W ∪ coneWords A) := by
  intro u hu v hv he
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rwa [encodeForest_short (hW u hu),encodeForest_short (hW v hv)] at he
  · have h := encodeForest_long ha hv
    rw [← he,encodeForest_short (hW u hu)] at h
    exact False.elim ((not_lt_of_ge h) (hW u hu))
  · have h := encodeForest_long ha hu
    rw [he,encodeForest_short (hW v hv)] at h
    exact False.elim ((not_lt_of_ge h) (hW v hv))
  · obtain ⟨a,ha',p,rfl⟩ := hu
    obtain ⟨b,hb',q,rfl⟩ := hv
    rw [encodeForest_append (ha a ha') p,encodeForest_append (ha b hb') q] at he
    obtain ⟨h₁,h₂⟩ := List.append_inj he ((ha a ha').trans (ha b hb').symm)
    rw [h₁,framed_injective h₂]

theorem encodeForest_prec_iff {A W : Set Word} {l : Nat}
    (ha : ∀ a ∈ A, a.length = l) (hW : ∀ w ∈ W, w.length < l)
    {u v : Word} (hu : u ∈ W ∪ coneWords A) (hv : v ∈ W ∪ coneWords A) :
    wordPrec (encodeForest l u) (encodeForest l v) ↔ wordPrec u v := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rw [encodeForest_short (hW u hu),encodeForest_short (hW v hv)]
  · obtain ⟨a,ha',p,rfl⟩ := hv
    rw [encodeForest_short (hW u hu),encodeForest_append (ha a ha') p]
    have hlen : u.length ≤ a.length := by rw [ha a ha']; exact (hW u hu).le
    exact (comparisons_common_prefix hlen (List.prefix_append a (framed p))
      (List.prefix_append a p)).1
  · obtain ⟨a,ha',p,rfl⟩ := hu
    rw [encodeForest_short (hW v hv),encodeForest_append (ha a ha') p]
    have hlen : v.length ≤ a.length := by rw [ha a ha']; exact (hW v hv).le
    exact (comparisons_common_prefix hlen (List.prefix_append a (framed p))
      (List.prefix_append a p)).2
  · obtain ⟨a,ha',p,rfl⟩ := hu
    obtain ⟨b,hb',q,rfl⟩ := hv
    rw [encodeForest_append (ha a ha') p,encodeForest_append (ha b hb') q]
    exact rooted_framed_prec_iff ((ha a ha').trans (ha b hb').symm) p q

/-- The exact rooted amalgamation assertion, on the union of the
short leaves with the rooted forest. The smaller forest is sent
into X, not merely into Y. -/
theorem rooted_amalgamation {X Y : Set Word} {l : Nat}
    (hXY : X ⊆ Y)
    (hY : OnePointExtensionProperty Y) (hX : OnePointExtensionProperty X)
    (huniqY : UniqueRootTypes Y l) (huniqX : UniqueRootTypes X l)
    (hnoY : ¬ ∃ w ∈ Y, w.length = l)
    (hnoX : ¬ ∃ w ∈ X, w.length = l) :
    ∃ f : (shortLeaves Y l ∪ coneWords (level Y l) : Set Word) ↪o Y,
      (∀ w (hw : w ∈ shortLeaves Y l),
        (f ⟨w,Or.inl hw⟩).val = w) ∧
      (∀ a (ha : a ∈ level Y l) (w : Word) (hp : a <+: w),
        a <+: (f ⟨w,Or.inr ⟨a,ha,hp⟩⟩).val ∧
        l < (f ⟨w,Or.inr ⟨a,ha,hp⟩⟩).val.length) ∧
      (∀ b (hb : b ∈ level X l) (w : Word) (hp : b <+: w),
        (f ⟨w,Or.inr ⟨b,level_subset_of_subset hXY l hb,hp⟩⟩).val ∈ X) := by
  obtain ⟨g,hfix,hprot⟩ := extend_protected hXY hY hX huniqX hnoX
  let W := shortLeaves Y l
  let A := level Y l
  let B := level X l
  let D := (W ∪ protectedWords B) ∪ framedWords A
  let U := W ∪ coneWords A
  have hA : ∀ a ∈ A, a.length = l := fun _ ha => ha.2
  have hW : ∀ w ∈ W, w.length < l := fun _ hw => hw.2
  let j (u : U) : D := ⟨encodeForest l u.val,encodeForest_mem hA hW u.property⟩
  let f (u : U) : Y := g (j u)
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply encodeForest_injOn hA hW x.property y.property
    exact congrArg (fun z : D => z.val) (g.injective he)
  have hprec (x y : U) :
      wordPrec (f x).val (f y).val ↔ wordPrec x.val y.val := by
    have he := g.lt_iff_lt (a := j x) (b := j y)
    change (f x).val < (f y).val ↔ encodeForest l x.val < encodeForest l y.val at he
    rw [lt_iff_prec,lt_iff_prec] at he
    exact he.trans (encodeForest_prec_iff hA hW x.property y.property)
  obtain ⟨F,hF⟩ := embedding_of_prec f hf hprec
  refine ⟨F,?_,?_,?_⟩
  · intro w hw
    rw [hF]
    change (g (j ⟨w,Or.inl hw⟩)).val = w
    have he : j ⟨w,Or.inl hw⟩ = ⟨w,Or.inl (Or.inl hw)⟩ :=
      Subtype.ext (encodeForest_short (hW w hw))
    rw [he]
    exact hfix w hw
  · intro a ha w hp
    rw [hF]
    let x : U := ⟨w,Or.inr ⟨a,ha,hp⟩⟩
    change a <+: (g (j x)).val ∧ l < (g (j x)).val.length
    obtain ⟨p,he⟩ := hp
    have hj : (j x).val = a ++ framed p := by
      change encodeForest l w = _
      rw [← he,encodeForest_append (hA a ha)]
    apply fixed_embedding_root (fun _ hw => Or.inl (Or.inl hw)) g
      hfix huniqY hnoY (j x) ha
    rw [hj]
    exact List.prefix_append _ _
  · intro b hb w hp
    rw [hF]
    let x : U := ⟨w,Or.inr ⟨b,level_subset_of_subset hXY l hb,hp⟩⟩
    change (g (j x)).val ∈ X
    obtain ⟨p,he⟩ := hp
    have hj : j x = ⟨b ++ framed p,Or.inl (Or.inr (framed_mem_protected hb p))⟩ := by
      apply Subtype.ext
      change encodeForest l w = _
      rw [← he,encodeForest_append hb.2]
    rw [hj]
    exact hprot _ (framed_mem_protected hb p)

end PosetDiariesFatTrees.CodedPoset
