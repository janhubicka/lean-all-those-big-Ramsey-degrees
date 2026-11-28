import PosetDiariesFatTrees.EndpointComparison

/-! Apply the endpoint accounting to a single source step. This
separates the literal diary formulas from the comparison of two
synchronised intervals. -/
namespace PosetDiariesFatTrees

theorem boundaryNew_empty_nonrelation {S : Set Word}
    (hc : PairwiseCompatible S) {n : Nat} {e : Option DiaryEvent}
    (ht : traceStep S n e) (hp : e ≠ some .newPerp)
    (hq : e ≠ some .newPrec) :
    boundaryNew S n (n+1) = ∅ := by
  ext p
  constructor
  · rintro ⟨_,hn,hr⟩
    exact False.elim (hn (traceStep_no_new hc ht hp hq p.1 p.2 hr))
  · intro h
    exact False.elim h

theorem appendBy_child_data {S : Set Word} {n : Nat}
    {f : Word → Letter} (he : level S (n+1) = appendBy (level S n) f)
    (x : level S (n+1)) :
    x.val = x.val.take n ++ [f (x.val.take n)] := by
  have hsub : level S (n+1) ⊆ appendBy (level S n) f := he.le
  obtain ⟨u,hu,heq⟩ := hsub x.property
  have ht : x.val.take n = u := by
    rw [← heq,← hu.2,List.take_append_of_le_length le_rfl,
      List.take_of_length_le le_rfl]
  rw [ht]
  exact heq.symm

/-- The natural parent map in a nonsplitting append step is injective,
and hence distinguishes any distinct ordered child pair. -/
theorem appendBy_parent_lex {S : Set Word} {n : Nat} {f : Word → Letter}
    (he : level S (n+1) = appendBy (level S n) f)
    (x y : level S (n+1)) (h : lexLT x.val y.val) :
    lexLT (x.val.take n) (y.val.take n) := by
  have hlen : (x.val.take n).length = (y.val.take n).length := by
    simp [x.property.2,y.property.2]
  apply lexLT_reflect_prefix hlen _ h (List.take_prefix _ _) (List.take_prefix _ _)
  intro h'
  have hx := appendBy_child_data he x
  have hy := appendBy_child_data he y
  have heq := congrArg (fun w : Word => w ++ [f w]) h'
  exact lexLT_ne h (hx.trans (heq.trans hy.symm))

theorem boundaryNew_perp_subsingleton {S : Set Word} (hc : PairwiseCompatible S)
    {n : Nat} (ht : newPerpEvent (level S n) (level S (n+1))) :
    (boundaryNew S n (n+1)).Subsingleton := by
  obtain ⟨v,hv,w,hw,hvw,_,hmid,he⟩ := ht
  let f := perpLetter v w
  have hpair (p : level S (n+1) × level S (n+1))
      (hp : p ∈ boundaryNew S n (n+1)) :
      p.1.val = v ++ [f v] ∧ p.2.val = w ++ [f w] := by
    obtain ⟨hlex,hn,hr⟩ := hp
    let x := levelParent S n p.1
    let y := levelParent S n p.2
    have hxy : lexLT x.val y.val := appendBy_parent_lex he p.1 p.2 hlex
    have hcx := compatible_level hc n x.val x.property y.val y.property hxy
    have hnot : ¬ related x.val y.val := fun h =>
      hn ((resolved_iff_related_distinct (x.property.2.trans y.property.2.symm)
        hxy hcx).mpr h)
    have hx : p.1.val = x.val ++ [f x.val] := appendBy_child_data he p.1
    have hy : p.2.val = y.val ++ [f y.val] := appendBy_child_data he p.2
    have hnew : Resolved (x.val ++ [f x.val]) (y.val ++ [f y.val]) :=
      hx ▸ (hy ▸ hr)
    obtain ⟨h1,h2⟩ := newPerp_pair_unique
      (fun u (hu : u ∈ level S n) => hu.2) (compatible_level hc n)
      hv hw x.property y.property hvw hmid hxy hnot hnew
    exact ⟨hx.trans (by rw [h1]),hy.trans (by rw [h2])⟩
  intro p hp q hq
  obtain ⟨hp1,hp2⟩ := hpair p hp
  obtain ⟨hq1,hq2⟩ := hpair q hq
  exact Prod.ext (Subtype.ext (hp1.trans hq1.symm))
    (Subtype.ext (hp2.trans hq2.symm))

theorem boundaryNew_prec_subsingleton {S : Set Word} (hc : PairwiseCompatible S)
    {n : Nat} (ht : newPrecEvent (level S n) (level S (n+1))) :
    (boundaryNew S n (n+1)).Subsingleton := by
  obtain ⟨v,hv,w,hw,hvw,_,hleft,hright,he⟩ := ht
  let f := precLetter v w
  have hpair (p : level S (n+1) × level S (n+1))
      (hp : p ∈ boundaryNew S n (n+1)) :
      p.1.val = v ++ [f v] ∧ p.2.val = w ++ [f w] := by
    obtain ⟨hlex,hn,hr⟩ := hp
    let x := levelParent S n p.1
    let y := levelParent S n p.2
    have hxy : lexLT x.val y.val := appendBy_parent_lex he p.1 p.2 hlex
    have hcx := compatible_level hc n x.val x.property y.val y.property hxy
    have hnot : ¬ related x.val y.val := fun h =>
      hn ((resolved_iff_related_distinct (x.property.2.trans y.property.2.symm)
        hxy hcx).mpr h)
    have hx : p.1.val = x.val ++ [f x.val] := appendBy_child_data he p.1
    have hy : p.2.val = y.val ++ [f y.val] := appendBy_child_data he p.2
    have hnew : Resolved (x.val ++ [f x.val]) (y.val ++ [f y.val]) :=
      hx ▸ (hy ▸ hr)
    obtain ⟨h1,h2⟩ := newPrec_pair_unique
      (fun u (hu : u ∈ level S n) => hu.2) (compatible_level hc n)
      x.property y.property hvw hleft hright hxy hnot hnew
    exact ⟨hx.trans (by rw [h1]),hy.trans (by rw [h2])⟩
  intro p hp q hq
  obtain ⟨hp1,hp2⟩ := hpair p hp
  obtain ⟨hq1,hq2⟩ := hpair q hq
  exact Prod.ext (Subtype.ext (hp1.trans hq1.symm))
    (Subtype.ext (hp2.trans hq2.symm))

theorem boundaryNew_relation_nonempty {S : Set Word} (hc : PairwiseCompatible S)
    {n : Nat} (h : RelationAt S n) :
    (boundaryNew S n (n+1)).Nonempty := by
  obtain ⟨x,hx,y,hy,hlex,hn,hr⟩ := new_relation_children hc n h
  exact ⟨(⟨x,hx⟩,⟨y,hy⟩),hlex,hn,hr⟩

/-- Transport the exact zero-or-one relation count. This is the
interval theorem with the genuine remaining leaf and ancestor
hypotheses explicitly visible, not an assumption of exact event
preservation. -/
theorem interval_relation_count {S T : Set Word} {n a b : Nat}
    (hab : a ≤ b) (hcS : PairwiseCompatible S) (hcT : PairwiseCompatible T)
    (e : LevelIso (level S n) (level T a))
    (f : LevelIso (level S (n+1)) (level T b))
    (hcomm : ∀ x, levelAncestor T a b hab (f.equiv x) =
      e.equiv (levelAncestor S n (n+1) (Nat.le_succ n) x))
    (hleaves : InteriorLeavesResolved T a b)
    (source : Option DiaryEvent) (hs : traceStep S n source)
    (events : Nat → Option DiaryEvent)
    (ht : ∀ i, a ≤ i → i < b → traceStep T i (events i)) :
    ((source = some .newPerp ∨ source = some .newPrec) →
      ∃! i : Nat, a ≤ i ∧ i < b ∧
        (events i = some .newPerp ∨ events i = some .newPrec)) ∧
    (source ≠ some .newPerp ∧ source ≠ some .newPrec →
      ∀ i, a ≤ i → i < b →
        events i ≠ some .newPerp ∧ events i ≠ some .newPrec) := by
  classical
  have hbij := boundaryNew_equiv (Nat.le_succ n) hab hcS hcT e f hcomm
  constructor
  · intro hrel
    have hsub : (boundaryNew S n (n+1)).Subsingleton := by
      rcases hrel with he | he
      · rw [he] at hs
        exact boundaryNew_perp_subsingleton hcS hs
      · rw [he] at hs
        exact boundaryNew_prec_subsingleton hcS hs
    have hne : (boundaryNew S n (n+1)).Nonempty := by
      apply boundaryNew_relation_nonempty hcS
      rcases hrel with he | he
      · rw [he] at hs
        exact Or.inl hs
      · rw [he] at hs
        exact Or.inr hs
    obtain ⟨p,hp⟩ := hne
    have hp' := boundary_newlyResolved (hbij.1 hp)
    obtain ⟨i,hi,hib,hei,_,_⟩ := newlyResolved_detects_event hcT events hab ht hp'
    have hsubT := boundaryNew_subsingleton_transfer (Nat.le_succ n) hab hcS hcT
      e f hcomm hsub
    have hsub' := newlyResolved_subsingleton_of_boundary hab hleaves hsubT
    refine ⟨i,⟨hi,hib,hei⟩,?_⟩
    intro j hj
    have hAt (k : Nat) (ha : a ≤ k) (hb : k < b)
        (hr : events k = some .newPerp ∨ events k = some .newPrec) :
        RelationAt T k := by
      have h := ht k ha hb
      rcases hr with he | he
      · rw [he] at h
        exact Or.inl h
      · rw [he] at h
        exact Or.inr h
    exact relation_unique_of_subsingleton_newlyResolved hcT hsub'
      j i hj.1 hj.2.1 hi hib (hAt j hj.1 hj.2.1 hj.2.2) (hAt i hi hib hei)
  · intro hno
    have h0 := boundaryNew_empty_nonrelation hcS hs hno.1 hno.2
    have h0T := boundaryNew_empty_transfer (Nat.le_succ n) hab hcS hcT
      e f hcomm h0
    have h0' := newlyResolved_empty_of_boundary hab hleaves h0T
    intro i hi hib
    have hn := no_relation_of_empty_newlyResolved hcT h0' i hi hib
    have hstep := ht i hi hib
    exact ⟨fun he => by rw [he] at hstep; exact hn (Or.inl hstep),
      fun he => by rw [he] at hstep; exact hn (Or.inr hstep)⟩

end PosetDiariesFatTrees
