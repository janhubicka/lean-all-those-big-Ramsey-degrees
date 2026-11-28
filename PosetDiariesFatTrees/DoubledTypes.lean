import PosetDiariesFatTrees.DoubledCode

/-! At the even levels of the doubled-word construction, precisely
one leaf is removed and the other prefixes enumerate the one-point
types over the leaves seen so far. These facts are the input to the
event-by-event diary refinement of the original poset paper. -/
namespace PosetDiariesFatTrees.DoubledCode

open OneType
variable {P : Type*} [PartialOrder P]

def oldPoints (e : Nat → P) (n : Nat) : Set P :=
  Set.range (fun i : Fin n => e i.val)

theorem oldPoints_finite (e : Nat → P) (n : Nat) : (oldPoints e n).Finite :=
  Set.finite_range _

theorem oldPoints_mem {e : Nat → P} {n i : Nat} (hi : i < n) :
    e i ∈ oldPoints e n := ⟨⟨i,hi⟩,rfl⟩

theorem not_old_of_tail {e : Nat → P} (he : Function.Injective e)
    {n j : Nat} (hj : n ≤ j) : e j ∉ oldPoints e n := by
  rintro ⟨i,hi⟩
  have h := he hi
  have hil := i.isLt
  omega

theorem pointType_eq_iff_row (e : Nat → P) (x y : P) (n : Nat) :
    ofPoint (oldPoints e n) x = ofPoint (oldPoints e n) y ↔
      row e x n = row e y n := by
  rw [row_eq_iff]
  constructor
  · intro h i hi
    let a : oldPoints e n := ⟨e i,oldPoints_mem hi⟩
    have hl := congrArg (fun t : OneType (oldPoints e n) => t.lower) h
    have hu := congrArg (fun t : OneType (oldPoints e n) => t.upper) h
    have h₁ : a ∈ (ofPoint (oldPoints e n) x).lower ↔
        a ∈ (ofPoint (oldPoints e n) y).lower := by rw [hl]
    have h₂ : a ∈ (ofPoint (oldPoints e n) x).upper ↔
        a ∈ (ofPoint (oldPoints e n) y).upper := by rw [hu]
    exact ⟨h₂,h₁⟩
  · intro h
    apply ext_sets
    · ext a
      obtain ⟨i,hi⟩ := a.property
      change a.val < x ↔ a.val < y
      rw [← hi]
      exact (h i.val i.isLt).2
    · ext a
      obtain ⟨i,hi⟩ := a.property
      change x < a.val ↔ y < a.val
      rw [← hi]
      exact (h i.val i.isLt).1

noncomputable def activeType (e : Nat → P) (n : Nat)
    (w : activeRows e n) : OneType (oldPoints e n) :=
  ofPoint (oldPoints e n) (e (Classical.choose w.property))

theorem activeType_at (e : Nat → P) (n j : Nat) (hj : n ≤ j) :
    activeType e n ⟨row e (e j) n,⟨j,hj,rfl⟩⟩ =
      ofPoint (oldPoints e n) (e j) := by
  apply (pointType_eq_iff_row _ _ _ _).mpr
  exact (Classical.choose_spec (show ∃ k, n ≤ k ∧
    row e (e k) n = row e (e j) n from ⟨j,hj,rfl⟩)).2

theorem activeType_injective (e : Nat → P) (n : Nat) :
    Function.Injective (activeType e n) := by
  intro u v h
  apply Subtype.ext
  have hu := Classical.choose_spec u.property
  have hv := Classical.choose_spec v.property
  change ofPoint (oldPoints e n) (e (Classical.choose u.property)) =
    ofPoint (oldPoints e n) (e (Classical.choose v.property)) at h
  exact hu.2.symm.trans (((pointType_eq_iff_row _ _ _ _).mp h).trans hv.2)

theorem activeType_surjective (e : Nat → P)
    (he : Function.Surjective e) (hP : OnePointExtensionProperty P) (n : Nat) :
    Function.Surjective (activeType e n) := by
  intro t
  obtain ⟨x,hx,hrel⟩ := hP (oldPoints e n) (oldPoints_finite e n) t
  obtain ⟨j,hj⟩ := he x
  have hjn : n ≤ j := by
    by_contra! h
    exact hx (hj ▸ oldPoints_mem (e := e) h)
  let w : activeRows e n := ⟨row e (e j) n,⟨j,hjn,rfl⟩⟩
  refine ⟨w,?_⟩
  change activeType e n ⟨row e (e j) n,⟨j,hjn,rfl⟩⟩ = t
  rw [activeType_at e n j hjn,hj]
  apply ext_sets
  · ext a
    exact (hrel a).1.symm
  · ext a
    exact (hrel a).2.symm

theorem activeType_bijective (e : Nat → P)
    (he : Function.Surjective e) (hP : OnePointExtensionProperty P) (n : Nat) :
    Function.Bijective (activeType e n) :=
  ⟨activeType_injective e n,activeType_surjective e he hP n⟩

theorem activeRows_card (e : Nat → P)
    (he : Function.Surjective e) (hP : OnePointExtensionProperty P) (n : Nat) :
    (activeRows e n).ncard = Nat.card (OneType (oldPoints e n)) :=
  Nat.card_congr (Equiv.ofBijective (activeType e n) (activeType_bijective e he hP n))

theorem code_not_active (e : Nat → P) (n : Nat) :
    code e n ∉ activeRows e (n+1) := by
  rintro ⟨j,hj,h⟩
  have h₁ := congrArg (fun w : Word => coord w (2*n)) h
  have h₂ := congrArg (fun w : Word => coord w (2*n+1)) h
  rw [row_coord e _ (by omega),show 2*n/2=n by omega,code_coord_L] at h₁
  rw [row_coord e _ (by omega),show (2*n+1)/2=n by omega,code_coord_R] at h₂
  omega

theorem even_level (e : Nat → P) (n : Nat) :
    level (Set.range (code e)) (2*(n+1)) = insert (code e n) (activeRows e (n+1)) := by
  ext w
  constructor
  · rintro ⟨⟨v,⟨j,rfl⟩,hp⟩,hlen⟩
    have hle := hp.length_le
    rw [hlen,code_length] at hle
    by_cases he : j = n
    · subst j
      have hlen' : w.length = (code e n).length := by rw [hlen,code_length]; omega
      exact Or.inl (hp.eq_of_length hlen')
    · have hj : n+1 ≤ j := by omega
      apply Set.mem_insert_of_mem
      rw [activeRows_level]
      exact ⟨⟨code e j,⟨j,hj,rfl⟩,hp⟩,hlen⟩
  · rintro (rfl | hw)
    · exact ⟨⟨code e n,⟨n,rfl⟩,List.prefix_rfl⟩,by rw [code_length]; omega⟩
    · rw [activeRows_level] at hw
      obtain ⟨⟨v,⟨j,_,rfl⟩,hp⟩,hlen⟩ := hw
      exact ⟨⟨code e j,⟨j,rfl⟩,hp⟩,hlen⟩

theorem even_level_without_leaf (e : Nat → P) (n : Nat) :
    level (Set.range (code e)) (2*(n+1)) \ {code e n} = activeRows e (n+1) := by
  rw [even_level]
  ext w
  constructor
  · rintro ⟨h,hn⟩
    rcases h with rfl | h
    · exact False.elim (hn rfl)
    · exact h
  · intro hw
    exact ⟨Set.mem_insert_of_mem _ hw,fun he => code_not_active e n (he ▸ hw)⟩

theorem code_related_to_active (e : Nat → P) (n : Nat) {w : Word}
    (hw : w ∈ activeRows e (n+1)) :
    related (code e n) w := by
  obtain ⟨j,hj,rfl⟩ := hw
  let u := row e (e j) (n+1)
  have hp : u <+: code e j := (row_prefix e (e j) hj).trans (List.prefix_append _ _)
  have ht := List.prefix_iff_eq_take.mp hp
  have hl : u.length = 2*(n+1) := row_length _ _ _
  have hlen : (code e n).length = u.length := by rw [code_length,hl]; omega
  by_cases h : e n < e j
  · apply Or.inl
    apply Or.inr
    have he := (code_prec_iff e n j).mpr h
    have h' := (wordPrec_take_right hlen.le hp.length_le).mp he
    rwa [← ht] at h'
  · by_cases h' : e j < e n
    · apply Or.inr
      apply Or.inl
      apply Or.inr
      have he := (code_prec_iff e j n).mpr h'
      have hh := (wordPrec_take_left hp.length_le hlen.le).mp he
      rwa [← ht] at hh
    · apply Or.inr
      apply Or.inr
      have hX : comparisonLetter (e n) (e j) = 1 := by
        classical
        simp [comparisonLetter,h,h']
      have h1 : coord u (2*n) = 1 := by
        rw [row_coord _ _ (by omega),show 2*n/2=n by omega,hX]
        rfl
      have h2 : coord u (2*n+1) = 1 := by
        rw [row_coord _ _ (by omega),show (2*n+1)/2=n by omega,hX]
        rfl
      constructor
      · intro hc
        have hh := hc.2 (2*n+1) (by rw [code_length]; omega)
        rw [code_coord_R,h2] at hh
        omega
      · intro hc
        have hh := hc.2 (2*n) (by rw [hl]; omega)
        rw [code_coord_L,h1] at hh
        omega

/-- Exactly the input cardinality at the even level of the
construction in Proposition 5.1 of the poset-diary paper. -/
theorem even_level_card (e : Nat → P) (he : Function.Surjective e)
    (hP : OnePointExtensionProperty P) (n : Nat) :
    (level (Set.range (code e)) (2*(n+1)) \ {code e n}).ncard =
      Nat.card (OneType (oldPoints e (n+1))) := by
  rw [even_level_without_leaf,activeRows_card e he hP]

end PosetDiariesFatTrees.DoubledCode
