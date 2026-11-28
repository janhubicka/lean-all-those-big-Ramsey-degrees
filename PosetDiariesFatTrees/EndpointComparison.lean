import PosetDiariesFatTrees.IntervalRelations

/-! Compare the pairs newly resolved in one source step with those
in an interval of the target tree. Only the actual endpoint level
isomorphisms and their commutation with ancestors are used. A leaf
ending inside the interval has a resolved comparison with every
distinct left-boundary ancestor; hence it contributes no new pair. -/
namespace PosetDiariesFatTrees

theorem resolved_self (u : Word) : ¬ Resolved u u := by
  simp [Resolved,wordDelta_self]

theorem levelIso_resolved {B C : Set Word} {n m : Nat}
    (e : LevelIso B C) (hB : ∀ u ∈ B, u.length = n)
    (hC : ∀ u ∈ C, u.length = m) (cB : PairwiseCompatible B)
    (cC : PairwiseCompatible C) (u v : B) :
    Resolved (e.equiv u).val (e.equiv v).val ↔ Resolved u.val v.val := by
  unfold Resolved
  rw [e.distance hB hC cB cC u v,e.distance hB hC cB cC v u]

/-- Ancestor at a lower selected cut, for any two levels. -/
def levelAncestor (S : Set Word) (a b : Nat) (hab : a ≤ b) :
    level S b → level S a := fun x =>
  ⟨x.val.take a,by
    obtain ⟨⟨w,hw,hp⟩,hx⟩ := x.property
    exact ⟨⟨w,hw,(List.take_prefix _ _).trans hp⟩,
      by simp [hx,hab]⟩⟩

/-- Ordered pairs on the right boundary that were not resolved on
the left boundary. These are the only possible new pairs once
interior leaves have been excluded. -/
def boundaryNew (S : Set Word) (a b : Nat) :
    Set (level S b × level S b) :=
  {p | lexLT p.1.val p.2.val ∧
    ¬ Resolved (p.1.val.take a) (p.2.val.take a) ∧
    Resolved p.1.val p.2.val}

/-- The two level isomorphisms transport the set of newly resolved
boundary pairs exactly. No transition formula or diary axiom is
needed for this comparison. -/
theorem boundaryNew_equiv {S T : Set Word} {a b c d : Nat}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hS : PairwiseCompatible S) (hT : PairwiseCompatible T)
    (e : LevelIso (level S a) (level T c))
    (f : LevelIso (level S b) (level T d))
    (hcomm : ∀ x, levelAncestor T c d hcd (f.equiv x) =
      e.equiv (levelAncestor S a b hab x)) :
    Set.BijOn (fun p : level S b × level S b =>
      (f.equiv p.1,f.equiv p.2)) (boundaryNew S a b) (boundaryNew T c d) := by
  have hleft (x y : level S b) :
      Resolved ((f.equiv x).val.take c) ((f.equiv y).val.take c) ↔
        Resolved (x.val.take a) (y.val.take a) := by
    have he := levelIso_resolved e (fun u hu => hu.2) (fun u hu => hu.2)
      (compatible_level hS a) (compatible_level hT c)
      (levelAncestor S a b hab x) (levelAncestor S a b hab y)
    rw [← hcomm x,← hcomm y] at he
    exact he
  have hright (x y : level S b) :=
    levelIso_resolved f (fun u hu => hu.2) (fun u hu => hu.2)
      (compatible_level hS b) (compatible_level hT d) x y
  have hiff (p : level S b × level S b) :
      (f.equiv p.1,f.equiv p.2) ∈ boundaryNew T c d ↔
      p ∈ boundaryNew S a b := by
    change (lexLT (f.equiv p.1).val (f.equiv p.2).val ∧
      ¬ Resolved ((f.equiv p.1).val.take c) ((f.equiv p.2).val.take c) ∧
      Resolved (f.equiv p.1).val (f.equiv p.2).val) ↔ _
    rw [← f.lex_iff p.1 p.2,hleft p.1 p.2,hright p.1 p.2]
    rfl
  refine ⟨fun p hp => (hiff p).mpr hp,?_,?_⟩
  · intro p hp q hq h
    exact Prod.ext (f.equiv.injective (congrArg Prod.fst h))
      (f.equiv.injective (congrArg Prod.snd h))
  · intro p hp
    let q := (f.equiv.symm p.1,f.equiv.symm p.2)
    have he : (f.equiv q.1,f.equiv q.2) = p := by simp [q]
    refine ⟨q,(hiff q).mp (he.symm ▸ hp),he⟩

theorem boundaryNew_empty_transfer {S T : Set Word} {a b c d : Nat}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hS : PairwiseCompatible S) (hT : PairwiseCompatible T)
    (e : LevelIso (level S a) (level T c))
    (f : LevelIso (level S b) (level T d))
    (hcomm : ∀ x, levelAncestor T c d hcd (f.equiv x) =
      e.equiv (levelAncestor S a b hab x))
    (h : boundaryNew S a b = ∅) : boundaryNew T c d = ∅ := by
  have he := boundaryNew_equiv hab hcd hS hT e f hcomm
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨q,hq,_⟩ := he.2.2 hp
  rw [h] at hq
  exact hq

theorem boundaryNew_subsingleton_transfer {S T : Set Word} {a b c d : Nat}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hS : PairwiseCompatible S) (hT : PairwiseCompatible T)
    (e : LevelIso (level S a) (level T c))
    (f : LevelIso (level S b) (level T d))
    (hcomm : ∀ x, levelAncestor T c d hcd (f.equiv x) =
      e.equiv (levelAncestor S a b hab x))
    (h : (boundaryNew S a b).Subsingleton) :
    (boundaryNew T c d).Subsingleton := by
  have he := boundaryNew_equiv hab hcd hS hT e f hcomm
  intro p hp q hq
  obtain ⟨p',hp',hep⟩ := he.2.2 hp
  obtain ⟨q',hq',heq⟩ := he.2.2 hq
  rw [← hep,← heq,h hp' hq']

/-- An interior leaf is harmless for pair counting if it was already
resolved at the left boundary with every other terminal word that
reaches that boundary. Both orientations are included. -/
def InteriorLeavesResolved (S : Set Word) (a b : Nat) : Prop :=
  ∀ u ∈ terminalWords S b, a < u.length → u.length < b →
    ∀ v ∈ terminalWords S b, a < v.length → u ≠ v →
      Resolved (u.take a) (v.take a)

theorem newlyResolved_boundary {S : Set Word} {a b : Nat}
    (hab : a ≤ b) (hleaves : InteriorLeavesResolved S a b)
    {p : Word × Word} (hp : p ∈ newlyResolvedPairs S a b) :
    ∃ x y : level S b, (x,y) ∈ boundaryNew S a b ∧ (x.val,y.val) = p := by
  have hlong := newlyResolved_long hab hp
  obtain ⟨hu,hv,hlex,hn,hr⟩ := hp
  have hne := lexLT_ne hlex
  have hu' : p.1 ∈ level S b := by
    rcases hu with hu | hu
    · exact hu
    · exact False.elim (hn (hleaves _ (Or.inr hu) hlong.1 hu.2
        _ hv hlong.2 hne))
  have hv' : p.2 ∈ level S b := by
    rcases hv with hv | hv
    · exact hv
    · exact False.elim (hn ((resolved_comm _ _).mp
        (hleaves _ (Or.inr hv) hlong.2 hv.2 _ hu hlong.1 hne.symm)))
  let x : level S b := ⟨p.1,hu'⟩
  let y : level S b := ⟨p.2,hv'⟩
  refine ⟨x,y,⟨hlex,hn,?_⟩,by cases p; rfl⟩
  rw [List.take_of_length_le hu'.2.le,List.take_of_length_le hv'.2.le] at hr
  exact hr

theorem boundary_newlyResolved {S : Set Word} {a b : Nat}
    {p : level S b × level S b} (hp : p ∈ boundaryNew S a b) :
    (p.1.val,p.2.val) ∈ newlyResolvedPairs S a b := by
  obtain ⟨hlex,hn,hr⟩ := hp
  refine ⟨Or.inl p.1.property,Or.inl p.2.property,hlex,hn,?_⟩
  rw [List.take_of_length_le p.1.property.2.le,
    List.take_of_length_le p.2.property.2.le]
  exact hr

theorem newlyResolved_empty_of_boundary {S : Set Word} {a b : Nat}
    (hab : a ≤ b) (hleaves : InteriorLeavesResolved S a b)
    (h : boundaryNew S a b = ∅) : newlyResolvedPairs S a b = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨x,y,hxy,_⟩ := newlyResolved_boundary hab hleaves hp
  rw [h] at hxy
  exact hxy

theorem newlyResolved_subsingleton_of_boundary {S : Set Word} {a b : Nat}
    (hab : a ≤ b) (hleaves : InteriorLeavesResolved S a b)
    (h : (boundaryNew S a b).Subsingleton) :
    (newlyResolvedPairs S a b).Subsingleton := by
  intro p hp q hq
  obtain ⟨x,y,hxy,he⟩ := newlyResolved_boundary hab hleaves hp
  obtain ⟨u,v,huv,he'⟩ := newlyResolved_boundary hab hleaves hq
  have hh := h hxy huv
  rw [← he,← he']
  exact congrArg (fun z : level S b × level S b => (z.1.val,z.2.val)) hh

end PosetDiariesFatTrees
