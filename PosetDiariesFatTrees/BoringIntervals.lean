import PosetDiariesFatTrees.EndpointComparison

/-! Collapse an interval of boring levels using its natural parent
maps. After isolating one interesting transition, the two endpoint
isomorphisms therefore compare that transition with a single source
step and still commute with parents. -/
namespace PosetDiariesFatTrees

theorem levelAncestor_comp (S : Set Word) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (x : level S c) :
    levelAncestor S a b hab (levelAncestor S b c hbc x) =
      levelAncestor S a c (hab.trans hbc) x := by
  apply Subtype.ext
  change (x.val.take b).take a = x.val.take a
  rw [List.take_take,Nat.min_eq_left hab]

theorem levelAncestor_self (S : Set Word) (a : Nat) (x : level S a) :
    levelAncestor S a a le_rfl x = x := by
  apply Subtype.ext
  exact List.take_of_length_le x.property.2.le

theorem levelAncestor_succ (S : Set Word) (n : Nat) (x : level S (n+1)) :
    levelAncestor S n (n+1) (Nat.le_succ n) x = levelParent S n x := rfl

/-- Every boring interval is traversed by the unique increasing
bijection, whose inverse is the natural ancestor map. -/
theorem boring_interval_iso (S : Set Word) (a m : Nat)
    (h : ∀ i, a ≤ i → i < a+m → ¬ Interesting S i) :
    ∃ e : LevelIso (level S a) (level S (a+m)),
      ∀ x, e.equiv.symm x = levelAncestor S a (a+m) (Nat.le_add_right a m) x := by
  classical
  induction m with
  | zero =>
    change ∃ e : LevelIso (level S a) (level S a),
      ∀ x, e.equiv.symm x = levelAncestor S a a le_rfl x
    exact ⟨LevelIso.refl _,fun x => (levelAncestor_self S a x).symm⟩
  | succ m ih =>
    obtain ⟨e,he⟩ := ih (fun i hi hi' => h i hi (by omega))
    have hn := h (a+m) (by omega) (by omega)
    have hiso : Nonempty (LevelIso (level S (a+m)) (level S (a+m+1))) := by
      by_contra h'
      exact hn (Or.inl h')
    obtain ⟨f⟩ := hiso
    have hleaf : ¬ ∃ w ∈ S, w.length = a+m := fun h' => hn (Or.inr (Or.inr h'))
    refine ⟨e.trans f,?_⟩
    intro x
    change e.equiv.symm (f.equiv.symm x) =
      levelAncestor S a (a+m+1) (by omega) x
    rw [← boring_parent_eq f hleaf x,he,← levelAncestor_succ]
    exact levelAncestor_comp S (Nat.le_add_right a m) (Nat.le_succ (a+m)) x

theorem boring_between_iso (S : Set Word) {a b : Nat} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → ¬ Interesting S i) :
    ∃ e : LevelIso (level S a) (level S b),
      ∀ x, e.equiv.symm x = levelAncestor S a b hab x := by
  have he := boring_interval_iso S a (b-a) (fun i hi hj => h i hi (by omega))
  simpa only [Nat.add_sub_of_le hab] using he

/-- The ancestor maps commute after isolating the sole interesting
step, even if there are arbitrarily many boring coordinates before
or after it. This only compares the two old/new level structures;
identifying event labels is a separate local rigidity argument. -/
theorem isolate_interesting_step {S T : Set Word} {n a b q : Nat}
    (ha : a ≤ q) (hb : q < b)
    (hpre : ∀ i, a ≤ i → i < q → ¬ Interesting T i)
    (hpost : ∀ i, q+1 ≤ i → i < b → ¬ Interesting T i)
    (e : LevelIso (level S n) (level T a))
    (f : LevelIso (level S (n+1)) (level T b))
    (hcomm : ∀ x, levelAncestor T a b (by omega) (f.equiv x) =
      e.equiv (levelParent S n x)) :
    ∃ E : LevelIso (level S n) (level T q),
      ∃ F : LevelIso (level S (n+1)) (level T (q+1)),
        (∀ x, levelAncestor T a q ha (E.equiv x) = e.equiv x) ∧
        (∀ x, F.equiv x = levelAncestor T (q+1) b (by omega) (f.equiv x)) ∧
        (∀ x, levelParent T q (F.equiv x) = E.equiv (levelParent S n x)) := by
  obtain ⟨p,hp⟩ := boring_between_iso T ha hpre
  obtain ⟨r,hr⟩ := boring_between_iso T (show q+1 ≤ b by omega) hpost
  let E := e.trans p
  let F := f.trans r.symm
  have hE (x : level S n) :
      levelAncestor T a q ha (E.equiv x) = e.equiv x := by
    rw [← hp (E.equiv x)]
    change p.equiv.symm (p.equiv (e.equiv x)) = e.equiv x
    exact p.equiv.symm_apply_apply _
  have hF (x : level S (n+1)) :
      F.equiv x = levelAncestor T (q+1) b (by omega) (f.equiv x) :=
    hr (f.equiv x)
  refine ⟨E,F,hE,hF,?_⟩
  intro x
  have hI : Function.Injective (levelAncestor T a q ha) := by
    intro u v h
    apply p.equiv.symm.injective
    rw [hp u,hp v]
    exact h
  apply hI
  rw [hE,← levelAncestor_succ,hF]
  rw [levelAncestor_comp T ha (Nat.le_succ q),
    levelAncestor_comp T (ha.trans (Nat.le_succ q)) (show q+1 ≤ b by omega)]
  exact hcomm x

end PosetDiariesFatTrees
