import PosetDiariesFatTrees.BlockInsertion
import PosetDiariesFatTrees.FiniteTransfer

/-! The finite pigeonhole step and fusion for synchronising an injection
from a rooted word forest into words. This does not assume the coded
poset embedding or diary event properties; those are used later to
identify the interesting levels of the synchronised images. -/
namespace PosetDiariesFatTrees.RootedWord

open SuccessorTree SuccessorTree.SMTree

variable {A : Set Word} [Finite A] [Nonempty A]

abbrev BoundedWord (N : Nat) := {w : Word // w.length ≤ N}

instance (N : Nat) : Finite (BoundedWord N) := by
  let f : BoundedWord N → Fin (N+1) × (Fin N → Letter) :=
    fun w => (⟨w.val.length, by have h := w.property; omega⟩,
      fun i => letterAt w.val i.val)
  apply Finite.of_injective f
  intro x y h
  have he : x.val.length = y.val.length :=
    congrArg (fun p : Fin (N+1) × (Fin N → Letter) => p.1.val) h
  have hletters := congrArg Prod.snd h
  apply Subtype.ext
  apply List.ext_getElem he
  intro i hi hj
  have hn : i < N := lt_of_lt_of_le hi x.property
  have hh := congrFun hletters (⟨i,hn⟩ : Fin N)
  change letterAt x.val i = letterAt y.val i at hh
  rw [letterAt_get _ _ hi,letterAt_get _ _ hj] at hh
  exact hh

instance (n : Nat) : Finite {x : RootedWord A // x.tail.length ≤ n} :=
  Finite.of_injective
    (fun x : {x : RootedWord A // x.tail.length ≤ n} =>
      (x.val.root, (⟨x.val.tail,x.property⟩ : BoundedWord n)))
    (by
      intro x y h
      apply Subtype.ext
      exact RootedWord.ext (congrArg Prod.fst h)
        (congrArg (fun p : A × BoundedWord n => p.2.val) h))

theorem take_eq_of_short {u v : Word} {N : Nat}
    (h : u.take N = v.take N) (hu : u.length < N) : u = v := by
  have hlen := congrArg List.length h
  simp only [List.length_take] at hlen
  have hv : v.length < N := by omega
  rw [List.take_of_length_le hu.le,List.take_of_length_le hv.le] at h
  exact h

section Concrete

variable {l : Nat} (hl : ∀ a ∈ A, a.length = l)
local notation "M" => isometricSMTree hl

/-- Every extension of a node is the image of that node under a map
fixing every strictly earlier level: insert its prescribed constant
suffix on the whole level. -/
theorem exists_cone_extension (x y : RootedWord A) (hxy : x ≤ y) :
    ∃ K : ShapeSubspace M x.tail.length, K.val x = y := by
  let n := x.tail.length
  obtain ⟨hr,w,hw⟩ := le_iff.mp hxy
  let B : Set (AtLevel A n) := Set.univ
  obtain ⟨F,hF,hfix,_,hag⟩ := exists_block_insertion hl B (fun _ => w)
    (k := w.length) (fun _ => rfl) (fun _ _ _ _ => by omega)
  let K : MMap M := ⟨F,hF⟩
  refine ⟨⟨K,hfix⟩,?_⟩
  change F x = y
  apply RootedWord.ext
  · exact (shape_root F x).trans hr
  · let a : B := ⟨⟨x,rfl⟩,Set.mem_univ _⟩
    exact (hag a).trans hw

/-- One finite Ramsey step, simultaneously over every node of the level.
All extensions of a level-n node have the same truncated image. -/
theorem prefix_pigeonhole (f : RootedWord A → Word) (G : MMap M)
    (n N : Nat) :
    ∃ K : ShapeSubspace M n,
      ∀ x : RootedWord A, x.tail.length = n → ∀ y : RootedWord A, x ≤ y →
        (f (G (K.val y))).take N = (f (G (K.val x))).take N := by
  classical
  letI : Fintype (AtLevel A n) := (level_finite (R := A) n).fintype
  letI : Fintype (BoundedWord N) := Fintype.ofFinite _
  let colour : ShapeSubspace M n → AtLevel A n → BoundedWord N :=
    fun K x => ⟨(f (G (K.val x.val))).take N, by simp⟩
  have hdep (K L : ShapeSubspace M n)
      (h : ∀ z : RootedWord A, LevelTree.lev z < n+1 → K.val z = L.val z) :
      colour K = colour L := by
    funext z
    apply Subtype.ext
    have hz : LevelTree.lev z.val < n+1 := by
      change z.val.tail.length < n+1
      rw [z.property]; omega
    change (f (G (K.val z.val))).take N = (f (G (L.val z.val))).take N
    rw [h z.val hz]
  obtain ⟨K,hK⟩ := finiteSubspaceColouring M n 1 colour hdep
  refine ⟨K,?_⟩
  intro x hx y hxy
  obtain ⟨D,hD⟩ := exists_cone_extension hl x y hxy
  let D' : ShapeSubspace M n := ⟨D.val, by
    intro z hz
    apply D.property
    change z.tail.length < n at hz
    change z.tail.length < x.tail.length
    rw [hx]
    exact hz⟩
  have h := congrArg (fun t : AtLevel A n → BoundedWord N =>
      (t ⟨x,hx⟩).val) (hK D' (ShapeSubspace.id M n))
  change (f (G (K.val (D.val x)))).take N =
    (f (G (K.val x))).take N at h
  rw [hD] at h
  exact h

/-- The common truncated word in a cone has its full prescribed length.
Only one further extension of the node is needed, by injectivity. -/
theorem full_prefix_of_pigeonhole (f : RootedWord A → Word)
    (hf : Function.Injective f) (G K : MMap M)
    (x : RootedWord A) (N : Nat)
    (hp : ∀ y : RootedWord A, x ≤ y →
      (f (G (K y))).take N = (f (G (K x))).take N) :
    N ≤ (f (G (K x))).length := by
  by_contra! hn
  let y := child x 1
  have hy : x ≤ y := (child_cover x 1).lt.le
  have h := take_eq_of_short (hp y hy).symm hn
  have he := K.map.injective (G.map.injective (hf h))
  have hlen := congrArg (fun z : RootedWord A => z.tail.length) he
  change x.tail.length = (x.tail ++ [1]).length at hlen
  simp at hlen

/-- A bound on the images of all nodes on the first n+1 levels. -/
theorem exists_prefix_bound (f : RootedWord A → Word) (G : MMap M)
    (n N : Nat) :
    ∃ b : Nat, N < b ∧ ∀ x : RootedWord A, x.tail.length ≤ n →
      (f (G x)).length < b := by
  classical
  let B := {x : RootedWord A // x.tail.length ≤ n}
  letI : Fintype B := Fintype.ofFinite B
  let b := max N ((Finset.univ : Finset B).sup (fun x => (f (G x.val)).length))+1
  refine ⟨b,by dsimp [b]; omega,?_⟩
  intro x hx
  have h := Finset.le_sup (s := (Finset.univ : Finset B))
    (f := fun z => (f (G z.val)).length) (Finset.mem_univ (⟨x,hx⟩ : B))
  have hb := h.trans (le_max_right N _)
  change (f (G x)).length ≤ max N ((Finset.univ : Finset B).sup
    (fun z => (f (G z.val)).length)) at hb
  exact Nat.lt_succ_of_le hb

/-- The two pieces of data kept by a synchronisation stage. -/
structure SyncState where
  map : MMap M
  bound : Nat

/-- A transition fixes the previous source levels. Its new bound is
larger than all previous-level images, and the new cone prefixes have
the full length of the bound. -/
structure SyncTransition (f : RootedWord A → Word) (i : Nat)
    (s : SyncState hl) where
  next : SyncState hl
  tail : ShapeSubspace M (i+1)
  comp_eq : next.map = MMap.comp M s.map tail.val
  bound_lt : s.bound < next.bound
  upper : ∀ x : RootedWord A, x.tail.length ≤ i →
    (f (s.map x)).length < next.bound
  prefix_eq : ∀ x : RootedWord A, x.tail.length = i+1 →
    ∀ y : RootedWord A, x ≤ y →
    (f (next.map y)).take next.bound = (f (next.map x)).take next.bound
  lower : ∀ x : RootedWord A, x.tail.length = i+1 →
    next.bound ≤ (f (next.map x)).length

theorem syncTransition_nonempty (f : RootedWord A → Word) (hf : Function.Injective f)
    (i : Nat) (s : SyncState hl) : Nonempty (SyncTransition hl f i s) := by
  obtain ⟨N,hN,hu⟩ := exists_prefix_bound hl f s.map i s.bound
  obtain ⟨K,hK⟩ := prefix_pigeonhole hl f s.map (i+1) N
  refine ⟨{
    next := ⟨MMap.comp M s.map K.val,N⟩
    tail := K
    comp_eq := rfl
    bound_lt := hN
    upper := hu
    prefix_eq := hK
    lower := ?_ }⟩
  intro x hx
  exact full_prefix_of_pigeonhole hl f hf s.map K.val x N (hK x hx)

noncomputable def syncTransition (f : RootedWord A → Word) (hf : Function.Injective f)
    (i : Nat) (s : SyncState hl) : SyncTransition hl f i s :=
  Classical.choice (syncTransition_nonempty hl f hf i s)

noncomputable def syncState (f : RootedWord A → Word) (hf : Function.Injective f)
    (N0 : Nat) : Nat → SyncState hl
  | 0 => ⟨MMap.id M,N0⟩
  | i+1 => (syncTransition hl f hf i (syncState f hf N0 i)).next

theorem syncState_succ (f : RootedWord A → Word) (hf : Function.Injective f)
    (N0 i : Nat) :
    syncState hl f hf N0 (i+1) =
      (syncTransition hl f hf i (syncState hl f hf N0 i)).next := rfl

theorem syncState_stable (f : RootedWord A → Word) (hf : Function.Injective f)
    (N0 : Nat) :
    ShapeMap.FusionStable (fun i => (syncState hl f hf N0 i).map.map) := by
  intro i x hx
  let s := syncState hl f hf N0 i
  let t := syncTransition hl f hf i s
  change s.map x = t.next.map x
  rw [t.comp_eq,MMap.comp_apply]
  rw [t.tail.property x (by omega)]

/-- A cone prefix imposed at stage i is preserved by every later
right-composition in the fusion. -/
theorem sync_prefix_persists (f : RootedWord A → Word) (hf : Function.Injective f)
    (N0 i : Nat) (x : RootedWord A) (hx : x.tail.length = i)
    (hbase : ∀ y : RootedWord A, x ≤ y →
      (f ((syncState hl f hf N0 i).map y)).take (syncState hl f hf N0 i).bound =
      (f ((syncState hl f hf N0 i).map x)).take (syncState hl f hf N0 i).bound) :
    ∀ j : Nat, i ≤ j → ∀ y : RootedWord A, x ≤ y →
      (f ((syncState hl f hf N0 j).map y)).take (syncState hl f hf N0 i).bound =
      (f ((syncState hl f hf N0 i).map x)).take (syncState hl f hf N0 i).bound := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hbase
  | succ j hj ih =>
    intro y hy
    let t := syncTransition hl f hf j (syncState hl f hf N0 j)
    have hfix : t.tail.val x = x := t.tail.property x (by
      change x.tail.length < j+1
      omega)
    have hxy : x ≤ t.tail.val y := by
      rw [← hfix]
      exact t.tail.val.map.map_le_of_le hy
    change (f (t.next.map y)).take _ = _
    rw [t.comp_eq,MMap.comp_apply]
    exact ih _ hxy

/-- Synchronisation of the intervals and prefixes. N0 is any common
lower bound on the root images, with a common N0-prefix along each
root cone. The exact diary transition comparison is a later lemma. -/
theorem synchronise_intervals (f : RootedWord A → Word) (hf : Function.Injective f)
    (N0 : Nat)
    (hrootLower : ∀ x : RootedWord A, x.tail.length = 0 → N0 ≤ (f x).length)
    (hrootPrefix : ∀ x : RootedWord A, x.tail.length = 0 →
      ∀ y : RootedWord A, x ≤ y → (f y).take N0 = (f x).take N0) :
    ∃ G : MMap M, ∃ N : Nat → Nat, N 0 = N0 ∧ StrictMono N ∧
      (∀ x : RootedWord A, N x.tail.length ≤ (f (G x)).length ∧
        (f (G x)).length < N (x.tail.length+1)) ∧
      ∀ x y : RootedWord A, x ≤ y →
        (f (G y)).take (N x.tail.length) =
        (f (G x)).take (N x.tail.length) := by
  let g := syncState hl f hf N0
  let N : Nat → Nat := fun i => (g i).bound
  let fs : Nat → AmbientShape (A := A) := fun i => (g i).map.map
  have hs : ShapeMap.FusionStable fs := syncState_stable hl f hf N0
  let G : MMap M :=
    ⟨ShapeMap.fusionLimit fs hs, SMTree.fusion_mem M fs (fun i => (g i).map.mem) hs⟩
  have hstage (x : RootedWord A) (j : Nat) (hx : x.tail.length ≤ j) :
      G x = (g j).map x :=
    ShapeMap.fusionLimit_eq_stage fs hs hx
  refine ⟨G,N,rfl,?_,?_,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    exact (syncTransition hl f hf i (g i)).bound_lt
  · intro x
    let i := x.tail.length
    have he : G x = (g i).map x := hstage x i le_rfl
    rw [he]
    refine ⟨?_,(syncTransition hl f hf i (g i)).upper x le_rfl⟩
    change N i ≤ (f ((g i).map x)).length
    cases hi : i with
    | zero =>
      change N0 ≤ (f x).length
      exact hrootLower x hi
    | succ j =>
      have ht := (syncTransition hl f hf j (g j)).lower x (by exact hi)
      exact ht
  · intro x y hxy
    let i := x.tail.length
    have hy : i ≤ y.tail.length := (le_iff.mp hxy).2.length_le
    have hbase : ∀ z : RootedWord A, x ≤ z →
        (f ((g i).map z)).take (N i) = (f ((g i).map x)).take (N i) := by
      cases hi : i with
      | zero => exact hrootPrefix x hi
      | succ j =>
        exact (syncTransition hl f hf j (g j)).prefix_eq x (by exact hi)
    have h := sync_prefix_persists hl f hf N0 i x rfl hbase y.tail.length hy y hxy
    rw [hstage x i le_rfl,hstage y y.tail.length le_rfl]
    exact h

end Concrete
end PosetDiariesFatTrees.RootedWord
