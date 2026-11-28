import PosetDiariesFatTrees.LevelTransport

/-! Construct an ambient shape map from arbitrary increasing copied
levels and non-expansive inserted coordinates. This is the constructive
direction used in the converse lifting lemma. -/
namespace PosetDiariesFatTrees.RootedWord

open SuccessorTree

variable {A : Set Word} [Finite A] [Nonempty A]

structure InsertionScheme (A : Set Word) where
  height : Nat → Nat
  strict : StrictMono height
  label : Nat → Nat → RootedWord A → Letter
  nonexpansive : ∀ r j, j < height r → (∀ i < r, height i < j) →
    ∀ x y : RootedWord A, x.tail.length = r → y.tail.length = r →
      (label r j y).val ≤ (label r j x).val + wordDelta x.absolute y.absolute

namespace InsertionScheme

variable (D : InsertionScheme A)

theorem height_ge (n : Nat) : n ≤ D.height n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h : D.height n < D.height (n+1) := D.strict (Nat.lt_succ_self n)
    omega

private theorem first_exists (j : Nat) : ∃ r, j ≤ D.height r :=
  ⟨j,D.height_ge j⟩

noncomputable def first (j : Nat) : Nat :=
  Nat.find (D.first_exists j)

theorem first_spec (j : Nat) : j ≤ D.height (D.first j) :=
  Nat.find_spec (D.first_exists j)

theorem first_le {j r : Nat} (h : j ≤ D.height r) : D.first j ≤ r :=
  Nat.find_min' (D.first_exists j) h

theorem before_first (j : Nat) {r : Nat} (h : r < D.first j) :
    D.height r < j :=
  Nat.lt_of_not_ge (Nat.find_min (D.first_exists j) h)

theorem first_eq {j r : Nat} (h : j ≤ D.height r)
    (hp : ∀ i < r, D.height i < j) : D.first j = r := by
  apply Nat.le_antisymm (D.first_le h)
  by_contra! hlt
  have he := hp (D.first j) hlt
  have hf := D.first_spec j
  omega

theorem first_at_height (r : Nat) : D.first (D.height r) = r :=
  D.first_eq le_rfl (fun i hi => D.strict hi)

noncomputable def read (x : RootedWord A) (j : Nat) : Letter :=
  if j = D.height (D.first j) then letterAt x.tail (D.first j)
  else D.label (D.first j) j (cut x (D.first j))

noncomputable def build (x : RootedWord A) : RootedWord A :=
  ⟨x.root,List.ofFn (fun i : Fin (D.height x.tail.length) => D.read x i.val)⟩

@[simp] theorem build_length (x : RootedWord A) :
    (D.build x).tail.length = D.height x.tail.length := by
  simp [build]

theorem build_read (x : RootedWord A) {j : Nat} (hj : j < D.height x.tail.length) :
    letterAt (D.build x).tail j = D.read x j := by
  change letterAt (List.ofFn (fun i : Fin (D.height x.tail.length) => D.read x i.val)) j = _
  simp [letterAt,List.getElem?_ofFn,hj]

theorem build_copy (x : RootedWord A) {i : Nat} (hi : i < x.tail.length) :
    letterAt (D.build x).tail (D.height i) = letterAt x.tail i := by
  rw [D.build_read x (D.strict hi)]
  simp [read,D.first_at_height]

theorem build_gap (x : RootedWord A) {r j : Nat} (hx : r ≤ x.tail.length)
    (hj : j < D.height r) (hp : ∀ i < r, D.height i < j) :
    letterAt (D.build x).tail j = D.label r j (cut x r) := by
  rw [D.build_read x (lt_of_lt_of_le hj (D.strict.monotone hx))]
  simp [read,D.first_eq hj.le hp,ne_of_lt hj]

theorem read_prefix {x y : RootedWord A} (hxy : x ≤ y)
    {j : Nat} (hj : j < D.height x.tail.length) :
    D.read x j = D.read y j := by
  have hr : D.first j ≤ x.tail.length := D.first_le hj.le
  unfold read
  split
  · rename_i he
    have hr' : D.first j < x.tail.length := by
      by_contra! hn
      have eq : D.first j = x.tail.length := by omega
      rw [eq] at he
      omega
    exact letterAt_prefix (le_iff.mp hxy).2 hr'
  · rw [cut_agrees_of_le hxy hr]

theorem build_prefix {x y : RootedWord A} (hxy : x ≤ y) : D.build x ≤ D.build y := by
  refine ⟨(le_iff.mp hxy).1,?_⟩
  have hlen := (le_iff.mp hxy).2.length_le
  apply List.prefix_iff_getElem.mpr
  refine ⟨by rw [D.build_length,D.build_length]; exact D.strict.monotone hlen,?_⟩
  intro j hj
  have hjx : j < D.height x.tail.length := by
    simpa only [D.build_length] using hj
  have hjy : j < D.height y.tail.length := lt_of_lt_of_le hjx (D.strict.monotone hlen)
  rw [← letterAt_get (D.build x).tail j hj,
    ← letterAt_get (D.build y).tail j (by rwa [D.build_length])]
  rw [D.build_read x hjx,D.build_read y hjy,D.read_prefix hxy hjx]

theorem build_injective : Function.Injective D.build := by
  intro x y h
  have hlen := congrArg (fun z : RootedWord A => z.tail.length) h
  rw [D.build_length,D.build_length] at hlen
  have he := D.strict.injective hlen
  apply RootedWord.ext
  · have hr := congrArg (fun z : RootedWord A => z.root) h
    exact hr
  · apply List.ext_getElem he
    intro i hi hj
    rw [← letterAt_get x.tail i hi,← letterAt_get y.tail i hj,
      ← D.build_copy x hi,← D.build_copy y hj,h]

theorem build_child_le (x : RootedWord A) (c : Letter) :
    child (D.build x) c ≤ D.build (child x c) := by
  have hx : x ≤ child x c := (child_cover x c).lt.le
  have hp := (le_iff.mp (D.build_prefix hx)).2
  have hchild : (child x c).tail.length = x.tail.length+1 := by simp [child]
  have hc : x.tail.length < (child x c).tail.length := by omega
  have hi : D.height x.tail.length < (D.build (child x c)).tail.length := by
    rw [D.build_length]
    exact D.strict hc
  have he : letterAt (D.build (child x c)).tail (D.height x.tail.length) = c := by
    rw [D.build_copy _ hc]
    exact letterAt_append_singleton x.tail c
  have ht : (D.build (child x c)).tail.take (D.height x.tail.length) =
      (D.build x).tail := by
    have h := List.prefix_iff_eq_take.mp hp
    rw [D.build_length] at h
    exact h.symm
  refine ⟨rfl,?_⟩
  change (D.build x).tail ++ [c] <+: (D.build (child x c)).tail
  have hc' : (D.build (child x c)).tail[D.height x.tail.length] = c :=
    (letterAt_get _ _ hi).symm.trans he
  have hstep : (D.build x).tail ++ [c] =
      (D.build (child x c)).tail.take (D.height x.tail.length+1) := by
    calc
      (D.build x).tail ++ [c] =
          (D.build (child x c)).tail.take (D.height x.tail.length) ++
            [(D.build (child x c)).tail[D.height x.tail.length]] := by rw [ht,hc']
      _ = (D.build (child x c)).tail.take (D.height x.tail.length+1) :=
        List.take_append_getElem hi
  rw [hstep]
  exact List.take_prefix _ _


noncomputable def toShapeMap : AmbientShape (A := A) where
  toFun := D.build
  injective' := D.build_injective
  level_preserving' := by
    intro x y h
    change x.tail.length = y.tail.length at h
    change (D.build x).tail.length = (D.build y).tail.length
    rw [D.build_length,D.build_length,h]
  weak_succ' := by
    intro x y p c h
    change successor x p c = some y at h
    cases p with
    | cons z p => simp [successor] at h
    | nil =>
      have he : child x c = y := Option.some.inj h
      subst y
      exact ⟨child (D.build x) c,rfl,D.build_child_le x c⟩
  root_le' := by
    intro x hx
    change x.tail.length = 0 at hx
    refine ⟨rfl,?_⟩
    rw [List.length_eq_zero_iff.mp hx]
    exact List.nil_prefix

theorem toShapeMap_mem {l : Nat} (hl : ∀ a ∈ A, a.length = l) :
    D.toShapeMap ∈ isometricMaps (A := A) := by
  apply isometric_of_insertionData hl
  refine ⟨D.height,D.strict,fun x => ⟨rfl,D.build_length x⟩,?_ ,?_⟩
  · intro x i hi
    exact D.build_copy x hi
  · intro r j hj hp
    exact ⟨D.label r j,D.nonexpansive r j hj hp,
      fun x hx => D.build_gap x hx hj hp⟩

end InsertionScheme
end PosetDiariesFatTrees.RootedWord
