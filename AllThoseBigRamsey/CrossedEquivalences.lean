import AllThoseBigRamsey.TypeAmalgamation

/-! A uniform singleton action cannot insert a vertex into an empty row–column
intersection when a continuation fills that intersection with two different blocks. -/
namespace AllThoseBigRamsey.CrossedEquivalences

inductive Symbol where
  | row | column | block
  deriving DecidableEq

def language : Language where
  Symbol := Symbol
  arity := fun _ => 2
  arity_pos := fun _ => by decide

private def pair {α : Type} (x y : α) (i : Fin 2) : α :=
  if i.val = 0 then x else y

private theorem map_pair {α β : Type} (f : α → β) (x y : α) :
    (fun i => f (pair x y i)) = pair (f x) (f y) := by
  funext i
  by_cases hi : i.val = 0 <;> simp [pair, hi]

def edge {α : Type} (M : RelStructure language α) (r : Symbol) (u v : α) : Prop :=
  M.rel r (pair u v)

private theorem edge_map {α β : Type} {M : RelStructure language α}
    {N : RelStructure language β} (h : Embedding M N) (r : Symbol) (u v : α) :
    edge M r u v ↔ edge N r (h.toFun u) (h.toFun v) := by
  exact (h.map_rel r (pair u v)).trans
    (Iff.of_eq (congrArg (N.rel r) (map_pair h.toFun u v)))

/-- Three vertices in one joint cell contain two in the same block. -/
def AtMostTwo {α : Type} (M : RelStructure language α) : Prop :=
  ∀ w x y, edge M .row w x → edge M .column w x →
    edge M .row w y → edge M .column w y →
      edge M .block w x ∨ edge M .block w y ∨ edge M .block x y

theorem two_blocks_distinguished {α : Type} {M : RelStructure language α}
    (blocks : Equivalence (edge M .block)) (cap : AtMostTwo M)
    {w x y : α} (rx : edge M .row w x) (cx : edge M .column w x)
    (ry : edge M .row w y) (cy : edge M .column w y) (xy : ¬ edge M .block x y) :
    ¬ (edge M .block w x ↔ edge M .block w y) := by
  intro same
  rcases cap w x y rx cx ry cy with wx | wy | both
  · exact xy (blocks.trans (blocks.symm wx) (same.mp wx))
  · exact xy (blocks.trans (blocks.symm (same.mpr wy)) wy)
  · exact xy both

private theorem singleton_base_edge {a : Nat} {A : RelStructure language (Fin a)}
    (D : Continuation A) (r : Symbol) (w : Fin a) (x : D.ambient.Carrier) :
    edge (D.typeOf (fun _ : Fin 1 => x)).diagram r (.inl w) (.inr 0) ↔
      edge D.ambient.relStructure r (D.base.toFun w) x := by
  exact Iff.of_eq (congrArg (D.ambient.relStructure.rel r)
    (map_pair (evaluate D.base.toFun (fun _ : Fin 1 => x)) (.inl w) (.inr 0)))

/-- A type-map approximation must give equal answers on the two future
singletons. The bound of two blocks and the embedding give opposite answers. -/
theorem no_approximating_insertion {a b n : Nat} (hn : 1 ≤ n)
    {A : RelStructure language (Fin a)} {B : RelStructure language (Fin b)}
    {D : Continuation A} {E : Continuation B}
    (F : FullTypeMap n (EnumeratedStructure.ofFin A) (EnumeratedStructure.ofFin B))
    (h : OrderedEmbedding D.ambient E.ambient)
    {x y : D.ambient.Carrier} (w : Fin b)
    (hx : D.FutureTuple (fun _ : Fin 1 => x)) (hy : D.FutureTuple (fun _ : Fin 1 => y))
    (same : D.typeOf (fun _ : Fin 1 => x) = D.typeOf (fun _ : Fin 1 => y))
    (sep : ¬ edge D.ambient.relStructure .block x y)
    (blocks : Equivalence (edge E.ambient.relStructure .block)) (cap : AtMostTwo E.ambient.relStructure)
    (rx : edge E.ambient.relStructure .row (E.base.toFun w) (h.toFun x))
    (cx : edge E.ambient.relStructure .column (E.base.toFun w) (h.toFun x))
    (ry : edge E.ambient.relStructure .row (E.base.toFun w) (h.toFun y))
    (cy : edge E.ambient.relStructure .column (E.base.toFun w) (h.toFun y)) :
    ¬ Continuation.Approximates F D E h := by
  intro approx
  have eqTypes := (approx.on_types 1 hn _ hx).trans
    ((congrArg (F.onType 1 hn) same).trans (approx.on_types 1 hn _ hy).symm)
  have heq := congrArg (fun t : FullType B 1 => edge t.diagram .block (.inl w) (.inr 0)) eqTypes
  have sep' := fun rel => sep ((edge_map h.toEmbedding .block x y).mpr rel)
  exact two_blocks_distinguished blocks cap rx cx ry cy sep'
    ((singleton_base_edge E .block w _).symm.trans
      ((Iff.of_eq heq).trans (singleton_base_edge E .block w _)))

structure Legal {α : Type} (M : RelStructure language α) : Prop where
  equiv : ∀ r, Equivalence (edge M r)
  refineRow : ∀ x y, edge M .block x y → edge M .row x y
  refineColumn : ∀ x y, edge M .block x y → edge M .column x y
  cap : AtMostTwo M

private def label : Symbol → Nat → Nat
  | .row, i => if i = 1 then 1 else 0
  | .column, i => if i = 0 then 1 else 0
  | .block, i => i

/-- The first two vertices are the anchors. Vertices 2 and 3 lie in the
crossed cell, and all four vertices lie in distinct blocks. -/
def diagram (n : Nat) : RelStructure language (Fin n) where
  rel := fun r t => label r (t (0 : Fin 2)).val = label r (t (1 : Fin 2)).val

/-- The two-anchor base followed by one vertex from each block of the crossed cell. -/
def crossedContinuation : Continuation (diagram 2) where
  ambient := EnumeratedStructure.ofFin (diagram 4)
  base := {
    toFun := fun i => i.castLE (by decide : 2 ≤ 4)
    injective := fun h => Fin.ext (congrArg (fun x : Fin 4 => x.val) h)
    map_rel := fun _ _ => Iff.rfl
    increasing := fun h => h }
  base_index := fun _ => rfl

theorem crossedContinuation_legal : Legal (diagram 4) where
  equiv := fun _ => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  refineRow := fun _ _ h => congrArg (label .row) h
  refineColumn := fun _ _ h => congrArg (label .column) h
  cap := by
    unfold AtMostTwo edge diagram pair label
    decide

private def name (x : Fin 4) (i : Sum (Fin 2) (Fin 1)) : Nat :=
  (evaluate crossedContinuation.base.toFun (fun _ : Fin 1 => x) i).val

private theorem same_labels (r : Symbol) (i j : Sum (Fin 2) (Fin 1)) :
    (label r (name 2 i) = label r (name 2 j)) ↔
      (label r (name 3 i) = label r (name 3 j)) := by
  cases r <;> cases i <;> cases j <;> decide +revert

theorem crossed_singleton_types :
    crossedContinuation.typeOf (fun _ : Fin 1 => (2 : Fin 4)) =
      crossedContinuation.typeOf (fun _ : Fin 1 => (3 : Fin 4)) := by
  apply FullType.ext_diagram
  intro r t
  exact same_labels r (t (0 : Fin 2)) (t (1 : Fin 2))

private theorem source_future (x : Fin 4) (hx : 2 ≤ x.val) :
    crossedContinuation.FutureTuple (fun _ : Fin 1 => x) := by
  refine ⟨fun _ => hx, ?_⟩
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- No class map with the required inclusion on the base exists, regardless
of its actions on other types. The two maps from the empty root which form
the original TRAP square are constructed in the manuscript. -/
theorem no_class_insertion {n : Nat} (hn : 1 ≤ n)
    (F : FullTypeMap n (EnumeratedStructure.ofFin (diagram 2))
      (EnumeratedStructure.ofFin (diagram 3)))
    (over : ∀ i : Fin 2, F.base.toFun i = i.castSucc) :
    ¬ ClassTypeRespectingMap (fun M => Legal M.relStructure) F := by
  intro classMap
  obtain ⟨E, h, legal, _, approx⟩ := classMap.2 crossedContinuation crossedContinuation_legal
  have anchor (r : Symbol) (a : Fin 2) (x : Fin 4)
      (left : edge (diagram 3) r 2 a.castSucc)
      (right : edge (diagram 4) r (crossedContinuation.base.toFun a) x) :
      edge E.ambient.relStructure r (E.base.toFun (2 : Fin 3)) (h.toFun x) := by
    have wa := (edge_map E.base.toEmbedding r (2 : Fin 3) a.castSucc).mp left
    have ax := (edge_map h.toEmbedding r (crossedContinuation.base.toFun a) x).mp right
    rw [approx.on_base a, over a] at ax
    exact (legal.equiv r).trans wa ax
  apply no_approximating_insertion hn F h 2 (source_future 2 (by decide))
    (source_future 3 (by decide)) crossed_singleton_types (by change ¬ (2 : Nat) = 3; decide)
    (legal.equiv .block) legal.cap (anchor .row 0 2 rfl rfl)
    (anchor .column 1 2 rfl rfl) (anchor .row 0 3 rfl rfl)
    (anchor .column 1 3 rfl rfl) approx

end AllThoseBigRamsey.CrossedEquivalences
