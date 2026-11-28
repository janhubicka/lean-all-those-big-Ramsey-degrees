import PosetDiariesFatTrees.TypeTransfer

/-! The order-theoretic core of rooted amalgamation. An arbitrary (possibly
infinite) embedded domain is controlled by a finite part if each point
outside that part is bracketed by two finite witnesses having the same
relations to the new point. -/
namespace PosetDiariesFatTrees.OneType

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- For any points in the old domain outside the finite part, the bounds
lie in the finite part and the new point has exactly the same strict
comparisons to both bounds and to the point between them. -/
def HasBounds (D : Set P) (F : Set D) (q : P) : Prop :=
  ∀ z : D, z ∉ F → ∃ l u : D, l ∈ F ∧ u ∈ F ∧
    l.val < z.val ∧ z.val < u.val ∧
    (q < l.val ↔ q < z.val) ∧ (q < u.val ↔ q < z.val) ∧
    (l.val < q ↔ z.val < q) ∧ (u.val < q ↔ z.val < q)

theorem relations_from_bounds {D : Set P} {F : Set D} {q : P}
    (g : D ↪o Q) (hb : HasBounds D F q) (y : Q)
    (hf : ∀ x : D, x ∈ F →
      (g x < y ↔ x.val < q) ∧ (y < g x ↔ q < x.val)) :
    ∀ z : D, (g z < y ↔ z.val < q) ∧ (y < g z ↔ q < z.val) := by
  intro z
  by_cases hz : z ∈ F
  · exact hf z hz
  · obtain ⟨l,u,hl,hu,hlz,hzu,hql,hqu,hlq,huq⟩ := hb z hz
    have hgl : g l < g z := g.lt_iff_lt.mpr (show l < z from hlz)
    have hgu : g z < g u := g.lt_iff_lt.mpr (show z < u from hzu)
    constructor
    · constructor
      · intro hzy
        exact hlq.mp ((hf l hl).1.mp (lt_trans hgl hzy))
      · intro hzq
        exact lt_trans hgu ((hf u hu).1.mpr (huq.mpr hzq))
    · constructor
      · intro hyz
        exact hqu.mp ((hf u hu).2.mp (lt_trans hyz hgu))
      · intro hqz
        exact lt_trans ((hf l hl).2.mpr (hql.mpr hqz)) hgl

/-- Freshness on the finite part implies freshness everywhere: if a new
point equalled an old point between the bounds, its comparisons with
those two bounds would contradict equality of their types. -/
theorem fresh_from_bounds {D : Set P} {F : Set D} {q : P}
    (g : D ↪o Q) (hb : HasBounds D F q) (y : Q)
    (hf : ∀ x : D, x ∈ F →
      (g x < y ↔ x.val < q) ∧ (y < g x ↔ q < x.val))
    (hnew : ∀ x : D, x ∈ F → y ≠ g x) :
    y ∉ Set.range g := by
  rintro ⟨z,hz⟩
  by_cases hzf : z ∈ F
  · exact hnew z hzf hz.symm
  · obtain ⟨l,u,hl,hu,hlz,hzu,hql,hqu,hlq,huq⟩ := hb z hzf
    have hgl : g l < y := by
      rw [← hz]
      exact g.lt_iff_lt.mpr (show l < z from hlz)
    have hgu : y < g u := by
      rw [← hz]
      exact g.lt_iff_lt.mpr (show z < u from hzu)
    have h₁ : z.val < q := hlq.mp ((hf l hl).1.mp hgl)
    have h₂ : q < z.val := hqu.mp ((hf u hu).2.mp hgu)
    exact (lt_irrefl q) (lt_trans h₂ h₁)

/-- Restrict the old embedding to the finite part and use one-point
extension there. The preceding two lemmas upgrade the result to the
entire domain, including freshness and both comparisons. -/
theorem realize_over_bounded_domain {D : Set P} {F : Set D} {q : P}
    (g : D ↪o Q) (hF : F.Finite) (hb : HasBounds D F q)
    (hQ : OnePointExtensionProperty Q) :
    ∃ y : Q, y ∉ Set.range g ∧
      ∀ z : D, (g z < y ↔ z.val < q) ∧ (y < g z ↔ q < z.val) := by
  let W : Set Q := g '' F
  have hW : W.Finite := hF.image g
  let t : OneType W :=
    { lower := {x | ∃ z : D, z.val < q ∧ g z = x.val}
      upper := {x | ∃ z : D, q < z.val ∧ g z = x.val}
      lower_closed := by
        intro a b hab hb
        obtain ⟨z,hz,he⟩ := a.property
        obtain ⟨w,hw,hw'⟩ := hb
        refine ⟨z, lt_of_le_of_lt ?_ hw, he⟩
        change z.val ≤ w.val
        apply g.le_iff_le.mp
        rw [he,hw']
        exact hab
      upper_closed := by
        intro a b hab ha
        obtain ⟨z,hz,he⟩ := b.property
        obtain ⟨w,hw,hw'⟩ := ha
        refine ⟨z, lt_of_lt_of_le hw ?_, he⟩
        change w.val ≤ z.val
        apply g.le_iff_le.mp
        rw [hw',he]
        exact hab
      cross := by
        intro a ha b hb
        obtain ⟨z,hz,he⟩ := ha
        obtain ⟨w,hw,hw'⟩ := hb
        change a.val < b.val
        rw [← he, ← hw']
        exact g.lt_iff_lt.mpr (show z < w from (lt_trans hz hw : z.val < w.val)) }
  obtain ⟨y,hy,hr⟩ := hQ W hW t
  have hf : ∀ x : D, x ∈ F →
      (g x < y ↔ x.val < q) ∧ (y < g x ↔ q < x.val) := by
    intro x hx
    have hh := hr ⟨g x, ⟨x,hx,rfl⟩⟩
    constructor
    · constructor
      · intro hxy
        obtain ⟨z,hz,he⟩ := hh.1.mpr hxy
        have e := g.injective he
        simpa [e] using hz
      · intro hxq
        exact hh.1.mp ⟨x,hxq,rfl⟩
    · constructor
      · intro hyx
        obtain ⟨z,hz,he⟩ := hh.2.mpr hyx
        have e := g.injective he
        simpa [e] using hz
      · intro hqx
        exact hh.2.mp ⟨x,hqx,rfl⟩
  have hnew : ∀ x : D, x ∈ F → y ≠ g x := by
    intro x hx e
    exact hy ⟨x,hx,e.symm⟩
  exact ⟨y, fresh_from_bounds g hb y hf hnew, relations_from_bounds g hb y hf⟩

end PosetDiariesFatTrees.OneType
