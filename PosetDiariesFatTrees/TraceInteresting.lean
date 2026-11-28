import PosetDiariesFatTrees.IntervalRelations
import PosetDiariesFatTrees.CompressionDistance

/-! A trace step records precisely the interesting levels of a
compatible word family. For a relation event use its new pair and the
verified distance preservation at a boring level. -/
namespace PosetDiariesFatTrees

theorem relationAt_interesting {S : Set Word} (hc : PairwiseCompatible S)
    {n : Nat} (h : RelationAt S n) : Interesting S n := by
  classical
  by_contra hn
  obtain ⟨u,hu,v,hv,_,hbefore,hafter⟩ := new_relation_children hc n h
  let x : level S (n+1) := ⟨u,hu⟩
  let y : level S (n+1) := ⟨v,hv⟩
  have h1 := boring_level_distance hc hn x y
  have h2 := boring_level_distance hc hn y x
  change wordDelta u v = wordDelta (u.take n) (v.take n) at h1
  change wordDelta v u = wordDelta (v.take n) (u.take n) at h2
  exact hbefore (by simpa only [Resolved,h1,h2] using hafter)

theorem traceStep_interesting_iff {S : Set Word} (hc : PairwiseCompatible S)
    {n : Nat} {e : Option DiaryEvent} (h : traceStep S n e) :
    Interesting S n ↔ e ≠ none := by
  classical
  cases e with
  | none =>
    exact ⟨fun hi => False.elim (h hi),fun hn => False.elim (hn rfl)⟩
  | some k =>
    constructor
    · intro _ h'
      cases h'
    · intro _
      cases k with
      | leaf =>
        by_contra hn
        have hcard := boring_card hn
        have hleaf := leafEvent_card (show leafEvent _ _ from h)
        omega
      | split =>
        by_contra hn
        have hcard := boring_card hn
        have hsplit := splitEvent_card (show splitEvent _ _ from h)
        omega
      | newPerp => exact relationAt_interesting hc (Or.inl h)
      | newPrec => exact relationAt_interesting hc (Or.inr h)

/-- Compressing one trace step either retains its new letter or
deletes it, as indicated by the trace. This lemma avoids any appeal
to the actual labels of the event. -/
theorem traceStep_retains {S : Set Word} (hc : PairwiseCompatible S)
    {n : Nat} {e : Option DiaryEvent} (h : traceStep S n e)
    (l : Nat) (w : Word) (a : Letter) (hw : w.length = n) (hl : l ≤ n) :
    relativeShape S l (w ++ [a]) =
      match e with
      | none => relativeShape S l w
      | some _ => relativeShape S l w ++ [a] := by
  classical
  rw [relativeShape_append_letter,hw]
  cases e with
  | none =>
    have hnot : ¬ Interesting S n := h
    simp [hnot,not_lt_of_ge hl]
  | some k =>
    have hi := (traceStep_interesting_iff hc h).mpr (by simp)
    simp [hi]

end PosetDiariesFatTrees
