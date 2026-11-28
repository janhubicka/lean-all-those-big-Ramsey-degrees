import PosetDiariesFatTrees.BoringLevels

/-! The non-boring letters are determined by the event, its designated
vertices, and the old level structure. These formulas are invariant
under a level isomorphism. -/
namespace PosetDiariesFatTrees

namespace LevelIso

variable {B C : Set Word} (e : LevelIso B C)

theorem val_eq_iff (x y : B) :
    (e.equiv x).val = (e.equiv y).val ↔ x.val = y.val := by
  constructor
  · intro h
    exact congrArg Subtype.val (e.equiv.injective (Subtype.ext h))
  · intro h
    exact congrArg (fun z : B => (e.equiv z).val) (Subtype.ext h)

theorem perp_iff (x y : B) :
    perp x.val y.val ↔ perp (e.equiv x).val (e.equiv y).val := by
  unfold perp
  rw [← e.coord_iff x y,← e.coord_iff y x]

theorem wordLE_iff (x y : B) :
    wordLE x.val y.val ↔ wordLE (e.equiv x).val (e.equiv y).val := by
  unfold wordLE
  rw [e.val_eq_iff x y,← e.prec_iff x y]

theorem related_iff (x y : B) :
    related x.val y.val ↔ related (e.equiv x).val (e.equiv y).val := by
  unfold related
  rw [← e.wordLE_iff x y,← e.wordLE_iff y x,← e.perp_iff x y]

theorem splitLetter_eq (w z : B) :
    splitLetter (e.equiv w).val (e.equiv z).val =
      splitLetter w.val z.val := by
  classical
  unfold splitLetter
  rw [← e.lex_iff z w]

theorem perpLetter_eq (v w z : B) :
    perpLetter (e.equiv v).val (e.equiv w).val (e.equiv z).val =
      perpLetter v.val w.val z.val := by
  classical
  unfold perpLetter
  simp only [← e.lex_iff z v,← e.lex_iff v z,← e.lex_iff z w,
    ← e.perp_iff z v,e.val_eq_iff z w]

theorem precLetter_eq (v w z : B) :
    precLetter (e.equiv v).val (e.equiv w).val (e.equiv z).val =
      precLetter v.val w.val z.val := by
  classical
  unfold precLetter
  simp only [← e.lex_iff z v,← e.perp_iff z v,← e.lex_iff v z,
    ← e.lex_iff z w,← e.lex_iff w z,← e.perp_iff w z,
    e.val_eq_iff z v]

end LevelIso
end PosetDiariesFatTrees
