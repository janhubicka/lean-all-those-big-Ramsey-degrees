import PosetDiariesFatTrees.GapInsertion

namespace PosetDiariesFatTrees

theorem wordDelta_append_letter {u v : Word} (h : u.length = v.length)
    (a b : Letter) :
    wordDelta (u ++ [a]) (v ++ [b]) =
      max (wordDelta u v) (b.val-a.val) := by
  have he := wordDelta_insert h (m := u.length) le_rfl a b
  have h' : v.insertIdx u.length b = v ++ [b] := by rw [h,List.insertIdx_length_self]
  rw [List.insertIdx_length_self,h'] at he
  exact he

end PosetDiariesFatTrees
