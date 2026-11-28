import PosetDiariesFatTrees.CopyApproximations

namespace PosetDiariesFatTrees.CopySpace

variable {s : Nat → Word}

/-- Product topology of the literal recorded approximations. -/
def approximationTopology : TopologicalSpace (Copy s) :=
  TopologicalSpace.induced (fun X => fun n => approx n X)
    (@Pi.topologicalSpace Nat (fun n => Approx s n) (fun _ => ⊥))

end PosetDiariesFatTrees.CopySpace
