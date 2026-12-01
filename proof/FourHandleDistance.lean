import BoundedNormals
import SquareBound

/-! Evaluate both levels of the four-edge exclusion directly from the
    signed word, without reading an external branch ledger. -/
namespace FourHandleDistance

theorem first_moves :
    (BoundedNormals.firstMoves SquareBound.genusFour 2).2.size = 9215 := by native_decide

theorem four_edge_exclusion :
    BoundedNormals.excludesFour SquareBound.genusFour 4 0 9215 = (true,712752) := by
  native_decide

#print axioms first_moves
#print axioms four_edge_exclusion
end FourHandleDistance
