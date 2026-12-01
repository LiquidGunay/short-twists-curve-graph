import BoundedNormals
import GenusThree

/-! The distance-four input, its unit twist, and the boundary ledger for
    the sharp genus-three displacement-six cost. -/
namespace ThreeHandleTurn
open FiniteDiagrams

def seed : Code := #[1,14,9,-18,-11,-16,5,20,-7,-2,-17,4,19,-8,-13,-6,15,10,3,-12]
def imageWord := twist seed 1

theorem seed_and_image : faceProfile seed = (16,8,8) ∧
    ((GenusThree.within 1 seed).run {}).1 = false ∧
    ((GenusThree.within 2 seed).run {}).1 = true ∧
    imageWord.size = 400 ∧ faceProfile imageWord = (396,388,8) := by native_decide

def firstMoveSizes : Array Nat := Id.run do
  let (tr,rs) := BoundedNormals.firstMoves imageWord 3
  return (rs.map fun r => r.foldl (fun n step => n+tr.bands[step.1]!.size) 0).qsort (·<·)

def ledger : String := include_str "../computations/minimum/genus-three-six-branches.csv"

def agrees : Bool := Id.run do
  let mut sizes := #[]
  let mut nextLevel := 0
  let mut lastLevel := 0
  for line in (ledger.trim.splitOn "\n").drop 1 do
    let [idx,n,digest,no,one,three,two] := line.trim.splitOn "," | return false
    let some [i,c,d,r,p,q] := [idx,n,no,one,three,two].mapM String.toNat? | return false
    if i != sizes.size || digest.length != 64 || d != 0 || r != 1 then return false
    sizes := sizes.push c
    nextLevel := nextLevel+p
    lastLevel := lastLevel+q
  return sizes.size == 6338 && sizes.qsort (·<·) == firstMoveSizes &&
    nextLevel == 2783106 && lastLevel == 58357014

theorem full_first_move_sizes_and_ledger : agrees = true := by native_decide

/-- The surface argument forces at least 17 axis crossings. At one turn
    the exclusions through 19 force at least 20. -/
theorem cost_lower {k i : Nat} (hk : 1 ≤ k) (hi : 17 ≤ i)
    (unit : k=1 → 20 ≤ i) : 400 ≤ k*i^2 := by
  by_cases h : k=1
  · have h20 := unit h
    subst k
    simpa [Nat.pow_succ] using Nat.mul_le_mul h20 h20
  · have h2 : 2 ≤ k := by omega
    have hp : 17*17 ≤ i*i := Nat.mul_le_mul hi hi
    exact Nat.le_trans (by decide : 400 ≤ 2*(17*17))
      (by simpa [Nat.pow_succ] using Nat.mul_le_mul h2 hp)

#print axioms seed_and_image
#print axioms full_first_move_sizes_and_ledger
#print axioms cost_lower
end ThreeHandleTurn
