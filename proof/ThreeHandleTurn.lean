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

/-- Try disjoint moves using each edge of a cut triangulation at most
    once. A positive result only needs the one route actually found. -/
def shortPath : Nat → Code → Bool
  | 0, w => w.isEmpty || w.size < (originalFaces w).size+4
  | k+1, w => Id.run do
    if w.isEmpty || w.size < (originalFaces w).size+4 then return true
    let tr := triangulate (cutFaces w) w.size
    let rs := BoundedNormals.bounded tr.opp (Array.mkArray (tr.opp.size/2) 1)
    let children := (rs.map (neighbor tr)).qsort (fun a b => a.size < b.size)
    return children.any (shortPath k)

def exchange (w : Code) : Code := Id.run do
  let mut out := Array.mkArray w.size 0
  for j in [:w.size] do
    let a := w[j]!
    let i : Int := j+1
    out := out.set! (a.natAbs-1) (if a>0 then i else -i)
  return out

def lowerLog : String := include_str "../computations/minimum/genus-three-six-lower.txt"

/-- Read every retained signed presentation, including repetitions.
    The empty option represents an invalid word or a missing path. -/
def checkedPresentations (log : String) : Option (List (Nat × Nat)) := do
  let mut distances := []
  for line in (log.splitOn "\n").map String.trim do
    if line.startsWith "SURVIVOR" then
      let "SURVIVOR" :: count :: "word" :: letters := line.splitOn " " | none
      let n ← count.toNat?
      let w := (← letters.mapM String.toInt?).toArray
      guard (w.size == n && (w.map Int.natAbs).qsort (·<·) == (Array.range n).map (·+1))
      -- Only squares and hexagons occur. Every reduced triangulation
      -- edge is an original band, so bound one exhausts a three-edge path.
      guard (faceProfile w == (n-4,n-12,8))
      let three := shortPath 1 w
      guard (three || shortPath 2 w || shortPath 2 (exchange w))
      distances := (n,if three then 3 else 4) :: distances
  return distances

theorem lower_census_counts : GenusThree.counts lowerLog =
    [[136,0,0,0,0,0], [137,40,5480,1580,1580,0],
     [138,2296,316848,77360,77360,0], [139,38608,5366512,1260996,1260960,36],
     [140,337780,47289200,10727794,10727646,148]] ∧
    (GenusThree.counts lowerLog).all GenusThree.account = true := by native_decide

theorem paths_for_all_presentations :
    (checkedPresentations lowerLog).map (fun ds =>
      ds.length :: ([(139,3),(139,4),(140,3),(140,4)] : List (Nat × Nat)).map
        (fun entry => (ds.filter (fun d => d == entry)).length)) =
    some [184,36,0,132,16] := by native_decide

theorem higher_distance_bounds {six seven eight : Nat} (base : 141 ≤ six)
    (one : 8*six ≤ 3*seven) (two : 8*seven ≤ 3*eight) :
    376 ≤ seven ∧ 1003 ≤ eight := by omega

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
#print axioms lower_census_counts
#print axioms paths_for_all_presentations
#print axioms higher_distance_bounds
#print axioms cost_lower
end ThreeHandleTurn
