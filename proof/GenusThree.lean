import FiniteDiagrams
import ProgressiveBounds

/-! A genus-three four-distance witness and the arithmetic passage from
genus-specific estimates to an overall minimum. -/
namespace GenusThree
open FiniteDiagrams

def seventeen : Code := #[1,12,8,15,5,11,7,3,9,16,6,2,13,14,4,10,17]

def fills (s : Code) : Bool :=
  !s.isEmpty && 2+s.size == (originalFaces s).size+6

def children : Nat × Bool := Id.run do
  let tr := triangulate (cutFaces seventeen) seventeen.size
  let all := routes tr.opp 2
  return (all.size,all.all (fun r => fills (neighbor tr r)))

theorem all_first_moves_fill : fills seventeen = true ∧ children = (496,true) := by
  native_decide

def followIn (word : Code) (steps : List (Array Nat × Nat)) : Bool := Id.run do
  let mut s := word
  for (w, expected) in steps do
    let tr := triangulate (cutFaces s) s.size
    let some r := normalRoute tr.opp (sideEdges tr.opp) w | return false
    s := neighbor tr r
    if s.size != expected then return false
  return !fills s

def checkSteps := followIn seventeen
  [(#[1,0,1,0,1,1,0,1,0,0,0,1],5),(#[0,0,0,0,0,0,0,0,1,1,1,0],1)]

theorem four_edge_path : checkSteps = true := by native_decide

def upperLog : String := include_str "../computations/minimum/genus-three-upper.txt"
def upper89 : Code := Id.run do
  let some row := (upperLog.splitOn "\n").find? (fun row => row.startsWith "89 ")
    | return #[]
  let some values := ((row.trim.splitOn " ").drop 1).mapM String.toInt? | return #[]
  return values.toArray

def within : Nat → Code → StateM RouteCache Bool
  | 0, s => fun cache => (!fills s,cache)
  | k+1, s => fun cache =>
    if !fills s then (true,cache) else
      let tr := triangulate (cutFaces s) s.size
      let (row,next) := getRoutes tr.opp (coordinateBound tr k) cache
      visit (fun r => within k (neighbor tr r)) row.val.toList next

theorem distance_five_upper_computation :
    upper89.size = 89 ∧ faceProfile upper89 = (85,77,8) ∧
    ((within 2 upper89).run {}).1 = false ∧
    followIn upper89 [(#[1,0,1,1,0,0,1,0,0,0,0,1],23),
      (#[0,0,0,0,0,0,0,1,1,0,0,0],5),(#[1,0,1,0,0,0,0,0,0,0,0,0],1)] = true := by
  native_decide

def fourLog : String := include_str "../computations/minimum/genus-three-four.txt"
def fiveLog : String := include_str "../computations/minimum/genus-three-five.txt"
def extraLog : String := include_str "../computations/minimum/genus-three-extra.txt"

def counts (log : String) : List (List Nat) :=
  ((log.splitOn "\n").map String.trim).filterMap fun line =>
    match line.splitOn " " with
    | ["ROW",n,"widths",w,"shifts",s,"connected",c,"paths",p,"survivors",h] =>
      [n,w,s,c,p,h].mapM String.toNat?
    | _ => none

def account (row : List Nat) : Bool :=
  match row with
  | [n,w,s,c,p,h] => w*n == s && c ≤ s && p+h == c
  | _ => false

theorem genus_three_ledger :
    counts fourLog = [[14,2,28,8,8,0],[15,279,4185,970,970,0],
      [16,3954,63264,13445,13445,0],[17,26933,457861,104420,104292,128]] ∧
    counts fiveLog = [[46,2,92,32,32,0],[47,752,35344,8542,8542,0],
      [48,16055,770640,170310,170310,0],[49,153582,7525518,1665088,1665088,0]] ∧
    counts extraLog = [[50,915781,45789050,9983165,9983165,0]] ∧
    ((counts fourLog ++ counts fiveLog ++ counts extraLog).all account) = true := by native_decide

/-- With the 46--49 exclusions, the rank-five graph bound closes the gap. -/
theorem genus_three_distance_six {five six : Nat} (excluded : 50 ≤ five)
    (spine : 8*five ≤ 3*six) : 134 ≤ six := by omega

theorem genus_three_through_fifty {five six : Nat} (excluded : 51 ≤ five)
    (spine : 8*five ≤ 3*six) : 136 ≤ six := by omega

theorem higher_distances {six seven eight : Nat}
    (base : 136 ≤ six) (next : 8*six ≤ 3*seven) (last : 8*seven ≤ 3*eight) :
    363 ≤ seven ∧ 968 ≤ eight := by omega

theorem larger_genera {three four five six : Nat} (euler : 7 ≤ three)
    (h4 : 10*three ≤ 3*four) (h5 : 10*four ≤ 3*five) (h6 : 10*five ≤ 3*six) :
    24 ≤ four ∧ 80 ≤ five ∧ 267 ≤ six := by omega

theorem overall_distance_six (m : Nat → Nat) (two : m 2 = 132)
    (three : 134 ≤ m 3) (large : ∀ g, 4 ≤ g → 267 ≤ m g) :
    (∀ g, 2 ≤ g → 132 ≤ m g) ∧ ∀ g, 2 ≤ g → m g = 132 → g = 2 := by
  constructor
  · intro g hg
    by_cases h : 4 ≤ g
    · exact Nat.le_trans (by decide) (large g h)
    · have cases : g = 2 ∨ g = 3 := by omega
      rcases cases with rfl | rfl <;> omega
  · intro g hg eq
    by_cases gt : 4 ≤ g
    · have := large g gt
      omega
    · have cases : g = 2 ∨ g = 3 := by omega
      rcases cases with h | rfl
      · exact h
      · omega

#print axioms all_first_moves_fill
#print axioms four_edge_path
#print axioms distance_five_upper_computation
#print axioms genus_three_ledger
#print axioms genus_three_distance_six
#print axioms genus_three_through_fifty
#print axioms higher_distances
#print axioms larger_genera
#print axioms overall_distance_six
end GenusThree
