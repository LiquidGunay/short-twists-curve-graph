import SevenExample

/-! The 48-crossing seed and its unit twist. Lean constructs their signed
words, an eight-edge upper certificate, and the list of possible first
moves for a seven-edge shortcut. The per-branch exclusions are external. -/
namespace ShortTwists.Minimum
open FiniteDiagrams

def eightSeed := exampleWord 48 [5,10,9,9,5,10] 27
def eightWord := twist eightSeed 1

def eightSteps : List (Array Nat) :=
  [#[0,0,0,1,1,0], #[0,0,0,1,1,0], #[1,0,1,0,0,0],
   #[0,0,0,1,0,1], #[0,0,0,0,1,1], #[0,0,0,0,1,1]]

theorem eight_seed_distance :
    eightSeed.size = 48 ∧ exactTest eightSeed 5 = true ∧ eightWord.size = 2304 := by
  native_decide

theorem eight_positive_search : Search 6 eightWord :=
  checkPath_sound eightSteps eightWord (by native_decide)

theorem eight_root_list :
    terminal eightWord = false ∧ (candidates eightWord 4).length = 402 := by
  native_decide

/-- The C++ answers are stored in order of increasing crossing count. For
    each repeated signed diagram the row names an earlier representative.
    The external checker compares the complete two signed diagrams. -/
def branchLog : String := include_str "../computations/minimum/eight-twist-branches.csv"

def checkLedger : Bool := Id.run do
  let lines := ((branchLog.splitOn "\n").map String.trim).filter (· != "")
  if lines.head? != some "branch,intersections,within_six,representative" then return false
  let mut sizes : Array Nat := #[]
  let mut reps : Array Nat := #[]
  let mut previous := 0
  for line in lines.drop 1 do
    let some [i,n,answer,r] := (line.splitOn ",").mapM String.toNat? | return false
    if i != sizes.size || n < previous || answer != 0 || r > i then return false
    if r < i && (sizes[r]? != some n || reps[r]? != some r) then return false
    sizes := sizes.push n
    reps := reps.push r
    previous := n
  return sizes.size == 402 && sizes[0]? == some 720 && previous == 9840

theorem all_branch_rows : checkLedger = true := by native_decide

/-- Every possible seven-edge shortcut begins at one of the 402
enumerated routes, after which the remaining budget is six. -/
theorem eight_of_branch_exclusions {X : Type*} [TopologicalSpace X]
    (G : GeometricSearch X) {a b : Vertex X} (h : G.represents eightWord a b)
    (excluded : ∀ r ∈ candidates eightWord 4, ¬ Search 4 (neighbor (cut eightWord) r)) :
    CurveDistance.AtDistance Adjacent a b 8 := by
  apply checked_distance G h (by decide)
  apply (exactTest_iff 8 eightWord).mpr
  constructor
  · rintro (terminalCase | ⟨r, hr, rest⟩)
    · exact Bool.noConfusion (eight_root_list.1.symm.trans terminalCase)
    · exact excluded r hr rest
  · exact eight_positive_search

#print axioms eight_seed_distance
#print axioms eight_positive_search
#print axioms eight_root_list
#print axioms all_branch_rows
#print axioms eight_of_branch_exclusions
end ShortTwists.Minimum
