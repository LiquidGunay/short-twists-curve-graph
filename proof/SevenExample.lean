import MinimumExamples

/-! A positive seven-edge certificate. The boolean verifier checks membership
in the actual finite candidate list at every step and the terminal ribbon test.
The exclusion of six edges for this word is in the separate C++ audit. -/
namespace ShortTwists.Minimum
open FiniteDiagrams

def exampleSeven := exampleWord 454 [100,102,25,25,100,102] 205

def markedSteps : List (Array Nat) :=
  [#[0,0,0,1,1,0], #[1,0,1,1,0,1], #[1,1,0,0,0,0],
   #[0,0,0,1,1,0], #[1,0,1,0,0,0]]

def routeIsCandidate (s : Code) (n : Nat) (r : Route) : Bool :=
  (FiniteDiagrams.candidates s n).any (fun v => decide (v.data = r.data))

theorem routeIsCandidate_sound {s : Code} {n : Nat} {r : Route}
    (h : routeIsCandidate s n r = true) : r ∈ candidates s n := by
  obtain ⟨v, mem, he⟩ := List.any_eq_true.mp h
  have same : v = r := Array.ext' (of_decide_eq_true he)
  exact same ▸ mem

def checkPath (s : Code) : List (Array Nat) → Bool
  | [] => terminal s
  | w :: ws =>
    let tr := cut s
    match normalRoute tr.opp (sideEdges tr.opp) w with
    | none => false
    | some r => routeIsCandidate s ws.length r && checkPath (neighbor tr r) ws

theorem checkPath_sound (ws : List (Array Nat)) :
    ∀ s, checkPath s ws = true → Search ws.length s := by
  induction ws with
  | nil => intro s h; exact h
  | cons w ws ih =>
    intro s h
    cases hr : normalRoute (cut s).opp (sideEdges (cut s).opp) w with
    | none => simp [checkPath,hr] at h
    | some r =>
      have ok : routeIsCandidate s ws.length r = true ∧ checkPath (neighbor (cut s) r) ws = true := by
        simpa [checkPath,hr] using h
      exact Or.inr ⟨r,routeIsCandidate_sound ok.1,ih _ ok.2⟩

theorem seven_ribbon : exampleSeven.size = 454 ∧
    faceProfile exampleSeven = (452,448,4) := by native_decide

theorem seven_positive_search : Search 5 exampleSeven :=
  checkPath_sound markedSteps exampleSeven (by native_decide)

theorem seven_upper_of_geometry {X : Type*} [TopologicalSpace X]
    (G : GeometricSearch X) {a b : Vertex X} (h : G.represents exampleSeven a b) :
    Within a b 7 := (search_iff_walk G 5 h).mp seven_positive_search

def otherSeven := exampleWord 454 [100,103,24,24,101,102] 204

def otherSteps : List (Array Nat) :=
  [#[0,0,0,1,1,0], #[1,0,1,1,0,1], #[1,1,0,0,0,0],
   #[1,0,1,1,0,1], #[0,0,0,0,1,1]]

theorem seven_algebraic_counts :
    (signedTotal exampleSeven).natAbs = 0 ∧
    (signedTotal otherSeven).natAbs = 226 ∧ otherSeven.size = 454 := by native_decide

theorem other_seven_positive : Search 5 otherSeven :=
  checkPath_sound otherSteps otherSeven (by native_decide)

def exchangeCurves (w : Code) : Code := Id.run do
  let mut result := Array.mkArray w.size (0 : Int)
  for j in [:w.size] do
    let v := w[j]!
    let i : Int := Int.ofNat (j+1)
    result := result.set! (v.natAbs-1) (if v > 0 then i else -i)
  return result

def firstFoldSteps : List (Array Nat) :=
  [#[0,0,0,1,1,0], #[0,1,1,0,0,0], #[0,0,0,1,1,0],
   #[0,0,0,1,0,1], #[0,0,0,1,1,0]]

def otherFoldSteps : List (Array Nat) :=
  [#[0,0,0,0,1,1], #[0,0,0,1,1,0], #[1,0,1,0,0,0],
   #[0,0,0,1,1,0], #[0,0,0,0,1,1]]

theorem minimal_five_twist_sizes :
    (twist exampleFive 1).size = 1600 ∧
    (twist (exchangeCurves exampleFive) 1).size = 1600 := by native_decide

theorem first_five_twist_path : Search 5 (twist exampleFive 1) :=
  checkPath_sound firstFoldSteps _ (by native_decide)

theorem exchanged_five_twist_path : Search 5 (twist (exchangeCurves exampleFive) 1) :=
  checkPath_sound otherFoldSteps _ (by native_decide)

#print axioms checkPath_sound
#print axioms seven_ribbon
#print axioms seven_upper_of_geometry
#print axioms seven_algebraic_counts
#print axioms other_seven_positive
#print axioms minimal_five_twist_sizes
#print axioms first_five_twist_path
#print axioms exchanged_five_twist_path
end ShortTwists.Minimum
