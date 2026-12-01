import GenusThree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Successive minima, with the two geometric inequalities exposed as
    hypotheses. The explicit four-handle word and its positive path are
    read and reconstructed inside Lean. -/
namespace SquareBound
open FiniteDiagrams

def wordText : String := include_str "../computations/minimum/genus-four-five.word"
def genusFour : Code := (((wordText.trim.splitOn " ").mapM String.toInt?).getD []).toArray

def fivePath : Bool := Id.run do
  let mut w := genusFour
  for (weights,n) in [(#[1,1,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0],77),
      (#[0,1,1,0,0,0,0,0,0,0,0,0,1,1,1,0,1,0],11),
      (#[0,0,0,0,1,1,1,0,1,0,0,0,0,0,0,0,0,0],1)] do
    let tr := triangulate (cutFaces w) w.size
    let some route := normalRoute tr.opp (sideEdges tr.opp) weights | return false
    w := neighbor tr route
    if w.size != n then return false
  return w.size == 1

theorem four_handle_witness :
    genusFour.size = 560 ∧ faceProfile genusFour = (554,542,12) ∧ fivePath = true := by
  native_decide

theorem iter_double (m : Nat → Nat) (step : ∀ j, 3 ≤ j → 2*m j ≤ m (j+1))
    (t : Nat) (ht : 3 ≤ t) (k : Nat) : 2^k*m t ≤ m (t+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      2^(k+1)*m t = 2*(2^k*m t) := by rw [pow_succ]; ring
      _ ≤ 2*m (t+k) := Nat.mul_le_mul_left 2 ih
      _ ≤ m (t+(k+1)) := step (t+k) (by omega)

theorem coefficient (k : Nat) : 2*k+8 ≤ 2^(k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k.succ+3=(k+3)+1 by omega, pow_succ]
    omega

theorem from_five (m : Nat → Nat) (step : ∀ j, 3 ≤ j → 2*m j ≤ m (j+1))
    (fold : ∀ r, 4 ≤ r → m (2*r-2) ≤ (2*r-4)*m r^2) (n : Nat) (hn : 5 ≤ n) :
    m (n+1) ≤ m n^2 := by
  by_cases h : n = 5
  · subst n
    have two := step 4 (by decide)
    have four := fold 4 (by decide)
    calc
      m 6 ≤ 4*m 4^2 := four
      _ = (2*m 4)*(2*m 4) := by ring
      _ ≤ m 5^2 := by simpa [pow_two] using Nat.mul_le_mul two two
  · obtain ⟨k, rfl⟩ : ∃ k, n = k+6 := ⟨n-6, by omega⟩
    have desc := iter_double m step (k+7) (by omega) (k+3)
    have up := fold (k+6) (by omega)
    rw [show 2*(k+6)-2=(k+7)+(k+3) by omega,
        show 2*(k+6)-4=2*k+8 by omega] at up
    have bound := Nat.le_trans (Nat.le_trans desc up)
      (Nat.mul_le_mul_right (m (k+6)^2) (coefficient k))
    change m (k+7) ≤ m (k+6)^2
    by_contra bad
    have gt : m (k+6)^2 < m (k+7) := by omega
    have strict := Nat.mul_lt_mul_of_pos_left gt (show 0 < 2^(k+3) by positivity)
    exact (not_lt_of_ge bound) strict

theorem all_genera (m : Nat → Nat → Nat)
    (three : ∀ g, 2 ≤ g → m g 4 ≤ m g 3^2)
    (step : ∀ g, 2 ≤ g → ∀ j, 3 ≤ j → 2*m g j ≤ m g (j+1))
    (fold : ∀ g, 2 ≤ g → ∀ r, 4 ≤ r → m g (2*r-2) ≤ (2*r-4)*m g r^2)
    (two : 12 ≤ m 2 4 ∧ m 2 5 ≤ 144)
    (threeSurface : 14 ≤ m 3 4 ∧ m 3 5 ≤ 89)
    (four : 24 ≤ m 4 4 ∧ m 4 5 ≤ 560)
    (quarter : ∀ g, 5 ≤ g → 4*m g 5 ≤ m g 6) :
    ∀ g, 2 ≤ g → ∀ n, 3 ≤ n → m g (n+1) ≤ m g n^2 := by
  intro g hg n hn
  by_cases big : 5 ≤ n
  · exact from_five (m g) (step g hg) (fold g hg) n big
  · rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
    · exact three g hg
    · by_cases large : 5 ≤ g
      · have a := quarter g large
        have b : m g 6 ≤ 4*m g 4^2 := fold g hg 4 (by decide)
        change m g 5 ≤ m g 4^2
        omega
      · rcases (show g = 2 ∨ g = 3 ∨ g = 4 by omega) with rfl | rfl | rfl
        · exact Nat.le_trans two.2 (by simpa [pow_two] using Nat.mul_le_mul two.1 two.1)
        · exact Nat.le_trans threeSurface.2 (Nat.le_trans (by decide : 89 ≤ 14*14)
            (by simpa [pow_two] using Nat.mul_le_mul threeSurface.1 threeSurface.1))
        · exact Nat.le_trans four.2 (Nat.le_trans (by decide : 560 ≤ 24*24)
            (by simpa [pow_two] using Nat.mul_le_mul four.1 four.1))

#print axioms four_handle_witness
#print axioms from_five
#print axioms all_genera
end SquareBound
