import FiniteDiagrams

/-! The metric force-through argument for a symmetric extension. The paper
derives each gate hypothesis from bounded geodesic image for the complement
of a nonseparating curve. No numerical projection bound is needed. -/
namespace FixedTwist

theorem symmetric_extension {V : Type _} (dist p q : V → V → Nat)
    {a b x y : V} {k D M : Nat} (hD : 0 < D)
    (ab : dist a b = D) (ba : dist b a = D)
    (left : dist x a = k) (right : dist b y = k)
    (gateA : ∀ v w, M < p v w → dist v w = dist v a + dist a w)
    (gateB : ∀ v w, M < q v w → dist v w = dist v b + dist b w)
    (triangle : p x b ≤ p x y + p b y)
    (farLeft : 2*M < p x b) (farRight : 2*M < q a y) :
    dist x y = 2*k+D := by
  have throughB := gateB a y (by omega)
  have close : p b y ≤ M := by
    by_cases h : M < p b y
    · have throughA := gateA b y h
      omega
    · omega
  have throughA := gateA x y (by omega)
  omega

/-- The four and five parity branches, including the two impossible small values. -/
theorem displacement_spectrum (occurs : Nat → Prop)
    (zero : occurs 0) (two : occurs 2) (five : occurs 5)
    (one : ¬ occurs 1) (three : ¬ occurs 3)
    (step : ∀ d, 2 ≤ d → occurs d → occurs (d+2)) (n : Nat) :
    occurs n ↔ n = 0 ∨ n = 2 ∨ 4 ≤ n := by
  constructor
  · intro h
    by_cases h1 : n = 1
    · exact False.elim (one (h1 ▸ h))
    by_cases h3 : n = 3
    · exact False.elim (three (h3 ▸ h))
    omega
  · induction n using Nat.strongInductionOn with
    | ind n ih =>
      rintro (rfl | rfl | hn)
      · exact zero
      · exact two
      · by_cases hf : n = 5
        · exact hf ▸ five
        have previous : n-2 = 0 ∨ n-2 = 2 ∨ 4 ≤ n-2 := by omega
        have next := step (n-2) (by omega) (ih (n-2) (by omega) previous)
        simpa [Nat.sub_add_cancel (show 2 ≤ n by omega)] using next

/-- Assemble the two-sided projection step into the spectrum of one fixed
map. The geometric inputs are bounded image for the complements, equivariance,
and distant nonseparating neighbors in those complements. -/
theorem spectrum_of_projection {V : Type _}
    (dist : V → V → Nat) (proj : V → V → V → Nat) (F inv : V → V)
    (good : V → Prop) (M : Nat)
    (sym : ∀ x y, dist x y = dist y x)
    (iso : ∀ x y, dist (F x) (F y) = dist x y) (rightInv : ∀ x, F (inv x) = x)
    (projSym : ∀ w x y, proj w x y = proj w y x)
    (equiv : ∀ w x y, proj (F w) (F x) (F y) = proj w x y)
    (gate : ∀ w x y, good w → M < proj w x y →
      dist x y = dist x w + dist w y)
    (pres : ∀ a, good a → good (F a))
    (chooseNeighbor : ∀ a, good a → 2 ≤ dist a (F a) →
      ∃ x, good x ∧ dist x a = 1 ∧ 2*M < proj a x (F a) ∧
        2*M < proj a x (inv a) ∧ proj a x (F a) ≤ proj a x (F x) + proj a (F a) (F x))
    (seed0 : ∃ x, good x ∧ dist x (F x) = 0)
    (seed2 : ∃ x, good x ∧ dist x (F x) = 2)
    (seed5 : ∃ x, good x ∧ dist x (F x) = 5)
    (absent1 : ∀ x, good x → dist x (F x) ≠ 1)
    (absent3 : ∀ x, good x → dist x (F x) ≠ 3) (n : Nat) :
    (∃ x, good x ∧ dist x (F x) = n) ↔ n = 0 ∨ n = 2 ∨ 4 ≤ n := by
  let occ := fun j : Nat => ∃ x, good x ∧ dist x (F x) = j
  have addTwo : ∀ j, 2 ≤ j → occ j → occ (j+2) := by
    intro j hj h
    obtain ⟨a, ha, hD⟩ := h
    obtain ⟨x, hx, edge, leftGap, inverseGap, triangle⟩ :=
      chooseNeighbor a ha (by omega)
    have rightGap : 2*M < proj (F a) a (F x) := by
      have transform := equiv a (inv a) x
      rw [rightInv a] at transform
      rw [transform, projSym a (inv a) x]
      exact inverseGap
    have right : dist (F a) (F x) = 1 := by rw [iso, sym a x, edge]
    have result := symmetric_extension dist (proj a) (proj (F a)) (k:=1) (D:=j)
      (by omega) hD (by rw [sym, hD]) edge right
      (fun u v h => gate a u v ha h) (fun u v h => gate (F a) u v (pres a ha) h)
      triangle leftGap rightGap
    exact ⟨x,hx,by omega⟩
  apply displacement_spectrum occ seed0 seed2 seed5 _ _ addTwo
  · rintro ⟨x,hx,h⟩
    exact absent1 x hx h
  · rintro ⟨x,hx,h⟩
    exact absent3 x hx h

open FiniteDiagrams

def fourSeed : Code := #[1,2,4,3]

theorem base_four_crossing_word :
    exactTest fourSeed 3 = true ∧ (twist fourSeed 1).size = 16 ∧
    exactTest (twist fourSeed 1) 4 = true := by native_decide

#print axioms symmetric_extension
#print axioms displacement_spectrum
#print axioms spectrum_of_projection
#print axioms base_four_crossing_word
end FixedTwist
