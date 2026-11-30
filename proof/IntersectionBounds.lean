import Lean

/-! The deductions from the geometric halving lemma. A point of P represents a
pair of curves. A replacement changes one endpoint by one disjointness move.
The weighted-spine proof supplying this hypothesis is in the research note. -/
namespace IntersectionBounds

structure Data (P : Type) where
  distance : P → Nat
  crossings : P → Nat
  minimum : Nat → Nat
  lower : ∀ {n p}, n ≤ distance p → minimum n ≤ crossings p
  attained : ∀ n, 3 ≤ n → ∃ p, n ≤ distance p ∧ crossings p = minimum n
  positive : ∀ p, 3 ≤ distance p → 0 < crossings p
  halve : ∀ p, 3 ≤ distance p →
    ∃ q, distance p ≤ distance q + 1 ∧ 2 * crossings q ≤ crossings p

variable {P : Type} (s : Data P)

theorem minimizing_pair_has_exact_distance {n : Nat} (hn : 3 ≤ n) {p : P}
    (hd : n ≤ s.distance p) (hi : s.crossings p = s.minimum n) :
    s.distance p = n := by
  apply Classical.byContradiction
  intro h
  obtain ⟨q, hq, hhalf⟩ := s.halve p (Nat.le_trans hn hd)
  have hfar : n ≤ s.distance q := by omega
  have hmin := s.lower hfar
  have hpos := s.positive p (Nat.le_trans hn hd)
  omega

theorem doubling {n : Nat} (hn : 3 ≤ n) :
    2 * s.minimum n ≤ s.minimum (n+1) := by
  obtain ⟨p, hd, hi⟩ := s.attained (n+1) (by omega)
  obtain ⟨q, hq, hhalf⟩ := s.halve p (by omega)
  have hfar : n ≤ s.distance q := by omega
  have hmin := s.lower hfar
  omega

theorem iterated {n : Nat} (hn : 3 ≤ n) (k : Nat) :
    2^k * s.minimum n ≤ s.minimum (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      2^(k+1) * s.minimum n = 2 * (2^k * s.minimum n) := by
        rw [Nat.pow_succ]
        ac_rfl
      _ ≤ 2 * s.minimum (n+k) := Nat.mul_le_mul_left 2 ih
      _ ≤ s.minimum (n+(k+1)) := doubling s (by omega : 3 ≤ n+k)

#print axioms minimizing_pair_has_exact_distance
#print axioms iterated
end IntersectionBounds
