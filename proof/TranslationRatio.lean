import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The asymptotic characterization from the two finite geometric inequalities.
`u n` is the logarithm of the least intersection at distance n. An orbit
gives the first bound, while the two-twist product based on an extremal
pair gives the second. The proof does not assume the growth limit exists. -/
namespace TranslationRatio
open Filter
open scoped Topology

theorem growth_eq_infimum {P : Type*} [Nonempty P] (ratio : P → ℝ)
    (nonneg : ∀ f, 0 ≤ ratio f) (u : ℕ → ℝ) (C : ℝ)
    (orbit : ∀ f, ∃ B : ℝ, ∀ n : ℕ, 3 ≤ n → u n ≤ n*ratio f+B)
    (productBound : ∀ n : ℕ, 3 ≤ n → ∃ f, (n-2)*ratio f ≤ u n+C) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 (sInf (Set.range ratio))) := by
  let R := sInf (Set.range ratio)
  have bounded : BddBelow (Set.range ratio) := by
    refine ⟨0,?_⟩
    rintro x ⟨f,rfl⟩
    exact nonneg f
  have least (f : P) : R ≤ ratio f := csInf_le bounded ⟨f,rfl⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have approx : Tendsto (fun n : ℕ => R-(2*R+C)/n) atTop (𝓝 R) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2*R+C))
    filter_upwards [approx.eventually (lt_mem_nhds ha),eventually_ge_atTop 3] with n h hn
    obtain ⟨f,hf⟩ := productBound n hn
    have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0:ℝ) < n := by linarith
    have lb := (mul_le_mul_of_nonneg_left (least f) (show (0:ℝ) ≤ n-2 by linarith)).trans hf
    apply h.trans_le
    apply (le_div_iff hp).mpr
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  · intro b hb
    obtain ⟨_,⟨f,rfl⟩,hfb⟩ := exists_lt_of_csInf_lt (Set.range_nonempty ratio) hb
    obtain ⟨B, bound⟩ := orbit f
    have approx : Tendsto (fun n : ℕ => ratio f+B/n) atTop (𝓝 (ratio f)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat B)
    filter_upwards [approx.eventually (gt_mem_nhds hfb),eventually_ge_atTop 3] with n h hn
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    apply lt_of_le_of_lt _ h
    apply (div_le_iff hp).mpr
    rw [add_mul,div_mul_cancel₀ _ hp.ne',mul_comm (ratio f)]
    exact bound n hn

#print axioms growth_eq_infimum
end TranslationRatio
