import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import FixedTwist

/-! Quantitative part of the fixed-twist argument. The geometric inputs are
the bounded-cost neighbor in a marked cut surface, its one-sided extension,
and the crossing estimate after normalization at the fixed seed. -/
namespace FixedTwist
open Filter
open scoped Topology

/-- If each endpoint can be replaced at bounded cost, change both, then add
at most four edges to recover the requested exact distance. -/
theorem controlled_pair {V : Type*} (good : V → Prop) (d I : V → V → ℕ)
    (C : ℕ) (hC : 1 ≤ C) (ds : ∀ a b, d a b = d b a) (isym : ∀ a b, I a b = I b a)
    (replace : ∀ a b, 3 ≤ d a b → ∃ z, good z ∧ d a b ≤ d z b + 1 ∧
      d z b ≤ d a b + 1 ∧ I z b ≤ C * I a b)
    (extend : ∀ a b, good a → good b → 3 ≤ d a b →
      ∃ z, good z ∧ d z b = d a b + 1 ∧ I z b ≤ C * I a b)
    {k : ℕ} (hk : 7 ≤ k) {a b : V} (start : d a b = k-2) :
    ∃ v w, good v ∧ good w ∧ d v w = k ∧ I v w ≤ C^6 * I a b := by
  obtain ⟨x, hx, lo, hi, ix⟩ := replace a b (by omega)
  obtain ⟨y, hy, low, high, iy⟩ := replace b x (by rw [ds b x]; omega)
  rw [ds y x, ds b x] at low high
  rw [isym y x, isym b x] at iy
  have hxy : 3 ≤ d x y := by omega
  have steps (t : ℕ) : ∃ z, good z ∧ d z y = d x y + t ∧ I z y ≤ C^t * I x y := by
    induction t with
    | zero => exact ⟨x,hx,by simp,by simp⟩
    | succ t ih =>
      obtain ⟨z,hz,dz,iz⟩ := ih
      obtain ⟨w,hw,dw,iw⟩ := extend z y hz hy (by omega)
      refine ⟨w,hw,by omega,?_⟩
      calc I w y ≤ C*(C^t * I x y) := iw.trans (Nat.mul_le_mul_left C iz)
           _ = C^(t+1) * I x y := by rw [pow_succ]; ac_rfl
  obtain ⟨z,hz,dz,iz⟩ := steps (k-d x y)
  refine ⟨z,y,hz,hy,by omega,?_⟩
  have hPow : C^(k-d x y) ≤ C^4 := Nat.pow_le_pow_right hC (by omega)
  calc I z y ≤ C^4 * I x y := iz.trans (Nat.mul_le_mul_right _ hPow)
       _ ≤ C^4 * (C*(C*I a b)) :=
         Nat.mul_le_mul_left _ (iy.trans (Nat.mul_le_mul_left _ ix))
       _ = C^6 * I a b := by ring

/-- The two projection gaps force the marked displacement. The collar
normalization supplies only a linear cost against the axis, which becomes
a quadratic endpoint cost under the twist intersection formula. -/
theorem quadratic_cost {V : Type*} (d I p q : V → V → ℕ) (F : V → V)
    {a c u : V} {k D M B C m : ℕ} (positive : 0 < D)
    (seed : d a (F a) = D) (reverseSeed : d (F a) a = D)
    (marked : d u a = k) (image : d (F a) (F u) = k)
    (gateA : ∀ v w, M < p v w → d v w = d v a + d a w)
    (gateB : ∀ v w, M < q v w → d v w = d v (F a) + d (F a) w)
    (triangle : p u (F a) ≤ p u (F u) + p (F a) (F u))
    (left : 2*M < p u (F a)) (right : 2*M < q a (F u))
    (axisCost : I u c ≤ B*(C*m)) (twist : I u (F u) = I u c ^ 2) :
    d u (F u) = D+2*k ∧ I u (F u) ≤ (B*C)^2*m^2 := by
  have dist := symmetric_extension d p q positive seed reverseSeed marked image
    gateA gateB triangle left right
  refine ⟨by omega,?_⟩
  calc I u (F u) = I u c ^ 2 := twist
       _ ≤ (B*(C*m))^2 := by simpa [pow_two] using Nat.mul_le_mul axisCost axisCost
       _ = (B*C)^2*m^2 := by ring

private theorem affine_atTop (e : ℕ) : Tendsto (fun j : ℕ => 2*j+e) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop b).mono (by intro j hj; omega)

/-- On a fixed parity, taking logarithms turns the quadratic cost bound
into an affine upper bound for the logarithm of the restricted minimum. -/
theorem log_rate_on_parity (u v : ℕ → ℝ) (e : ℕ) (C L : ℝ)
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 L))
    (lower : ∀ᶠ n in atTop, u n ≤ v n)
    (upper : ∀ᶠ j in atTop, v (2*j+e) ≤ C + 2*u j) :
    Tendsto (fun j : ℕ => v (2*j+e) / ((2*j+e : ℕ) : ℝ)) atTop (𝓝 L) := by
  have idx := affine_atTop e
  have htop : Tendsto (fun j : ℕ => C / ((2*j+e : ℕ) : ℝ) +
      (u j / j) * ((j : ℝ) / (j + (e : ℝ)/2))) atTop (𝓝 L) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat C).comp idx).add
      (hu.mul (tendsto_natCast_div_add_atTop ((e : ℝ)/2)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hu.comp idx) htop
  · filter_upwards [idx.eventually lower] with j hj
    exact div_le_div_of_nonneg_right hj (by positivity)
  · filter_upwards [upper,eventually_ge_atTop 1] with j hj hj1
    have jp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have ep : (0:ℝ) < j + (e:ℝ)/2 := by positivity
    calc v (2*j+e) / ((2*j+e : ℕ):ℝ) ≤ (C+2*u j) / ((2*j+e : ℕ):ℝ) :=
           div_le_div_of_nonneg_right hj (by positivity)
         _ = _ := by push_cast; field_simp [ne_of_gt jp, ne_of_gt ep]; ring

private theorem both_parities (u : ℕ → ℝ) (L : ℝ)
    (even : Tendsto (fun j : ℕ => u (2*j+6)) atTop (𝓝 L))
    (odd : Tendsto (fun j : ℕ => u (2*j+9)) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨a,ha⟩ := eventually_atTop.1 (even.eventually hs)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (odd.eventually hs)
  apply eventually_atTop.2
  refine ⟨2*(a+b)+10,?_⟩
  intro n hn
  by_cases par : n%2 = 0
  · have eq : 2*((n-6)/2)+6=n := by omega
    simpa only [eq] using ha ((n-6)/2) (by omega)
  · have eq : 2*((n-9)/2)+9=n := by omega
    simpa only [eq] using hb ((n-9)/2) (by omega)

/-- The even and odd bounds in the paper transfer the full limiting
logarithmic growth rate. Values at the finitely many small indices are free. -/
theorem fixed_twist_growth (m p : ℕ → ℝ) (L : ℝ)
    (positive : ∀ᶠ n in atTop, 0 < m n)
    (lower : ∀ᶠ n in atTop, m n ≤ p n)
    (rate : Tendsto (fun n : ℕ => Real.log (m n) / n) atTop (𝓝 L))
    (cost : ∀ D ∈ [2,5], ∃ A : ℝ, 0 < A ∧
      ∀ k : ℕ, 7 ≤ k → p (D+2*k) ≤ A * m (k-2)^2) :
    Tendsto (fun n : ℕ => Real.log (p n) / n) atTop (𝓝 L) := by
  have phase (D : ℕ) (hD : D ∈ [2,5]) :
      Tendsto (fun j : ℕ => Real.log (p (2*j+(D+4))) / ((2*j+(D+4) : ℕ):ℝ))
        atTop (𝓝 L) := by
    obtain ⟨A,hA,bound⟩ := cost D hD
    apply log_rate_on_parity (fun n => Real.log (m n)) (fun n => Real.log (p n))
      (D+4) (Real.log A) L rate
    · filter_upwards [positive,lower] with n hm hl
      exact Real.log_le_log hm hl
    · have idx := affine_atTop (D+4)
      filter_upwards [positive,idx.eventually positive,idx.eventually lower,eventually_ge_atTop 5]
        with j hm hsource hl hj
      have hh := bound (j+2) (by omega)
      have harg : D + 2*(j+2) = 2*j+(D+4) := by omega
      rw [harg, Nat.add_sub_cancel] at hh
      have hle := Real.log_le_log (hsource.trans_le hl) hh
      simpa [Real.log_mul hA.ne' (pow_ne_zero 2 hm.ne'), Real.log_pow] using hle
  apply both_parities (fun n : ℕ => Real.log (p n) / n) L
  · exact phase 2 (by simp)
  · exact phase 5 (by simp)

#print axioms controlled_pair
#print axioms quadratic_cost
#print axioms log_rate_on_parity
#print axioms fixed_twist_growth
end FixedTwist
