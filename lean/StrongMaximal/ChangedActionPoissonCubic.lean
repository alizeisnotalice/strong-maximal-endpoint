import StrongMaximal.ChangedActionPoissonActual

open MeasureTheory
open scoped ENNReal
namespace StrongMaximalEndpoint

/-- b≥0 makes the exact source at least cubic in the positive tilt. -/
theorem R41_poisson_displacement_lower {a θ : ℝ} (ha : 0 ≤ a) (ha3 : a ≤ 3)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/166) (hb : 0 ≤ actionMean a-a) :
    θ/2 ≤ saddleMean a θ-(2*a-actionMean a) := by
  have hE := (abs_le.mp (saddleMean_quadratic ha ha3 hθ0 (by linarith))).1
  have hv : 1 ≤ actionVariance a := by
    unfold actionVariance
    have := mul_nonneg (mul_nonneg (sq_nonneg a) (actionP_pos a).le)
      (sub_nonneg.mpr (actionP_le_one a))
    linarith
  have hV := mul_le_mul_of_nonneg_right hv hθ0
  have hq : 83*θ^2 ≤ θ/2 := by
    nlinarith only [mul_nonneg hθ0 (sub_nonneg.mpr hθ)]
  nlinarith only [hE,hV,hq,hb]

theorem R41_true_poisson_cubic {a θ : ℝ} (ha : 0 ≤ a) (ha3 : a ≤ 3)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/166) (hb : 0 ≤ actionMean a-a) :
    (11/12*(1/(8*(1+Real.exp 3)))*(1/2)^2)*θ^3 ≤
      (actionP a/8)*θ*(1-θ)*(saddleMean a θ-(2*a-actionMean a))^2 := by
  have hd := R41_poisson_displacement_lower ha ha3 hθ0 hθ hb
  have hP : (1+Real.exp 3)⁻¹ ≤ actionP a := by
    unfold actionP
    exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr ha3])
  have hp' : 1/(8*(1+Real.exp 3)) ≤ actionP a/8 := by
    convert div_le_div_of_nonneg_right hP (by norm_num : (0:ℝ) ≤ 8) using 1
    field_simp
  exact R41_reference_scale_lower hθ0 (by linarith) (by positivity) hp'
    (by norm_num) (by linarith)

theorem R41_true_poisson_drift (a θ ℓ α : ℝ) (s : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    (t : ℕ) (r : ℝ) (hθ0 : 0 < θ) (hθ : θ < 1) :
    let w := fun n x => R41_poissonPotential a ℓ α s n x/(referencePayoff a N n x).toReal
    (∫ z, w t (r-z) ∂R41_payoffDoob a a N t r)-w (t+1) r =
      -R41_poissonSource a ℓ α s t r/(referencePayoff a N (t+1) r).toReal :=
  R41_reference_source_identity a θ hN t r hθ0 hθ
    (R41_poissonPotential a ℓ α s t) (R41_poissonPotential a ℓ α s (t+1) r)

#print axioms R41_true_poisson_cubic
#print axioms R41_true_poisson_drift
end StrongMaximalEndpoint
