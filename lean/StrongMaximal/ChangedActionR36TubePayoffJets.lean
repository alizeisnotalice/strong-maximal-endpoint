import StrongMaximal.ChangedActionR36ActualTubeJets

namespace StrongMaximalEndpoint
open scoped ENNReal

set_option maxHeartbeats 2600000 in
/-- Both physical reference payoff jets share the same time scale, retaining
the exact finite-terminal survival term v/N in the first derivative. -/
theorem R36_actual_uniform_tube_payoff_jets (a μ θ : ℝ) {N : ℕ}
    (hN : 0<N) (ha : 0≤a) (ha3 : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (n : ℕ) (hθ : |θ|≤1/32) (hscaled : |(1-θ)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let r := (t:ℝ)*saddleMean a θ
    let τ := Real.sqrt (t:ℝ)
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    let v := fun x => (referencePayoff a N t x).toReal
    let B := 3*R41_densityConst 0/τ
    0≤B ∧ ∀ z≥0, |deriv v (r-z)|≤B*A*Real.exp (z/16)+v (r-z)/(N:ℝ) ∧
      |deriv (deriv v) (r-z)|≤B*A*Real.exp (z/16) := by
  intro t r τ A v B
  have ht : n+13+3=t := by unfold t; omega
  have hθ₁ := (le_abs_self θ).trans hθ
  have h₁ := R36_signed_reference_first_with_likelihood a μ θ hN (p:=n+13) (by omega)
    ha hμ hθ₁ hscaled
  have h₂ := R36_signed_reference_second_with_likelihood a μ θ hN (p:=n+13) (by omega)
    ha ha3 hμ hθ₁ hscaled (by simpa only [ht] using hCut) (by simpa only [ht] using hSkew)
    (by simpa only [ht] using hErr)
  simp only [ht] at h₁ h₂
  let S := tiltedStandardDeviation ((1-θ)*a) 0 t
  let C := R41_densityConst 0
  have hC : 0≤C := by unfold C R41_densityConst; positivity [Real.pi_pos]
  have hS : τ≤S := R36_tube_standardDeviation_zero_lower _ _
  have hτ : 0<τ := Real.sqrt_pos.mpr (by unfold t; positivity)
  have hB : 0≤B := by unfold B; exact div_nonneg (mul_nonneg (by norm_num) hC) hτ.le
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hI : C/S≤C/τ := div_le_div_of_nonneg_left hC hτ hS
  have hI₀ : 0≤C/S := div_nonneg hC (hτ.le.trans hS)
  have hB₁ : C/S≤B := by
    have H := div_le_div_of_nonneg_right (show C≤3*C by linarith only [hC]) hτ.le
    exact hI.trans H
  have hB₂ : (2-θ)*(C/S)≤B := by
    have hθ₀ := (abs_le.mp hθ).1
    have H := mul_le_mul (show 2-θ≤3 by linarith only [hθ₀]) hI hI₀ (by norm_num : (0:ℝ)≤3)
    exact H.trans_eq (by unfold B C; ring)
  refine ⟨hB,?_⟩
  intro z hz
  have H₁ := h₁.2 z hz
  have H₂ := h₂.2 z hz
  change |deriv v (r-z)|≤(C/S)*A*Real.exp (z/16)+v (r-z)/(N:ℝ) at H₁
  change |deriv (deriv v) (r-z)|≤((2-θ)*(C/S))*A*Real.exp (z/16) at H₂
  exact ⟨H₁.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB₁ hA) (Real.exp_nonneg _)) le_rfl),
    H₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₂ hA) (Real.exp_nonneg _))⟩

#print axioms R36_actual_uniform_tube_payoff_jets
end StrongMaximalEndpoint
