import StrongMaximal.TiltedPayoffCancellation

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

theorem tiltedIncrement_mgf_total (a θ ell : ℝ) :
    (∫⁻ z, weightExp (ell*z) ∂tiltedIncrement a θ) =
      (actionMGF a θ)⁻¹ * actionMGF a (θ+ell) := by
  rw [tiltedIncrement_lintegral (by fun_prop)]
  unfold actionMGF
  simp_rw [weightExp_mul, add_mul]

theorem tiltedIncrement_exp_integrable (a θ ell : ℝ) (hθ : θ < 1) (hell : θ+ell < 1) :
    Integrable (fun z : ℝ => Real.exp (ell*z)) (tiltedIncrement a θ) := by
  have hmeas : Measurable (fun z : ℝ => Real.exp (ell*z)) := by fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  change (∫⁻ z, weightExp (ell*z) ∂tiltedIncrement a θ) < ⊤
  rw [tiltedIncrement_mgf_total]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (actionMGF_pos a θ hθ))
    (lt_top_iff_ne_top.2 (actionMGF_ne_top _ _ hell))

theorem tiltedIncrement_centered_pow_integrable (a θ y : ℝ) (k : ℕ) (hθ : θ < 1) :
    Integrable (fun z : ℝ => (y-z)^k) (tiltedIncrement a θ) := by
  let δ := (1-θ)/2
  let G := fun z : ℝ =>
    ((k.factorial:ℝ)/(δ^k)*Real.exp (δ*|y|))*(Real.exp (δ*z)+Real.exp (-δ*z))
  have hd : 0 < δ := by unfold δ; linarith
  have hd1 : θ+δ < 1 := by unfold δ; linarith
  have hd2 : θ+(-δ) < 1 := by unfold δ; linarith
  have hG : Integrable G (tiltedIncrement a θ) :=
    ((tiltedIncrement_exp_integrable a θ δ hθ hd1).add
      (tiltedIncrement_exp_integrable a θ (-δ) hθ hd2)).const_mul _
  refine hG.mono' (by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_pow]
  have hpow : |y-z|^k ≤ ((k.factorial:ℝ)/(δ^k))*Real.exp (δ*|y-z|) := by
    have h := Real.pow_div_factorial_le_exp (δ*|y-z|) (by positivity) k
    have hk : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hh := (div_le_iff₀ hk).1 h
    rw [mul_pow] at hh
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hd _)).2
    simpa only [mul_comm] using hh
  have hexp : Real.exp (δ*|y-z|) ≤ Real.exp (δ*|y|)*(Real.exp (δ*z)+Real.exp (-δ*z)) := by
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_sub y z) hd.le)
    rw [mul_add, Real.exp_add] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    rcases le_or_gt 0 z with hz|hz
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg hz, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  exact hpow.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by unfold G; ring))

theorem normalizedTiltedPayoff_cancellation_unconditional_moments
    (a θ : ℝ) {N : ℕ} (hN : 0 < N) (t : ℕ) (hθ0 : 0 < θ) (hθ : θ < 1)
    (A₁ A₂ A₃ x : ℝ) :
    normalizedTiltedPayoff a θ N t x =
      1+A₁*(x-actualTiltedCenteredMoment a θ 1)+
        A₂/2*(x^2-actualTiltedCenteredMoment a θ 2)+
        A₃/6*(x^3-actualTiltedCenteredMoment a θ 3)+
        (tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ x-
          ∫ z, tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ (saddleMean a θ-z)
            ∂tiltedIncrement a θ) := by
  have h1 := tiltedIncrement_centered_pow_integrable a θ (saddleMean a θ) 1 hθ
  exact normalizedTiltedPayoff_exact_cancellation a θ hN t hθ0 hθ A₁ A₂ A₃ x
    (by simpa using h1) (tiltedIncrement_centered_pow_integrable _ _ _ 2 hθ)
    (tiltedIncrement_centered_pow_integrable _ _ _ 3 hθ)

#print axioms tiltedIncrement_centered_pow_integrable
#print axioms normalizedTiltedPayoff_cancellation_unconditional_moments
end StrongMaximalEndpoint
