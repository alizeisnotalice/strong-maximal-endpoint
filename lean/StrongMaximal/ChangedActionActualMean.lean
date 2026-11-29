import StrongMaximal.TiltedMomentIdentities
import StrongMaximal.TiltedMeanChange
import StrongMaximal.ActionTiltClosed

namespace StrongMaximalEndpoint
open MeasureTheory

/-- First moment for the genuine changed action, centered at the reference
action rather than at its own mean. -/
theorem changedAction_actual_first_center (a c θ : ℝ) (hθ : θ < 1) :
    (∫ z, (saddleMean a θ-z) ∂tiltedIncrement c θ) =
      scalarTiltedActionMoment (1-θ) a - scalarTiltedActionMoment (1-θ) c := by
  letI := tiltedIncrement_probability c θ hθ
  have h := actualTiltedCenteredMoment_one c θ hθ
  unfold actualTiltedCenteredMoment at h
  simp only [pow_one] at h
  have hi : Integrable (fun z => saddleMean c θ-z) (tiltedIncrement c θ) := by
    simpa only [pow_one] using tiltedIncrement_centered_pow_integrable c θ (saddleMean c θ) 1 hθ
  calc
    _ = ∫ z, (saddleMean a θ-saddleMean c θ)+(saddleMean c θ-z) ∂tiltedIncrement c θ := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
    _ = _ := by
      rw [integral_add (integrable_const _) hi, h]
      simp only [integral_const, probReal_univ, one_smul, add_zero]
      unfold saddleMean scalarTiltedActionMoment
      rw [tiltedActionP_closed, tiltedActionP_closed]
      simp only [div_eq_mul_inv, add_sub_add_left_eq_sub]

theorem changedAction_actual_first_center_le (a c θ : ℝ) (hθ : θ < 1)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (μ D : ℝ) (hμ : 0 ≤ μ)
    (hroot : μ = 1 + Real.exp (-μ))
    (hA : |(1-θ)*a-μ| ≤ D) (hC : |(1-θ)*c-μ| ≤ D) :
    |∫ z, (saddleMean a θ-z) ∂tiltedIncrement c θ| ≤ 2*D*|c-a| := by
  rw [changedAction_actual_first_center a c θ hθ, abs_sub_comm]
  exact scalarTiltedActionMoment_change_le (1-θ) a c μ D (by linarith) ha hc hμ hroot hA hC

theorem changedAction_actual_first_center_near (a c θ μ K₀ K : ℝ)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ha3 : a ≤ 3) (hc3 : c ≤ 3) (hμ : 0 ≤ μ)
    (hroot : μ = 1 + Real.exp (-μ)) (hK : 0 ≤ K)
    (hA : |a-μ| ≤ K₀*θ) (hC : |c-a| ≤ K*θ) :
    |∫ z, (saddleMean a θ-z) ∂tiltedIncrement c θ| ≤ 2*(K₀+K+3)*K*θ^2 := by
  have near (x : ℝ) (hx : 0 ≤ x) (hx3 : x ≤ 3) :
      |(1-θ)*x-μ| ≤ |x-μ|+3*θ := by
    rw [show (1-θ)*x-μ=(x-μ)-θ*x by ring]
    calc
      _ ≤ |x-μ|+|θ*x| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (mul_nonneg hθ0 hx)]
        nlinarith [mul_le_mul_of_nonneg_left hx3 hθ0]
  have hnon : 0 ≤ (K₀+K+3)*θ := by
    have h0 := (abs_nonneg (a-μ)).trans hA
    nlinarith [mul_nonneg hK hθ0]
  have hDa : |(1-θ)*a-μ| ≤ (K₀+K+3)*θ :=
    (near a ha ha3).trans (by nlinarith [mul_nonneg hK hθ0])
  have hDc : |(1-θ)*c-μ| ≤ (K₀+K+3)*θ := by
    have h0 : |c-μ| ≤ |c-a|+|a-μ| := by
      rw [show c-μ=(c-a)+(a-μ) by ring]
      exact abs_add_le _ _
    exact (near c hc hc3).trans (by linarith [h0.trans (add_le_add hC hA)])
  refine (changedAction_actual_first_center_le a c θ hθ ha hc μ _ hμ hroot hDa hDc).trans ?_
  calc
    _ ≤ 2*((K₀+K+3)*θ)*(K*θ) := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by ring

#print axioms changedAction_actual_first_center_near
#print axioms changedAction_actual_first_center_le
end StrongMaximalEndpoint
