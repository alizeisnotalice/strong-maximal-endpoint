import StrongMaximal.ChangedActionBudget
import StrongMaximal.ChangedActionActualMean

open MeasureTheory
namespace StrongMaximalEndpoint

/-- Instantiate the changed-action budget with the literal payoff and laws.
The quadratic first-moment improvement comes from stationarity, not from
a TV estimate. The two higher moment changes and the remainder term
are still explicit obligations. -/
theorem normalizedTiltedPayoff_R41_changedAction_budget
    (a c θ : ℝ) {N : ℕ} (hN : 0 < N) (t : ℕ)
    (hθ0 : 0 < θ) (hθ : θ < 1) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (μ D A₁ A₂ A₃ B₂ B₃ BR : ℝ) (hμ : 0 ≤ μ)
    (hroot : μ = 1 + Real.exp (-μ))
    (hA : |(1-θ)*a-μ| ≤ D) (hC : |(1-θ)*c-μ| ≤ D) :
    let X := fun z : ℝ => saddleMean a θ-z
    let R := fun z : ℝ => tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ (X z)
    let Q := tiltedIncrement a θ
    let Q' := tiltedIncrement c θ
    Integrable R Q' →
    |(∫ z, (X z)^2 ∂Q') - ∫ z, (X z)^2 ∂Q| ≤ B₂ →
    |(∫ z, (X z)^3 ∂Q') - ∫ z, (X z)^3 ∂Q| ≤ B₃ →
    |(∫ z, R z ∂Q') - ∫ z, R z ∂Q| ≤ BR →
    |(∫ z, normalizedTiltedPayoff a θ N t (X z) ∂Q') - 1| ≤
      |A₁| * (2*D*|c-a|) + (|A₂|/2)*B₂ + (|A₃|/6)*B₃ + BR := by
  dsimp only
  intro hR h₂ h₃ hRdiff
  letI := tiltedIncrement_probability c θ hθ
  have ha₁ := actualTiltedCenteredMoment_one a θ hθ
  unfold actualTiltedCenteredMoment at ha₁
  simp only [pow_one] at ha₁
  refine changedAction_cubic_budget (tiltedIncrement a θ) (tiltedIncrement c θ)
    (fun z => saddleMean a θ-z)
    (fun z => tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ (saddleMean a θ-z))
    (fun z => normalizedTiltedPayoff a θ N t (saddleMean a θ-z))
    A₁ A₂ A₃ (2*D*|c-a|) B₂ B₃ BR
    ?_ (tiltedIncrement_centered_pow_integrable _ _ _ 2 hθ)
    (tiltedIncrement_centered_pow_integrable _ _ _ 3 hθ) hR ?_ ?_ h₂ h₃ hRdiff
  · simpa only [pow_one] using tiltedIncrement_centered_pow_integrable c θ (saddleMean a θ) 1 hθ
  · intro z
    simpa only [actualTiltedCenteredMoment, pow_one] using
      normalizedTiltedPayoff_cancellation_unconditional_moments a θ hN t hθ0 hθ
        A₁ A₂ A₃ (saddleMean a θ-z)
  · rw [ha₁, sub_zero]
    exact changedAction_actual_first_center_le a c θ hθ ha hc μ D hμ hroot hA hC

#print axioms normalizedTiltedPayoff_R41_changedAction_budget
end StrongMaximalEndpoint
