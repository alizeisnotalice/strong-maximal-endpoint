import StrongMaximal.ChangedActionRate

open MeasureTheory
open scoped ENNReal
namespace StrongMaximalEndpoint

/-- Convert the physical standard-deviation estimates for the four Taylor
coefficients to the time-scale bounds required by the changed-action step. -/
theorem R41_coefficient_time_rates {S T θ L A₁ A₂ A₃ C : ℝ}
    (hS : 0 < S) (hT : 0 < T) (hθ : 0 < θ) (hL : 0 ≤ L)
    (hvariance : T ≤ S^2)
    (h₁ : |A₁| ≤ L/(S^2*θ)) (h₂ : |A₂| ≤ L/S^2)
    (h₃ : |A₃| ≤ L/(S^4*θ)) (h₄ : C ≤ L/S^4) :
    |A₁| ≤ L/(T*θ) ∧ |A₂| ≤ L/T ∧ |A₃| ≤ L/(T^2*θ) ∧ C ≤ L/T^2 := by
  have hvariance₂ : T^2 ≤ S^4 := by
    have h := pow_le_pow_left₀ hT.le hvariance 2
    calc
      T^2 ≤ (S^2)^2 := h
      _ = S^4 := by ring
  exact ⟨h₁.trans (div_le_div_of_nonneg_left hL (mul_pos hT hθ)
      (mul_le_mul_of_nonneg_right hvariance hθ.le)),
    h₂.trans (div_le_div_of_nonneg_left hL hT hvariance),
    h₃.trans (div_le_div_of_nonneg_left hL (mul_pos (pow_pos hT 2) hθ)
      (mul_le_mul_of_nonneg_right hvariance₂ hθ.le)),
    h₄.trans (div_le_div_of_nonneg_left hL (pow_pos hT 2) hvariance₂)⟩

#print axioms R41_coefficient_time_rates
end StrongMaximalEndpoint
