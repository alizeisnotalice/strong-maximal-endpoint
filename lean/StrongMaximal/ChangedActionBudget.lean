import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory
namespace StrongMaximalEndpoint

private theorem centered_integral (a c : Measure ℝ) [IsProbabilityMeasure c]
    {F : ℝ → ℝ} (hF : Integrable F c) :
    (∫ z, F z - (∫ w, F w ∂a) ∂c) = (∫ z, F z ∂c) - ∫ w, F w ∂a := by
  rw [integral_sub hF (integrable_const _)]
  simp

/-- Difference of expectations for the R41 cubic payoff expansion. Besides
the three moment differences, only the difference of remainder expectations
is charged, not their separate magnitudes. -/
theorem changedAction_cubic_budget
    (a c : Measure ℝ) [IsProbabilityMeasure c] (X R H : ℝ → ℝ)
    (A₁ A₂ A₃ B₁ B₂ B₃ BR : ℝ)
    (hc₁ : Integrable X c) (hc₂ : Integrable (fun z => (X z)^2) c)
    (hc₃ : Integrable (fun z => (X z)^3) c) (hcR : Integrable R c)
    (hH : ∀ z, H z = 1 + A₁*(X z - ∫ w, X w ∂a)
      + (A₂/2)*((X z)^2 - ∫ w, (X w)^2 ∂a)
      + (A₃/6)*((X z)^3 - ∫ w, (X w)^3 ∂a)
      + (R z - ∫ w, R w ∂a))
    (h₁ : |(∫ z, X z ∂c) - ∫ z, X z ∂a| ≤ B₁)
    (h₂ : |(∫ z, (X z)^2 ∂c) - ∫ z, (X z)^2 ∂a| ≤ B₂)
    (h₃ : |(∫ z, (X z)^3 ∂c) - ∫ z, (X z)^3 ∂a| ≤ B₃)
    (hR : |(∫ z, R z ∂c) - ∫ z, R z ∂a| ≤ BR) :
    |(∫ z, H z ∂c) - 1| ≤ |A₁| *B₁ + (|A₂|/2)*B₂ + (|A₃|/6)*B₃ + BR := by
  let D₁ := (∫ z, X z ∂c) - ∫ z, X z ∂a
  let D₂ := (∫ z, (X z)^2 ∂c) - ∫ z, (X z)^2 ∂a
  let D₃ := (∫ z, (X z)^3 ∂c) - ∫ z, (X z)^3 ∂a
  let DR := (∫ z, R z ∂c) - ∫ z, R z ∂a
  have g₁ := (hc₁.sub (integrable_const (∫ w, X w ∂a))).const_mul A₁
  have g₂ := (hc₂.sub (integrable_const (∫ w, (X w)^2 ∂a))).const_mul (A₂/2)
  have g₃ := (hc₃.sub (integrable_const (∫ w, (X w)^3 ∂a))).const_mul (A₃/6)
  have gR := hcR.sub (integrable_const (∫ w, R w ∂a))
  have g := (((integrable_const (μ := c) (1 : ℝ)).add g₁).add g₂).add g₃
  have hexact : (∫ z, H z ∂c) = 1 + A₁*D₁ + (A₂/2)*D₂ + (A₃/6)*D₃ + DR := by
    simp_rw [hH]
    rw [integral_add
      (f := fun z => 1 + A₁*(X z - ∫ w, X w ∂a)
        + (A₂/2)*((X z)^2 - ∫ w, (X w)^2 ∂a)
        + (A₃/6)*((X z)^3 - ∫ w, (X w)^3 ∂a))
      (g := fun z => R z - ∫ w, R w ∂a) g gR,
      integral_add
        (f := fun z => 1 + A₁*(X z - ∫ w, X w ∂a)
          + (A₂/2)*((X z)^2 - ∫ w, (X w)^2 ∂a))
        (g := fun z => (A₃/6)*((X z)^3 - ∫ w, (X w)^3 ∂a))
        (((integrable_const (μ := c) (1 : ℝ)).add g₁).add g₂) g₃,
      integral_add
        (f := fun z => 1 + A₁*(X z - ∫ w, X w ∂a))
        (g := fun z => (A₂/2)*((X z)^2 - ∫ w, (X w)^2 ∂a))
        ((integrable_const (μ := c) (1 : ℝ)).add g₁) g₂,
      integral_add (g := fun z => A₁*(X z - ∫ w, X w ∂a))
        (integrable_const (μ := c) (1 : ℝ)) g₁]
    simp only [integral_const_mul, centered_integral a c hc₁, centered_integral a c hc₂,
      centered_integral a c hc₃, centered_integral a c hcR,
      integral_const, probReal_univ, smul_eq_mul, one_mul, D₁, D₂, D₃, DR]
  rw [hexact, show 1 + A₁*D₁ + (A₂/2)*D₂ + (A₃/6)*D₃ + DR - 1 =
    A₁*D₁ + (A₂/2)*D₂ + (A₃/6)*D₃ + DR by ring]
  calc
    _ ≤ |A₁*D₁| + |(A₂/2)*D₂| + |(A₃/6)*D₃| + |DR| := by
      have h12 := abs_add_le (A₁*D₁) ((A₂/2)*D₂)
      have h123 := abs_add_le (A₁*D₁ + (A₂/2)*D₂) ((A₃/6)*D₃)
      have h123R := abs_add_le (A₁*D₁ + (A₂/2)*D₂ + (A₃/6)*D₃) DR
      linarith
    _ ≤ _ := by
      simp only [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (by positivity)))
        (mul_le_mul_of_nonneg_left h₃ (by positivity))) hR

#print axioms changedAction_cubic_budget
end StrongMaximalEndpoint
