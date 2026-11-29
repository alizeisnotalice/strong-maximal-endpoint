import StrongMaximal.ChangedActionActualDensity
import StrongMaximal.ChangedActionWeighted
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

theorem tiltedActionDensityFormula_nonneg (r c z : ℝ) (hr : 0 ≤ r) :
    0 ≤ tiltedActionDensityFormula r c z := by
  unfold tiltedActionDensityFormula
  split_ifs
  · exact mul_nonneg (mul_nonneg (actionDensityFactor_nonneg r c hr) (by positivity)) (Real.exp_nonneg _)
  · exact mul_nonneg (mul_nonneg (actionDensityFactor_nonneg r c hr) (by positivity)) (Real.exp_nonneg _)
  · exact le_rfl

/-- Signed expectation change under the actual tilted transition law, bounded
by the scalar weighted density estimate. This is a quantitative path toward
R41 (10); the numerator coefficient estimates remain separate. -/
theorem changedAction_actual_weighted_expectation_le
    (a c θ B : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hθ : θ < 1)
    (V : ℝ → ℝ) (hV : Measurable V)
    (hVa : Integrable V (tiltedIncrement a θ))
    (hVc : Integrable V (tiltedIncrement c θ))
    (hE : Integrable (fun z => if 0 ≤ z then |V z| *Real.exp (-(1-θ)*z) else 0))
    (hB : ∀ z ∈ Ico (min a c) (max a c), |V z| *Real.exp (-(1-θ)*z) ≤ B) :
    |(∫ z, V z ∂tiltedIncrement c θ) - ∫ z, V z ∂tiltedIncrement a θ| ≤
      (2*(1-θ)^2*(∫ z, if 0 ≤ z then |V z| *Real.exp (-(1-θ)*z) else 0)
        +(1-θ)*B)*|c-a| := by
  let r := 1-θ
  let f := tiltedActionDensityFormula r
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hF (k : ℝ) : Measurable (fun z => ENNReal.ofReal (f k z)) :=
    ENNReal.measurable_ofReal.comp (tiltedActionDensityFormula_measurable r k)
  have hint (k : ℝ) (hk : 0 ≤ k) (h : Integrable V (tiltedIncrement k θ)) :
      Integrable (fun z => f k z*V z) := by
    rw [tiltedIncrement_with_actionDensity k θ hk hθ] at h
    have ht := (integrable_withDensity_iff_integrable_smul' (μ:=volume) (hF k)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 h
    have he : (fun z => (ENNReal.ofReal (f k z)).toReal • V z) = fun z => f k z*V z := by
      funext z
      change (ENNReal.ofReal (f k z)).toReal * V z = _
      rw [ENNReal.toReal_ofReal (tiltedActionDensityFormula_nonneg r k z hr : 0 ≤ f k z)]
    rwa [he] at ht
  have heq (k : ℝ) (hk : 0 ≤ k) :
      (∫ z, V z ∂tiltedIncrement k θ) = ∫ z, f k z*V z := by
    rw [tiltedIncrement_with_actionDensity k θ hk hθ,
      integral_withDensity_eq_integral_toReal_smul (μ:=volume) (hF k)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change (ENNReal.ofReal (f k z)).toReal * V z = f k z * V z
      rw [ENNReal.toReal_ofReal (tiltedActionDensityFormula_nonneg r k z hr : 0 ≤ f k z)]
  rw [heq c hc,heq a ha,← integral_sub (hint c hc hVc) (hint a ha hVa),← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖f c z*V z - f a z*V z‖ := norm_integral_le_integral_norm _
    _ = ∫ z, |V z| * |f c z-f a z| := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change ‖f c z*V z-f a z*V z‖ = |V z| * |f c z-f a z|
        rw [Real.norm_eq_abs,← sub_mul,abs_mul,mul_comm]
    _ ≤ _ := changedAction_formula_weighted_tv r a c B (fun z => |V z|) hr
      (continuous_abs.measurable.comp hV) (fun _ => abs_nonneg _) hE hB

#print axioms changedAction_actual_weighted_expectation_le
end StrongMaximalEndpoint
