import FixedProductFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace StrongMaximalEndpoint
open MeasureTheory Set
instance fixedIncrementSumLaw_probability {n : ℕ} (a : Fin n → ℝ) :
    IsProbabilityMeasure (fixedIncrementSumLaw a) := by
  unfold fixedIncrementSumLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun z : Fin n → ℝ => ∑ i, z i) by fun_prop).aemeasurable).2 inferInstance

private theorem far_frequency_weight (n : ℕ) {t : ℝ} (ht : 1 < t) :
    (1 / Real.sqrt (1+t^2))^(n+1) / t ≤ (1 / Real.sqrt 2)^n * t ^ (-2 : ℝ) := by
  have hpos : 0 < t := zero_lt_one.trans ht
  have hta : t ≤ Real.sqrt (1+t^2) := by
    rw [Real.le_sqrt (le_of_lt hpos) (by positivity)]
    nlinarith
  have htb : Real.sqrt 2 ≤ Real.sqrt (1+t^2) := Real.sqrt_le_sqrt (by nlinarith)
  have ha := one_div_le_one_div_of_le hpos hta
  have hb := one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num)) htb
  rw [pow_succ]
  calc
    _ ≤ ((1 / Real.sqrt 2)^n * (1/t)) / t := by
      apply div_le_div_of_nonneg_right _ hpos.le
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hb n) ha (by positivity) (by positivity)
    _ = _ := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
      change (1 / Real.sqrt 2)^n * (1/t) / t = (1 / Real.sqrt 2)^n * (t^2)⁻¹
      field_simp [hpos.ne']

theorem fixedIncrementSum_far_frequency {n : ℕ} (a : Fin (n+1) → ℝ) :
    (∫ t : ℝ in Ioi 1, ‖charFun (fixedIncrementSumLaw a) t‖ / t) ≤
      (1 / Real.sqrt 2)^n := by
  let C : ℝ := (1 / Real.sqrt 2)^n
  have hb : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) zero_lt_one).const_mul C
  have hpoint :
      ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Ioi 1)),
        ‖charFun (fixedIncrementSumLaw a) t‖ / t ≤ C * t ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    exact (div_le_div_of_nonneg_right (fixedIncrementSum_charFun_norm_le a t)
      (zero_lt_one.trans ht').le).trans (far_frequency_weight n ht')
  have ha : IntegrableOn (fun t : ℝ => ‖charFun (fixedIncrementSumLaw a) t‖ / t) (Ioi 1) := by
    refine hb.mono' ?_ ?_
    · exact ((measurable_charFun.norm.div measurable_id).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hpoint] with t ht h
      have ht' : 1 < t := ht
      rwa [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (zero_lt_one.trans ht').le)]
  calc
    _ ≤ ∫ t : ℝ in Ioi 1, C * t ^ (-2 : ℝ) := integral_mono_ae ha hb hpoint
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
      norm_num [C]

#print axioms fixedIncrementSum_far_frequency
end StrongMaximalEndpoint
