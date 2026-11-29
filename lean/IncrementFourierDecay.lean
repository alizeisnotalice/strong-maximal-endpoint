import IncrementCharacteristic
import StrongMaximal.LowerBridge

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem fourier_integrable (t : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) ν := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  exact Filter.Eventually.of_forall (fun x => by simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im])

theorem incrementLaw_charFun (a t : ℝ) :
    let p : ℝ := (1 + Real.exp a)⁻¹
    charFun (incrementLaw a) t =
      (((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I)) /
        (1 - (t : ℂ) * Complex.I) := by
  let p : ℝ := (1 + Real.exp a)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ 1-p := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a]))
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure ((expMeasure 1).map (fun x : ℝ => x+a)) :=
    (Measure.isProbabilityMeasure_map_iff (show Measurable (fun x : ℝ => x+a) by fun_prop).aemeasurable).2 inferInstance
  rw [charFun_apply_real]
  change (∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
    ∂(ENNReal.ofReal (1-p) • expMeasure 1 +
      ENNReal.ofReal p • (expMeasure 1).map (fun x : ℝ => x+a))) = _
  rw [integral_add_measure
    ((fourier_integrable t (expMeasure 1)).smul_measure (by simp))
    ((fourier_integrable t ((expMeasure 1).map (fun x : ℝ => x+a))).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal hp,
    ← charFun_apply_real, ← charFun_apply_real, charFun_map_add_const, exp_one_charFun]
  simp only [Complex.real_smul, RCLike.inner_apply, Complex.ofReal_mul]
  simp only [starRingEnd_apply, star_trivial]; unfold p
  ring

theorem incrementLaw_charFun_norm_le (a t : ℝ) :
    ‖charFun (incrementLaw a) t‖ ≤ 1 / Real.sqrt (1+t^2) := by
  rw [incrementLaw_charFun]
  let p : ℝ := (1 + Real.exp a)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ 1-p := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a]))
  have hn : ‖1 - (t : ℂ) * Complex.I‖ = Real.sqrt (1+t^2) := by
    rw [Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  rw [norm_div, hn]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ‖((1 - p : ℝ) : ℂ)‖ + ‖(p : ℂ) * Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ = 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp,
        Real.norm_of_nonneg hq]
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

#print axioms incrementLaw_charFun
#print axioms incrementLaw_charFun_norm_le
end StrongMaximalEndpoint
