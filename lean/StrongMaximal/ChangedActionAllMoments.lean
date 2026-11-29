import StrongMaximal.ChangedActionEquation10

open MeasureTheory Set Filter
open scoped ENNReal
namespace StrongMaximalEndpoint

/-- A uniform, all-action expectation bound for the actual tilted law. -/
theorem tiltedIncrement_expGrowth_integral_abs_le
    (c θ A : ℝ) (hc : 0 ≤ c) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) (hA : 0 ≤ A)
    (V : ℝ → ℝ) (hV : Measurable V)
    (hG : ∀ z ≥ 0, |V z| ≤ A*Real.exp ((1/4:ℝ)*z)) :
    |∫ z, V z ∂tiltedIncrement c θ| ≤ 8*A := by
  let f := tiltedActionDensityFormula (1-θ) c
  let W := (Ici (0:ℝ)).indicator (fun z => Real.exp (-(1/4:ℝ)*z))
  have hθ1 : θ < 1 := by linarith
  have hf0 (z : ℝ) : 0 ≤ f z :=
    tiltedActionDensityFormula_nonneg (1-θ) c z (by linarith)
  have hfm : Measurable f := tiltedActionDensityFormula_measurable (1-θ) c
  have hW : Integrable W :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
      (integrableOn_exp_mul_Ioi (a:= -(1/4:ℝ)) (by norm_num) 0)).integrable_indicator
        measurableSet_Ici
  have hWint : (∫ z, W z) = 4 := by
    unfold W
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (a:= -(1/4:ℝ)) (by norm_num)]
    norm_num
  have hpt (z : ℝ) : ‖f z*V z‖ ≤ (2*A)*W z := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf0 z)]
    by_cases hz : 0 ≤ z
    · have hf := tiltedActionDensityFormula_le_envelope θ c z hθ0 hθ
      rw [ite_eq_left hz] at hf
      change f z ≤ _ at hf
      unfold W
      rw [indicator_of_mem (show z ∈ Ici (0:ℝ) from hz)]
      refine (mul_le_mul hf (hG z hz) (abs_nonneg _) (by positivity)).trans ?_
      have h := Real.exp_le_exp.mpr
        (show -(11/12:ℝ)*z+(1/4)*z ≤ -(1/4)*z by linarith)
      rw [Real.exp_add] at h
      calc
        _ = (2*A)*(Real.exp (-(11/12:ℝ)*z)*Real.exp ((1/4:ℝ)*z)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    · simp [f,tiltedActionDensityFormula,W,hz]
  have hF : Integrable (fun z => f z*V z) :=
    (hW.const_mul (2*A)).mono' (hfm.mul hV).aestronglyMeasurable
      (Eventually.of_forall hpt)
  have hFm : Measurable (fun z => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hfm
  have heq : (∫ z, V z ∂tiltedIncrement c θ) = ∫ z, f z*V z := by
    rw [tiltedIncrement_with_actionDensity c θ hc hθ1,
      integral_withDensity_eq_integral_toReal_smul (μ:=volume)
        hFm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    change (ENNReal.ofReal (f z)).toReal * V z = f z * V z
    rw [ENNReal.toReal_ofReal (hf0 z)]
  rw [heq,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖f z*V z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (2*A)*W z := integral_mono hF.norm (hW.const_mul _) hpt
    _ = _ := by rw [integral_const_mul,hWint]; ring

#print axioms tiltedIncrement_expGrowth_integral_abs_le
end StrongMaximalEndpoint
