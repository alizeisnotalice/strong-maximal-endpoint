import StrongMaximal.ChangedActionDensity
import StrongMaximal.ActionTiltClosed

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace StrongMaximalEndpoint

theorem actualActionDensityFactor_left (c θ : ℝ) :
    (1-tiltedActionP c θ)*(1-θ) = actionDensityFactor (1-θ) c := by
  let r := 1-θ
  change (1-tiltedActionP c θ)*r = _
  rw [tiltedActionP_closed]
  change (1-(1+Real.exp (r*c))⁻¹)*r = r/(1+Real.exp (-r*c))
  rw [show -r*c=-(r*c) by ring, Real.exp_neg]
  have hE : 0 < Real.exp (r*c) := Real.exp_pos _
  have h₁ : (1+Real.exp (r*c)) ≠ 0 := by positivity
  have h₂ : (1+(Real.exp (r*c))⁻¹) ≠ 0 := by positivity
  field_simp [h₁,h₂,hE.ne']
  <;> ring

theorem actualActionDensityFactor_right (c θ : ℝ) :
    tiltedActionP c θ*(1-θ)*Real.exp ((1-θ)*c) = actionDensityFactor (1-θ) c := by
  rw [← actualActionDensityFactor_left c θ, tiltedActionP_closed]
  have hd : (1+Real.exp ((1-θ)*c)) ≠ 0 := by positivity
  field_simp [hd]
  <;> ring

/-- The R41 piecewise density is the literal exponential/Bernoulli tilted law. -/
theorem tiltedIncrement_with_actionDensity (c θ : ℝ) (hc : 0 ≤ c) (hθ : θ < 1) :
    tiltedIncrement c θ =
      volume.withDensity (fun z => ENNReal.ofReal (tiltedActionDensityFormula (1-θ) c z)) := by
  let r := 1-θ
  let p := tiltedActionP c θ
  let f := exponentialPDF r
  let g := fun z : ℝ => f (z-c)
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hp := tiltedActionP_nonneg c θ
  have hq := sub_nonneg.mpr (tiltedActionP_le_one c θ)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)
  have hg : Measurable g := hf.comp (measurable_id.sub_const _)
  rw [tiltedIncrement_mixture c θ hθ]
  change ENNReal.ofReal (1-p) • volume.withDensity f +
    ENNReal.ofReal p • (volume.withDensity f).map (fun z => z+c) = _
  have hsf : Measurable (ENNReal.ofReal (1-p) • f) := by
    change Measurable (fun z => ENNReal.ofReal (1-p)*f z)
    exact measurable_const.mul hf
  rw [map_add_withDensity f hf c, ← withDensity_smul _ hf, ← withDensity_smul _ hg,
    ← withDensity_add_left hsf _]
  congr 1
  funext z
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change ENNReal.ofReal (1-p) * exponentialPDF r z +
    ENNReal.ofReal p * exponentialPDF r (z-c) = _
  rw [exponentialPDF_eq,exponentialPDF_eq,← ENNReal.ofReal_mul hq,← ENNReal.ofReal_mul hp]
  have hzval (u : ℝ) : 0 ≤ if 0 ≤ u then r*Real.exp (-(r*u)) else 0 := by
    split_ifs <;> positivity
  rw [← ENNReal.ofReal_add (mul_nonneg hq (hzval _)) (mul_nonneg hp (hzval _))]
  congr 1
  by_cases hz : 0 ≤ z
  · simp only [tiltedActionDensityFormula,ite_eq_left hz]
    by_cases hcz : c ≤ z
    · simp only [ite_eq_left (sub_nonneg.mpr hcz),ite_eq_left hcz]
      rw [show -(r*(z-c)) = r*c + (-r*z) by ring,Real.exp_add,
        show -(r*z)= -r*z by ring]
      have hL : (1-p)*r = actionDensityFactor r c := actualActionDensityFactor_left c θ
      have hR : p*r*Real.exp (r*c) = actionDensityFactor r c := actualActionDensityFactor_right c θ
      linear_combination (Real.exp (-r*z))*hL + (Real.exp (-r*z))*hR
    · simp only [ite_eq_right (not_le.mpr (sub_neg.mpr (lt_of_not_ge hcz))),ite_eq_right hcz,
        mul_zero,add_zero,one_mul,mul_one]
      rw [show -(r*z)= -r*z by ring, ← mul_assoc]
      exact congrArg (fun k : ℝ => k*Real.exp (-r*z)) (actualActionDensityFactor_left c θ)
  · have hn : ¬ 0 ≤ z-c := not_le.mpr (sub_neg.mpr (lt_of_lt_of_le (lt_of_not_ge hz) hc))
    simp [tiltedActionDensityFormula,hz,hn]

#print axioms tiltedIncrement_with_actionDensity
end StrongMaximalEndpoint
