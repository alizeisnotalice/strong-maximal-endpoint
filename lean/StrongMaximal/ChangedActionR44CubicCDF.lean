import StrongMaximal.ChangedActionR44ActualEdgeworth
import StrongMaximal.ChangedActionR44StandardizedLocation
import PaperThresholdCDF

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped Topology

theorem R44_variance_fourier_zero (a : ℝ) : fourierVar a=tiltedVariance a 0 := by
  simp [fourierVar,fourierP,tiltedVariance,tiltedActionP,actionP]

theorem R44_cubic_fourier_zero (a : ℝ) : fourierK3 a=tiltedThird a 0 := by
  simp [fourierK3,fourierP,tiltedThird,tiltedActionP,actionP]

theorem R44_zeroTilt_cubic_value (μ : ℝ) (hμ : μ=1+Real.exp (-μ)) :
    tiltedThird μ 0=μ*(3-μ) := by
  have hμ₀ : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  rw [← R44_cubic_fourier_zero]
  unfold fourierK3
  change 2+μ^3*actionP μ*(1-actionP μ)*(1-2*actionP μ)=_
  rw [actionP_mu hμ]
  field_simp [hμ₀.ne']
  <;> ring

theorem R44_zeroTilt_cubic_variance_limit (a : ℕ→ℝ) (μ : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (ha : Tendsto a atTop (𝓝 μ)) :
    Tendsto (fun n => tiltedThird (a n) 0/(6*tiltedVariance (a n) 0)) atTop (𝓝 ((3-μ)/6)) := by
  have hμ₀ : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hp : Continuous actionP := by
    unfold actionP
    have H : Continuous (fun x : ℝ => 1+Real.exp x) := continuous_const.add Real.continuous_exp
    exact H.inv₀ (fun x => (add_pos zero_lt_one (Real.exp_pos x)).ne')
  have hc : Continuous (fun a => fourierK3 a) := by
    change Continuous (fun a => 2+a^3*actionP a*(1-actionP a)*(1-2*actionP a))
    fun_prop
  have hv : Continuous (fun a => fourierVar a) := by
    change Continuous (fun a => 1+a^2*actionP a*(1-actionP a))
    fun_prop
  have h := (hc.continuousAt.tendsto.comp ha).div ((hv.continuousAt.tendsto.comp ha).const_mul 6)
    (show 6*fourierVar μ≠0 by rw [R44_variance_fourier_zero,(R41_zeroTilt_optimal_coefficients μ hμ).2.1]; positivity)
  have e : fourierK3 μ/(6*fourierVar μ)=(3-μ)/6 := by
    rw [R44_cubic_fourier_zero,R44_zeroTilt_cubic_value μ hμ,R44_variance_fourier_zero,
      (R41_zeroTilt_optimal_coefficients μ hμ).2.1]
    field_simp [hμ₀.ne']
    <;> ring
  rw [e] at h
  change Tendsto (fun n => fourierK3 (a n)/(6*fourierVar (a n))) atTop (𝓝 ((3-μ)/6)) at h
  simpa only [R44_cubic_fourier_zero,R44_variance_fourier_zero] using h

/-- Strict CDF at the actual moving physical location. -/
theorem R44_actual_matched_CDF_formula (a u : ℝ) (n : ℕ) (hn : 0<n)
    (hN : 16^6≤n+1) (ha : |a|≤3) :
    let t : ℕ := n+1
    let d := (t:ℝ)*matchedEll a+u-(t:ℝ)*actionMean a
    let X := R44_shiftedStandardizedDeficit a u t
    let κ := tiltedSkewness a 0 t
    |(centeredTiltedSum a 0 t).real (Iio d) -
      (paperNormalTail X + κ/6*(1-X^2)*paperNormalPdf X)|≤edgeCDFRateConst/(t:ℝ) := by
  intro t d X κ
  have h := R44_actual_centered_edgeworth a d n hn hN ha
  simp only [R44_variance_fourier_zero,R44_cubic_fourier_zero] at h
  have hd : d/Real.sqrt ((t:ℝ)*tiltedVariance a 0) = -X := by
    unfold d X R44_shiftedStandardizedDeficit
    ring
  change |(centeredTiltedSum a 0 t).real (Iio d) -
    ((∫ u : ℝ in Iic (d/Real.sqrt ((t:ℝ)*tiltedVariance a 0)),edgeG u)-
      κ/6*edgeG2 (d/Real.sqrt ((t:ℝ)*tiltedVariance a 0)))|≤_ at h
  rw [hd,edgeG_integral_Iic_neg,edgeG2_at_neg] at h
  convert h using 2 <;> ring

#print axioms R44_zeroTilt_cubic_value
#print axioms R44_zeroTilt_cubic_variance_limit
#print axioms R44_actual_matched_CDF_formula
end StrongMaximalEndpoint
