import FourierPrimitiveCore

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped FourierTransform Real Topology

noncomputable def fourierDifferencePrimitive (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  (𝓕 f) (-v) / (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))

set_option maxHeartbeats 800000 in
theorem integral_density_eq_fourier_primitive (f : ℝ → ℂ)
    (hc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f))
    (hG : Integrable (fourierDifferencePrimitive f)) (x : ℝ) :
    (∫ y : ℝ in Iic x, f y) = (𝓕 (fourierDifferencePrimitive f)) x := by
  let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I
  let G := fourierDifferencePrimitive f
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have heq : (fun v : ℝ => (c*(v : ℂ)) • G v) =ᵐ[(volume : Measure ℝ)] fun v => (𝓕 f) (-v) := by
    filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with v hv
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv
    simpa only [G, c, fourierDifferencePrimitive, smul_eq_mul] using
      (mul_div_cancel₀ ((𝓕 f) (-v)) (mul_ne_zero hc0 hv0))
  have hFneg : Integrable (fun v : ℝ => (𝓕 f) (-v)) := by
    simpa [Function.comp_def] using (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hF
  have hG1 : Integrable (fun v : ℝ => v • G v) := by
    have hh : Integrable (fun v : ℝ => c⁻¹ * ((𝓕 f) (-v))) := hFneg.const_mul c⁻¹
    refine hh.congr ?_
    filter_upwards [heq] with v hv
    change ((c*(v:ℂ)) • G v) = (𝓕 f) (-v) at hv
    rw [← hv, Complex.real_smul]
    simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  exact fourier_primitive_core f G hc hf hF hG hG1 heq x

#print axioms integral_density_eq_fourier_primitive
end StrongMaximalEndpoint
