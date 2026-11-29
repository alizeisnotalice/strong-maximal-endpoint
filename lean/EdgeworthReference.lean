import GaussianDerivativeSpectra
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set Filter
open scoped FourierTransform Topology

private theorem fourier_integrand_integrable (f : ℝ → ℂ) (hf : Integrable f) (v : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (Complex.ofReal (-2*Real.pi*x*v)*Complex.I) • f x) := by
  have hh : Continuous (fun x : ℝ => Complex.exp (Complex.ofReal (-2*Real.pi*x*v)*Complex.I)) := by fun_prop
  refine hf.norm.mono' (hh.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    simp [norm_smul, Complex.norm_exp, Complex.mul_re]

theorem realFourier_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (v : ℝ) :
    𝓕 (fun x => f x-g x) v = 𝓕 f v-𝓕 g v := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_sub]
  exact integral_sub (fourier_integrand_integrable f hf v) (fourier_integrand_integrable g hg v)

theorem realFourier_mul_const (f : ℝ → ℂ) (c : ℂ) (v : ℝ) :
    𝓕 (fun x => c*f x) v = c*𝓕 f v := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

noncomputable def edgeRef (k : ℝ) (x : ℝ) : ℝ := edgeG x - k/6*edgeG3 x

theorem edgeRef_fourier (k v : ℝ) :
    𝓕 (fun x => (edgeRef k x : ℂ)) v =
      Complex.ofReal (Real.exp (-((-2*Real.pi*v)^2/2))) *
        (1 + Complex.ofReal k*(Complex.ofReal (-2*Real.pi*v)*Complex.I)^3/6) := by
  have hG : Integrable edgeG := integrable_gaussianPDFReal _ _
  have h3 := edgeG3_integrable.ofReal.const_mul (Complex.ofReal (k/6))
  have heq (x : ℝ) : (edgeRef k x : ℂ) =
      (edgeG x : ℂ) - Complex.ofReal (k/6)*(edgeG3 x : ℂ) := by
    simp only [edgeRef, Complex.ofReal_sub, Complex.ofReal_mul]
  conv_lhs => arg 1; intro x; rw [heq x]
  calc
    _ = (𝓕 (fun x : ℝ => (edgeG x : ℂ))) v -
        (𝓕 (fun x : ℝ => Complex.ofReal (k/6)*(edgeG3 x : ℂ))) v :=
          realFourier_sub hG.ofReal h3 v
    _ = _ := by
      rw [realFourier_mul_const, edgeG_fourier, edgeG3_fourier]
      push_cast
      ring

theorem edgeG2_tendsto_atBot : Tendsto edgeG2 atBot (𝓝 0) := by
  have h2 := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (a := (1/2 : ℝ)) (by norm_num) 2).mono_left atBot_le_cocompact
  have h0 := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (a := (1/2 : ℝ)) (by norm_num) 0).mono_left atBot_le_cocompact
  have h := (h2.sub h0).const_mul ((Real.sqrt (2*Real.pi))⁻¹)
  simp only [Real.rpow_two, sq_abs, Real.rpow_zero, one_mul, sub_zero, mul_zero] at h
  convert h using 1
  funext x
  simp only [edgeG2, edgeG_closed]
  rw [show -(x^2/2) = -(1/2:ℝ)*x^2 by ring]
  ring

theorem edgeG3_integral_Iic (z : ℝ) : ∫ x in Iic z, edgeG3 x = edgeG2 z := by
  simpa using (integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ => edgeG2_hasDerivAt x) edgeG3_integrable.integrableOn edgeG2_tendsto_atBot)

theorem edgeRef_integral_Iic (k z : ℝ) :
    ∫ x in Iic z, edgeRef k x =
      (∫ x in Iic z, edgeG x) - k/6*edgeG2 z := by
  change (∫ x in Iic z, edgeG x-k/6*edgeG3 x) = _
  have hG : Integrable edgeG := integrable_gaussianPDFReal _ _
  rw [integral_sub hG.integrableOn (edgeG3_integrable.const_mul _).integrableOn, integral_const_mul,
    edgeG3_integral_Iic]

#print axioms edgeRef_fourier
#print axioms edgeRef_integral_Iic
end StrongMaximalEndpoint
