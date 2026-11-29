import ActualDensityFourier
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory
open scoped FourierTransform NNReal

noncomputable def edgeG (x : ℝ) : ℝ := gaussianPDFReal 0 1 x
noncomputable def edgeG1 (x : ℝ) : ℝ := -x*edgeG x
noncomputable def edgeG2 (x : ℝ) : ℝ := (x^2-1)*edgeG x
noncomputable def edgeG3 (x : ℝ) : ℝ := (3*x-x^3)*edgeG x

theorem edgeG_closed (x : ℝ) : edgeG x = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2/2)) := by
  simp [edgeG, gaussianPDFReal, neg_div]

theorem edgeG_hasDerivAt (x : ℝ) : HasDerivAt edgeG (edgeG1 x) x := by
  have h := ((((hasDerivAt_id x).pow 2).div_const 2).neg.exp).const_mul (Real.sqrt (2*Real.pi))⁻¹
  convert h using 1
  · funext y; simp [edgeG_closed]
  · simp [edgeG1, edgeG_closed]; ring

theorem edgeG1_hasDerivAt (x : ℝ) : HasDerivAt edgeG1 (edgeG2 x) x := by
  have h := (hasDerivAt_id x).neg.mul (edgeG_hasDerivAt x)
  convert h using 1
  · funext y; simp [edgeG1]
  · simp [edgeG1, edgeG2]; ring

theorem edgeG2_hasDerivAt (x : ℝ) : HasDerivAt edgeG2 (edgeG3 x) x := by
  have h := (((hasDerivAt_id x).pow 2).sub_const 1).mul (edgeG_hasDerivAt x)
  convert h using 1
  · funext y; simp [edgeG2]
  · simp [edgeG1, edgeG2, edgeG3]; ring

private theorem edgeG_mul_pow_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x^n * edgeG x) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := (1/2:ℝ)) (by norm_num)
    (s := (n:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul ((Real.sqrt (2*Real.pi))⁻¹)
  convert h using 1
  funext x
  rw [edgeG_closed, Real.rpow_natCast]
  rw [show -(x^2/2) = -(1/2:ℝ)*x^2 by ring]
  ring

theorem edgeG1_integrable : Integrable edgeG1 := by
  have h := (edgeG_mul_pow_integrable 1).neg
  convert h using 1
  funext x
  simp [edgeG1, Pi.neg_apply]

theorem edgeG2_integrable : Integrable edgeG2 := by
  have h0 : Integrable edgeG := by simpa using (edgeG_mul_pow_integrable 0)
  have h := (edgeG_mul_pow_integrable 2).sub h0
  convert h using 1
  funext x
  simp [edgeG2, sub_mul]

theorem edgeG3_integrable : Integrable edgeG3 := by
  have h := ((edgeG_mul_pow_integrable 1).const_mul 3).sub (edgeG_mul_pow_integrable 3)
  convert h using 1
  funext x
  simp [edgeG3, sub_mul, mul_assoc, Pi.sub_apply]

theorem edgeG_fourier (v : ℝ) :
    𝓕 (fun x : ℝ => (edgeG x : ℂ)) v =
      Complex.ofReal (Real.exp (-((-2*Real.pi*v)^2/2))) := by
  unfold edgeG
  rw [density_charFun (measurable_gaussianPDFReal 0 1) (gaussianPDFReal_nonneg 0 1), 
    ← gaussianPDF_def, ← gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    charFun_gaussianReal]
  rw [Complex.ofReal_exp]
  congr 1
  norm_num

set_option maxHeartbeats 1200000 in
private theorem fourier_ofReal_derivative {f d : ℝ → ℝ} (hf : Integrable f) (hd : Integrable d)
    (hder : ∀ x, HasDerivAt f (d x) x) (v : ℝ) :
    𝓕 (fun x : ℝ => (d x : ℂ)) v =
      (2*(Real.pi:ℂ)*Complex.I*(v:ℂ))*𝓕 (fun x : ℝ => (f x : ℂ)) v := by
  have hdd : deriv (fun x : ℝ => (f x:ℂ)) = fun x : ℝ => (d x:ℂ) := by
    funext x
    exact (hder x).ofReal_comp.deriv
  have hf' : Differentiable ℝ (fun x : ℝ => (f x:ℂ)) :=
    fun x => (hder x).ofReal_comp.differentiableAt
  have hdi : Integrable (deriv (fun x : ℝ => (f x:ℂ))) := by rw [hdd]; exact hd.ofReal
  have hi : Integrable (fun x : ℝ => (f x:ℂ)) := hf.ofReal
  have h0 := Real.fourier_deriv (f := fun x : ℝ => (f x:ℂ)) hi hf' hdi
  have h := congrFun h0 v
  rw [hdd] at h
  exact h

theorem edgeG3_fourier (v : ℝ) :
    𝓕 (fun x : ℝ => (edgeG3 x : ℂ)) v =
      (2*(Real.pi:ℂ)*Complex.I*(v:ℂ))^3 *
        Complex.ofReal (Real.exp (-((-2*Real.pi*v)^2/2))) := by
  have h0 : Integrable edgeG := integrable_gaussianPDFReal _ _
  rw [fourier_ofReal_derivative edgeG2_integrable edgeG3_integrable edgeG2_hasDerivAt,
      fourier_ofReal_derivative edgeG1_integrable edgeG2_integrable edgeG1_hasDerivAt,
      fourier_ofReal_derivative h0 edgeG1_integrable edgeG_hasDerivAt, edgeG_fourier]
  ring

#print axioms edgeG3_fourier
#print axioms edgeG1_hasDerivAt
#print axioms edgeG2_hasDerivAt
#print axioms edgeG3_integrable
#print axioms edgeG_fourier
end StrongMaximalEndpoint
