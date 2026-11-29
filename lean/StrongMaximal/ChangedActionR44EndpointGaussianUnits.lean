import StrongMaximal.ChangedActionR44GaussianScales

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

noncomputable def R44_baseGaussianDensity (μ : ℝ) (N : ℕ) : ℝ :=
  paperNormalPdf (paperZ μ N)/Real.sqrt (μ*(N:ℝ))

theorem R44_baseGaussianDensity_pos {μ : ℝ} (hμ : 0<μ) {N : ℕ} (hN : 0<N) :
    0<R44_baseGaussianDensity μ N := by
  unfold R44_baseGaussianDensity paperNormalPdf millsDensity
  positivity [Real.pi_pos]

theorem R44_baseGaussianDensity_ratio {μ : ℝ} (hμ : 0<μ) :
    Tendsto (fun N : ℕ => R44_baseGaussianDensity μ N / R44_logScale N) atTop (𝓝 1) :=
  paperNormalPdf_at_centering_scale hμ

/-- Absolute O(1/N) is negligible in the true endpoint units f_G log N. -/
theorem R44_inverse_horizon_over_endpoint_scale {μ : ℝ} (hμ : 0<μ) :
    Tendsto (fun N : ℕ => (1/(N:ℝ))/(R44_baseGaussianDensity μ N * Real.log (N:ℝ)))
      atTop (𝓝 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hI : Tendsto (fun N : ℕ => (Real.log (N:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL
  have hA := (R44_baseGaussianDensity_ratio hμ).inv₀ (one_ne_zero : (1:ℝ)≠0)
  rw [inv_one] at hA
  have H := hA.mul (hI.pow 2)
  simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
  have hNR : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have hN₀ : 0<(N:ℝ) := by linarith only [hNR]
  have hl := Real.log_pos hNR
  have hb := R44_baseGaussianDensity_pos hμ (show 0<N by omega)
  change (R44_baseGaussianDensity μ N/R44_logScale N)⁻¹*((Real.log (N:ℝ))⁻¹)^2=
    (1/(N:ℝ))/(R44_baseGaussianDensity μ N*Real.log (N:ℝ))
  unfold R44_logScale
  field_simp [hN₀.ne',hl.ne',hb.ne']
  <;> ring

/-- The base density correction scale is larger than 1/N but vanishes. -/
theorem R44_endpoint_scale_tendsto_zero {μ : ℝ} (hμ : 0<μ) :
    Tendsto (fun N : ℕ => R44_baseGaussianDensity μ N*Real.log (N:ℝ)) atTop (𝓝 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₀ : Tendsto (fun N : ℕ => Real.log (N:ℝ)/Real.sqrt (μ*(N:ℝ))) atTop (𝓝 0) :=
    (R44_gaussian_logarithmic_scales μ hμ).1
  have h₂ : Tendsto (fun N : ℕ => (Real.log (N:ℝ))^2/(N:ℝ)) atTop (𝓝 0) := by
    have H := (h₀.pow 2).const_mul μ
    simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    have hN : 0<(N:ℝ) := by exact_mod_cast hn
    change μ*(Real.log (N:ℝ)/Real.sqrt (μ*(N:ℝ)))^2=(Real.log (N:ℝ))^2/(N:ℝ)
    rw [div_pow,Real.sq_sqrt (mul_nonneg hμ.le hN.le)]
    field_simp [hμ.ne',hN.ne']
  have H := (R44_baseGaussianDensity_ratio hμ).mul h₂
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hn
  have hN : (1:ℝ)<(N:ℝ) := by exact_mod_cast hn
  have hl : 0<Real.log (N:ℝ) := Real.log_pos hN
  have hN₀ : 0<(N:ℝ) := by linarith only [hN]
  change (R44_baseGaussianDensity μ N/R44_logScale N)*
    ((Real.log (N:ℝ))^2/(N:ℝ))=R44_baseGaussianDensity μ N*Real.log (N:ℝ)
  unfold R44_logScale
  field_simp [hl.ne',hN₀.ne']

#print axioms R44_inverse_horizon_over_endpoint_scale
#print axioms R44_endpoint_scale_tendsto_zero
end StrongMaximalEndpoint
