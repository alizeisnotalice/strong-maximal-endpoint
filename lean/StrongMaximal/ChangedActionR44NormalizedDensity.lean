import StrongMaximal.ChangedActionR44NormalizedCDF
import StrongMaximal.ChangedActionR44DensityEdgeworth

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

set_option maxHeartbeats 7200000 in
/-- The true physical density, with the fixed initialization shift,
is asymptotic to the Gaussian density at the original matched root. -/
theorem R44_actual_density_gaussian_scale (a : ℕ→ℝ) (μ C u : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (ha : Tendsto a atTop (𝓝 μ))
    (hGate : ∀ᶠ n : ℕ in atTop, |a n| ≤ 3 ∧ a n ≤ μ ∧
      |a n-μ|≤R44_exactMatchedDistance μ C (n+18) ∧
      matchedEll (a n)=μ-R44_exactMatchedDistance μ C (n+18)) :
    Tendsto (fun n =>
      let t : ℕ := n+18
      let r := (t:ℝ)*matchedEll (a n)+u
      R41_referenceDensity (a n) t r/R44_baseGaussianDensity μ t) atTop (𝓝 1) := by
  let T (n : ℕ) : ℕ := n+18
  let L (n : ℕ) := Real.log (T n:ℝ)
  let W (n : ℕ) := Real.sqrt (μ*(T n:ℝ))
  let B (n : ℕ) := R44_baseGaussianDensity μ (T n)
  let Z (n : ℕ) := paperZ μ (T n)
  let X (n : ℕ) := R44_shiftedStandardizedDeficit (a n) u (T n)
  let w (n : ℕ) := R44_varianceRatio μ (a n)
  let S (n : ℕ) := tiltedStandardDeviation (a n) 0 (T n)
  let r (n : ℕ) := (T n:ℝ)*matchedEll (a n)+u
  let κ (n : ℕ) := tiltedSkewness (a n) 0 (T n)
  let f (n : ℕ) := R41_referenceDensity (a n) (T n) (r n)
  let E (n : ℕ) := (S n)⁻¹*edgeRef (κ n) (-X n)
  have hμ₀ : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hT : Tendsto T atTop atTop := tendsto_add_atTop_nat 18
  have hP := hGate.mono (fun _ H => H.2)
  have hX := R44_shifted_standardized_location_limit a T μ C u hμ hT ha hP
  have hPDF := (R44_gaussian_tail_pdf_shift X T μ ((μ-1)/8-C) hμ₀ hT hX).1
  obtain ⟨hTop,_,_,hCube⟩ := R44_gaussian_local_location_limits X T μ ((μ-1)/8-C) hμ₀ hT hX
  have hAm := (R44_matched_action_and_mean_scales a T μ C hμ hT hP).1
  have hw := (R44_variance_matched_scales a T μ hμ hT ha hAm).1
  have hN (n : ℕ) : 0<T n := by unfold T; omega
  have hTR (n : ℕ) : (1:ℝ)<(T n:ℝ) := by exact_mod_cast (show 1<T n by unfold T; omega)
  have hTP (n : ℕ) : 0<(T n:ℝ) := by linarith only [hTR n]
  have hLP (n : ℕ) : 0<L n := Real.log_pos (hTR n)
  have hBP (n : ℕ) : 0<B n := R44_baseGaussianDensity_pos hμ₀ (hN n)
  have hWP (n : ℕ) : 0<W n := Real.sqrt_pos.2 (mul_pos hμ₀ (hTP n))
  have hwP (n : ℕ) : 0<w n := Real.sqrt_pos.2 (div_pos (tiltedVariance_pos _ 0 (by norm_num)) hμ₀)
  have hSP (n : ℕ) : 0<S n := tiltedStandardDeviation_pos _ _ (hN n) (by norm_num)
  have eqS (n : ℕ) : S n=W n*w n := R44_std_as_reference_mul_ratio μ (a n) (T n) hμ₀
  have hFirst : Tendsto (fun n => X n/W n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCube
    · filter_upwards [hTop.eventually_ge_atTop 1] with n h
      exact div_nonneg (zero_le_one.trans h) (hWP n).le
    · filter_upwards [hTop.eventually_ge_atTop 1] with n h
      have j := pow_le_pow_right₀ h (show (1:ℕ) ≤ 3 by decide)
      rw [pow_one] at j
      exact div_le_div_of_nonneg_right j (hWP n).le
  have hPoly : Tendsto (fun n => (3*(-X n)-(-X n)^3)/S n) atTop (𝓝 0) := by
    have H := ((hFirst.neg.const_mul 3).add hCube).div hw (one_ne_zero : (1:ℝ)≠0)
    simp only [neg_zero,mul_zero,add_zero,zero_div] at H
    apply H.congr'
    apply Eventually.of_forall
    intro n
    change (3*(-(X n/W n))+(X n)^3/W n)/w n=(3*(-X n)-(-X n)^3)/S n
    rw [eqS]
    field_simp [(hWP n).ne',(hwP n).ne']
    <;> ring
  have hPolyκ : Tendsto (fun n => (κ n/6)*(3*(-X n)-(-X n)^3)) atTop (𝓝 0) := by
    have H := (R44_zeroTilt_cubic_variance_limit a μ hμ ha).mul hPoly
    rw [mul_zero] at H
    apply H.congr'
    apply Eventually.of_forall
    intro n
    let v := tiltedVariance (a n) 0
    have eS : (S n)^2=(T n:ℝ)*v := tiltedStd_sq _ _ _ (by norm_num)
    have hv : 0<v := tiltedVariance_pos _ 0 (by norm_num)
    have E : κ n/6=tiltedThird (a n) 0/(6*v)/S n := by
      unfold κ tiltedSkewness
      change (T n:ℝ)*tiltedThird (a n) 0/(S n)^3/6=_
      rw [pow_succ,eS]
      field_simp [(hTP n).ne',hv.ne',(hSP n).ne']
      <;> ring
    change tiltedThird (a n) 0/(6*v)*((3*(-X n)-(-X n)^3)/S n)=κ n/6*(3*(-X n)-(-X n)^3)
    rw [E]
    ring
  have hE : Tendsto (fun n => E n/B n) atTop (𝓝 1) := by
    have H := (hPDF.div hw (one_ne_zero : (1:ℝ)≠0)).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).sub hPolyκ)
    simp only [div_one,sub_zero,mul_one] at H
    apply H.congr'
    apply Eventually.of_forall
    intro n
    have hp : 0<paperNormalPdf (Z n) := by unfold paperNormalPdf millsDensity; positivity [Real.pi_pos]
    change ((paperNormalPdf (X n)/paperNormalPdf (Z n))/w n)*
      (1-(κ n/6)*(3*(-X n)-(-X n)^3))=E n/B n
    unfold E B R44_baseGaussianDensity edgeRef edgeG3
    rw [edgeG_neg,edgeG_eq_paperNormalPdf,eqS]
    change _=(W n*w n)⁻¹*(paperNormalPdf (X n)-
      κ n/6*((3*(-X n)-(-X n)^3)*paperNormalPdf (X n)))/(paperNormalPdf (Z n)/W n)
    field_simp [(hWP n).ne',(hwP n).ne',hp.ne']
    <;> ring
  have hErr : Tendsto (fun n => (f n-E n)/B n) atTop (𝓝 0) := by
    have H₁ := (R44_inverse_horizon_over_endpoint_scale hμ₀).comp hT
    have H₂ := ((R44_gaussian_logarithmic_scales μ hμ₀).1.comp hT).div hw
      (one_ne_zero : (1:ℝ)≠0)
    rw [zero_div] at H₂
    have H := (H₁.mul H₂).const_mul (R41_zeroConst/(2*Real.pi))
    simp only [zero_mul,mul_zero] at H
    apply tendsto_iff_dist_tendsto_zero.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    · exact Eventually.of_forall (fun _ => dist_nonneg)
    · filter_upwards [hGate,(tendsto_add_atTop_nat 18).eventually_ge_atTop (16^6)] with n hG hlarge
      have eT : n+15+3=T n := by unfold T; omega
      have J := R44_actual_physical_density_edgeworth (a n) (r n) (n+15) (by omega) hG.1
        (by rw [eT]; exact_mod_cast hlarge)
      simp only [eT] at J
      have eX : (r n-(T n:ℝ)*actionMean (a n))/S n = -X n := by
        unfold X R44_shiftedStandardizedDeficit r S tiltedStandardDeviation
        ring
      change |f n-(S n)⁻¹*edgeRef (κ n) ((r n-(T n:ℝ)*actionMean (a n))/S n)| ≤
        R41_zeroConst/((T n:ℝ)*(2*Real.pi*S n)) at J
      rw [eX] at J
      change |f n-E n|≤_ at J
      change dist ((f n-E n)/B n) 0≤R41_zeroConst/(2*Real.pi)*
        ((1/(T n:ℝ)/(B n*L n))*((L n/W n)/w n))
      rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (hBP n)]
      refine (div_le_div_of_nonneg_right J (hBP n).le).trans_eq ?_
      rw [eqS]
      field_simp [(hTP n).ne',(hBP n).ne',(hLP n).ne',(hWP n).ne',(hwP n).ne',Real.pi_ne_zero]
      <;> ring
  have H := hE.add hErr
  rw [add_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun n => by
    change E n/B n+(f n-E n)/B n=f n/B n
    ring)

#print axioms R44_actual_density_gaussian_scale
end StrongMaximalEndpoint
