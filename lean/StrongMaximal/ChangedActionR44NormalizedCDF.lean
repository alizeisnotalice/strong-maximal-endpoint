import StrongMaximal.ChangedActionR44CubicCDF
import StrongMaximal.ChangedActionR44GaussianShiftLimits
import StrongMaximal.ChangedActionR44EndpointGaussianUnits

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped Topology

theorem R44_std_as_reference_mul_ratio (μ a : ℝ) (N : ℕ) (hμ : 0<μ) :
    tiltedStandardDeviation a 0 N =
      Real.sqrt (μ*(N:ℝ))*R44_varianceRatio μ a := by
  unfold tiltedStandardDeviation R44_varianceRatio
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [hμ.ne']
  <;> ring

set_option maxHeartbeats 7800000 in
/-- The exact log-order lower-side CDF excess, normalized in Gaussian
density units. All approximations refer to the actual finite iid sum. -/
theorem R44_actual_matched_CDF_log_coefficient (a : ℕ→ℝ) (μ C u : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (ha : Tendsto a atTop (𝓝 μ))
    (hGate : ∀ᶠ n : ℕ in atTop, |a n| ≤ 3 ∧ a n ≤ μ ∧
      |a n-μ|≤R44_exactMatchedDistance μ C (n+18) ∧
      matchedEll (a n)=μ-R44_exactMatchedDistance μ C (n+18)) :
    Tendsto (fun n =>
      let t : ℕ := n+18
      let d := (t:ℝ)*matchedEll (a n)+u-(t:ℝ)*actionMean (a n)
      ((centeredTiltedSum (a n) 0 t).real (Iio d)+d/(t:ℝ))/
        (R44_baseGaussianDensity μ t*Real.log (t:ℝ)))
      atTop (𝓝 (C-(9-μ)/24)) := by
  let T (n : ℕ) : ℕ := n+18
  let L (n : ℕ) := Real.log (T n:ℝ)
  let W (n : ℕ) := Real.sqrt (μ*(T n:ℝ))
  let B (n : ℕ) := R44_baseGaussianDensity μ (T n)
  let Z (n : ℕ) := paperZ μ (T n)
  let X (n : ℕ) := R44_shiftedStandardizedDeficit (a n) u (T n)
  let w (n : ℕ) := R44_varianceRatio μ (a n)
  let d (n : ℕ) := (T n:ℝ)*matchedEll (a n)+u-(T n:ℝ)*actionMean (a n)
  let F (n : ℕ) := (centeredTiltedSum (a n) 0 (T n)).real (Iio (d n))
  let κ (n : ℕ) := tiltedSkewness (a n) 0 (T n)
  let A (n : ℕ) := B n*L n
  let E (n : ℕ) := paperNormalTail (X n)+κ n/6*(1-(X n)^2)*paperNormalPdf (X n)
  have hμ₀ : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hT : Tendsto T atTop atTop := tendsto_add_atTop_nat 18
  have hP := hGate.mono (fun _ H => H.2)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hT)
  have hI : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hX := R44_shifted_standardized_location_limit a T μ C u hμ hT ha hP
  obtain ⟨hPDF,hTail⟩ := R44_gaussian_tail_pdf_shift X T μ ((μ-1)/8-C) hμ₀ hT hX
  obtain ⟨_,_,hXL,_⟩ := R44_gaussian_local_location_limits X T μ ((μ-1)/8-C) hμ₀ hT hX
  obtain ⟨hAm,hM⟩ := R44_matched_action_and_mean_scales a T μ C hμ hT hP
  obtain ⟨hW,_⟩ := R44_variance_matched_scales a T μ hμ hT ha hAm
  have hTN (n : ℕ) : 1<T n := by unfold T; omega
  have hTR (n : ℕ) : (1:ℝ)<(T n:ℝ) := by exact_mod_cast hTN n
  have hTP (n : ℕ) : 0<(T n:ℝ) := by linarith only [hTR n]
  have hLP (n : ℕ) : 0<L n := Real.log_pos (hTR n)
  have hBP (n : ℕ) : 0<B n := R44_baseGaussianDensity_pos hμ₀ (by unfold T; omega)
  have hAP (n : ℕ) : 0<A n := mul_pos (hBP n) (hLP n)
  have hWP (n : ℕ) : 0<W n := Real.sqrt_pos.2 (mul_pos hμ₀ (hTP n))
  have hwP (n : ℕ) : 0<w n := Real.sqrt_pos.2 (div_pos (tiltedVariance_pos _ 0 (by norm_num)) hμ₀)
  have hTail' : Tendsto (fun n => (paperNormalTail (X n)-paperNormalTail (Z n))/A n)
      atTop (𝓝 (C-(μ-1)/8)) := by
    have h := hTail
    rw [show -((μ-1)/8-C)=C-(μ-1)/8 by ring] at h
    apply h.congr'
    exact Eventually.of_forall (fun n => by
      change (paperNormalTail (X n)-paperNormalTail (Z n))/(paperNormalPdf (Z n)*L n/W n)=
        (paperNormalTail (X n)-paperNormalTail (Z n))/A n
      unfold A B R44_baseGaussianDensity
      change _=(paperNormalTail (X n)-paperNormalTail (Z n))/((paperNormalPdf (Z n)/W n)*L n)
      ring)
  have hOneX : Tendsto (fun n => (1-(X n)^2)/L n) atTop (𝓝 (-1)) := by
    have h := hI.sub (hXL.pow 2)
    simp only [one_pow,zero_sub] at h
    apply h.congr'
    exact Eventually.of_forall (fun n => by
      change (L n)⁻¹-(X n/Real.sqrt (L n))^2=(1-(X n)^2)/L n
      rw [div_pow,Real.sq_sqrt (hLP n).le]
      ring)
  have hEdge : Tendsto (fun n => (κ n/6*(1-(X n)^2)*paperNormalPdf (X n))/A n)
      atTop (𝓝 (-((3-μ)/6))) := by
    have h := (((R44_zeroTilt_cubic_variance_limit a μ hμ ha).mul hOneX).mul hPDF).div hW
      (one_ne_zero : (1:ℝ)≠0)
    simp only [mul_neg,neg_mul,mul_one,div_one] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    let v := tiltedVariance (a n) 0
    let S := tiltedStandardDeviation (a n) 0 (T n)
    have hp : 0 < paperNormalPdf (Z n) := by unfold paperNormalPdf millsDensity; positivity [Real.pi_pos]
    have hS : S=W n*w n := R44_std_as_reference_mul_ratio μ (a n) (T n) hμ₀
    have hS' : S^2=(T n:ℝ)*v := tiltedStd_sq _ _ _ (by norm_num)
    have hv : 0<v := tiltedVariance_pos _ 0 (by norm_num)
    have hsp : 0<S := tiltedStandardDeviation_pos _ _ (by unfold T; omega) (by norm_num)
    change (tiltedThird (a n) 0/(6*v)*((1-X n^2)/L n)*(paperNormalPdf (X n)/paperNormalPdf (Z n)))/w n =
      κ n/6*(1-X n^2)*paperNormalPdf (X n)/A n
    have eκ : κ n/6=tiltedThird (a n) 0/(6*v)/S := by
      unfold κ tiltedSkewness
      change (T n:ℝ)*tiltedThird (a n) 0/S^3/6=_
      rw [pow_succ,hS']
      field_simp [(hTP n).ne',hv.ne',hsp.ne']
      <;> ring
    rw [eκ,hS]
    unfold A B R44_baseGaussianDensity
    change _=tiltedThird (a n) 0/(6*v)/(W n*w n)*(1-X n^2)*paperNormalPdf (X n)/
      ((paperNormalPdf (Z n)/W n)*L n)
    field_simp [hp.ne',(hWP n).ne',(hwP n).ne',(hLP n).ne',hv.ne']
    <;> ring
  have hE : Tendsto (fun n => (F n-E n)/A n) atTop (𝓝 0) := by
    have ht := ((R44_inverse_horizon_over_endpoint_scale hμ₀).comp hT).const_mul edgeCDFRateConst
    rw [mul_zero] at ht
    apply tendsto_iff_dist_tendsto_zero.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall (fun _ => dist_nonneg)
    · filter_upwards [hGate,(tendsto_add_atTop_nat 18).eventually_ge_atTop (16^6)] with n hG hlarge
      have ef : n+17+1=T n := by unfold T; omega
      have J := R44_actual_matched_CDF_formula (a n) u (n+17) (by omega)
        (by rwa [ef]) hG.1
      simp only [ef] at J
      change |F n-E n|≤edgeCDFRateConst/(T n:ℝ) at J
      change dist ((F n-E n)/A n) 0≤edgeCDFRateConst*((1/(T n:ℝ))/A n)
      rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (hAP n)]
      exact (div_le_div_of_nonneg_right J (hAP n).le).trans_eq (by ring)
  have hGap : Tendsto (fun n => (paperNormalTail (Z n)+d n/(T n:ℝ))/A n) atTop (𝓝 0) := by
    have hNR := ((R44_baseGaussianDensity_ratio hμ₀).comp hT).inv₀ (one_ne_zero : (1:ℝ)≠0)
    rw [inv_one] at hNR
    have hU : Tendsto (fun n => u/L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
    have h := (((tendsto_const_nhds (x:=C)).add hM).add hU).mul (hNR.mul hI)
    simp only [add_zero,mul_zero] at h
    apply h.congr'
    filter_upwards [hP] with n hG
    have hx := hG.2.2
    have ht₀ : 0<T n := by unfold T; omega
    have hRoot := (paperZ_spec hμ₀ ht₀).2
    have hmN : Real.sqrt (μ/(T n:ℝ))=W n/(T n:ℝ) := by
      unfold W
      rw [Real.sqrt_div hμ₀.le,Real.sqrt_mul hμ₀.le]
      have hp : 0<Real.sqrt (T n:ℝ) := Real.sqrt_pos.2 (hTP n)
      field_simp [hp.ne',(hTP n).ne']
      nlinarith only [Real.sq_sqrt (hTP n).le,congrArg (fun x : ℝ => Real.sqrt μ*x) (Real.sq_sqrt (hTP n).le)]
    have eT : paperNormalTail (Z n)=W n*Z n/(T n:ℝ) := by
      change paperNormalTail (Z n)=_ at hRoot
      rw [hRoot,hmN]
      ring
    change ((C+(μ-actionMean (a n))/R44_logScale (T n))+u/L n)*
      ((B n/R44_logScale (T n))⁻¹*(L n)⁻¹)=(paperNormalTail (Z n)+d n/(T n:ℝ))/A n
    rw [eT]
    unfold d A
    rw [hx]
    change _=(W n*Z n/(T n:ℝ)+((T n:ℝ)*(μ-(W n*Z n/(T n:ℝ)-C*(L n/(T n:ℝ))))+u-
      (T n:ℝ)*actionMean (a n))/(T n:ℝ))/(B n*L n)
    unfold R44_logScale
    change ((C+(μ-actionMean (a n))/(L n/(T n:ℝ)))+u/L n)*
      ((B n/(L n/(T n:ℝ)))⁻¹*(L n)⁻¹)=_
    field_simp [(hTP n).ne',(hBP n).ne',(hLP n).ne']
    <;> ring
  have H := ((hE.add hTail').add hEdge).add hGap
  have he : ((0+(C-(μ-1)/8))+ -((3-μ)/6))+0=C-(9-μ)/24 := by ring
  rw [he] at H
  apply H.congr'
  exact Eventually.of_forall (fun n => by unfold E; ring)

#print axioms R44_actual_matched_CDF_log_coefficient
end StrongMaximalEndpoint
