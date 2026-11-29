import StrongMaximal.ChangedActionR44MatchedMomentScales
import StrongMaximal.ChangedActionCubicCancellation

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

noncomputable def R44_varianceRatio (μ a : ℝ) : ℝ := Real.sqrt (tiltedVariance a 0/μ)

set_option maxHeartbeats 4800000 in
/-- First-order variance perturbation at the optimizing action,
including the correct factor in the moving standard deviation. -/
theorem R44_variance_matched_scales (a : ℕ→ℝ) (N : ℕ→ℕ) (μ : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hN : Tendsto N atTop atTop)
    (ha : Tendsto a atTop (𝓝 μ))
    (hA : Tendsto (fun n => (a n-μ)/R44_rootScale (N n)) atTop (𝓝 (-Real.sqrt μ/2))) :
    Tendsto (fun n => R44_varianceRatio μ (a n)) atTop (𝓝 1) ∧
    Tendsto (fun n => (R44_varianceRatio μ (a n)-1)/R44_rootScale (N n)) atTop
      (𝓝 (-(μ-1)/(4*Real.sqrt μ))) := by
  have hm : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hp : 0<Real.sqrt μ := Real.sqrt_pos.2 hm
  obtain ⟨_,hVal,hDer⟩ := R41_zeroTilt_optimal_coefficients μ hμ
  have hP : μ*actionP μ=μ-1 := by rw [actionP_mu hμ]; field_simp [hm.ne']
  have hD : HasDerivAt (fun a => tiltedVariance a 0) (μ-1) μ := by
    have h := R41_zeroTiltVariance_action_deriv μ
    rw [h.deriv] at hDer
    rwa [hDer,hP] at h
  let V := fun n : ℕ => R44_rootScale (N n)
  let w := fun n : ℕ => R44_varianceRatio μ (a n)
  have hBig : ∀ᶠ n : ℕ in atTop, 1<N n := hN.eventually (eventually_gt_atTop 1)
  have hNe : ∀ᶠ n : ℕ in atTop, a n≠μ := by
    have A := hA.eventually_lt_const (show -Real.sqrt μ/2<0 by linarith only [hp])
    filter_upwards [A,hBig] with n hn hN'
    intro e
    rw [e,sub_self,zero_div] at hn
    exact (lt_irrefl _ hn)
  have hr := (hD.isLittleO.comp_tendsto ha).tendsto_div_nhds_zero
  change Tendsto (fun n => (tiltedVariance (a n) 0-tiltedVariance μ 0-(a n-μ) • (μ-1))/(a n-μ))
    atTop (𝓝 0) at hr
  rw [hVal] at hr
  have hv : Tendsto (fun n => (tiltedVariance (a n) 0-μ)/V n) atTop
      (𝓝 ((μ-1)*(-Real.sqrt μ/2))) := by
    have H := ((tendsto_const_nhds (x:=μ-1)).add hr).mul hA
    rw [add_zero] at H
    apply H.congr'
    filter_upwards [hNe,hBig] with n hn hg
    change ((μ-1)+(tiltedVariance (a n) 0-μ-(a n-μ) • (μ-1))/(a n-μ))*
      ((a n-μ)/V n)=(tiltedVariance (a n) 0-μ)/V n
    rw [smul_eq_mul]
    field_simp [sub_ne_zero.mpr hn,(R44_rootScale_pos hg).ne']
    <;> ring
  have hW : Tendsto w atTop (𝓝 1) := by
    have hVar : Tendsto (fun n => tiltedVariance (a n) 0) atTop (𝓝 (tiltedVariance μ 0)) :=
      hD.continuousAt.tendsto.comp ha
    rw [hVal] at hVar
    have J : Tendsto (fun n => tiltedVariance (a n) 0/μ) atTop (𝓝 (μ/μ)) := hVar.div_const μ
    rw [div_self hm.ne'] at J
    simpa only [w,R44_varianceRatio,Function.comp_def,Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp J
  refine ⟨hW,?_⟩
  have hDen := (hW.add_const 1).const_mul μ
  have hD₀ : μ*(1+1)≠0 := by positivity
  have H := hv.div hDen hD₀
  have ee : ((μ-1)*(-Real.sqrt μ/2))/(μ*(1+1))= -(μ-1)/(4*Real.sqrt μ) := by
    have he := Real.sq_sqrt hm.le
    field_simp [hm.ne',hp.ne']
    nlinarith only [he,congrArg (fun u : ℝ => μ*u) he]
  rw [ee] at H
  apply H.congr'
  apply Eventually.of_forall
  intro n
  have eh : w n^2=tiltedVariance (a n) 0/μ :=
    Real.sq_sqrt (div_nonneg (tiltedVariance_pos _ 0 (by norm_num)).le hm.le)
  have hw : 0≤w n := Real.sqrt_nonneg _
  have hds : μ*(w n+1)≠0 := by positivity
  change ((tiltedVariance (a n) 0-μ)/V n)/(μ*(w n+1))=(w n-1)/V n
  rw [div_div, mul_comm (V n),← div_div]
  congr 1
  apply (div_eq_iff hds).2
  have e : μ*(w n)^2=tiltedVariance (a n) 0 := by rw [eh]; field_simp [hm.ne']
  nlinarith only [e]

#print axioms R44_variance_matched_scales
end StrongMaximalEndpoint
