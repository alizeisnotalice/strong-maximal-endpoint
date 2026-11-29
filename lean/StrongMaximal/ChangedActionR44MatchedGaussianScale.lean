import GaussianCenteringAsymptotic

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

/-- The exact distance of the R44 matched parameter below μ. -/
noncomputable def R44_exactMatchedDistance (μ C : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (μ*(N:ℝ))*paperZ μ N/(N:ℝ)-C*(Real.log (N:ℝ)/(N:ℝ))

theorem R44_matched_distance_scale (μ C : ℝ) (hμ : 0<μ) :
    Tendsto (fun N : ℕ => R44_exactMatchedDistance μ C N /
      Real.sqrt (Real.log (N:ℝ)/(N:ℝ))) atTop (𝓝 (Real.sqrt μ)) ∧
    Tendsto (R44_exactMatchedDistance μ C) atTop (𝓝 0) := by
  let L := fun N : ℕ => Real.log (N:ℝ)/(N:ℝ)
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hN).tendsto_div_nhds_zero
  let V := fun N : ℕ => Real.sqrt (L N)
  have hV : Tendsto V atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hL
  have hz := paperZ_div_sqrt_log_tendsto hμ
  have hA := (tendsto_const_nhds (x:=Real.sqrt μ)).mul hz
  rw [mul_one] at hA
  have hC := (tendsto_const_nhds (x:=C)).mul hV
  rw [mul_zero] at hC
  have hx : Tendsto (fun N : ℕ => R44_exactMatchedDistance μ C N / V N) atTop (𝓝 (Real.sqrt μ)) := by
    have H := hA.sub hC
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
    have hNR : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
    have hp : 0<(N:ℝ) := by linarith only [hNR]
    have hl := Real.log_pos hNR
    have hn := Real.sqrt_pos.2 hp
    have hls := Real.sqrt_pos.2 hl
    have e : V N=Real.sqrt (Real.log (N:ℝ))/Real.sqrt (N:ℝ) := by
      unfold V L
      rw [Real.sqrt_div hl.le]
    change Real.sqrt μ*(paperZ μ N / Real.sqrt (Real.log (N:ℝ)))-C*V N =
      R44_exactMatchedDistance μ C N / V N
    have hv : 0<V N := by rw [e]; positivity
    have hVs : (V N)^2=L N := Real.sq_sqrt (div_nonneg hl.le hp.le)
    apply (eq_div_iff hv.ne').2
    have hD : Real.sqrt μ*(paperZ μ N / Real.sqrt (Real.log (N:ℝ)))*V N =
        Real.sqrt (μ*(N:ℝ))*paperZ μ N/(N:ℝ) := by
      rw [e,Real.sqrt_mul hμ.le]
      have hN' : (Real.sqrt (N:ℝ))^2=(N:ℝ) := Real.sq_sqrt hp.le
      field_simp [hp.ne',hn.ne',hls.ne']
      linear_combination -paperZ μ N * hN'
    unfold R44_exactMatchedDistance
    change _=Real.sqrt (μ*(N:ℝ))*paperZ μ N/(N:ℝ)-C*L N
    rw [sub_mul,hD,← hVs]
    ring
  refine ⟨hx,?_⟩
  have H := hx.mul hV
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
  have hNR : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have hv : 0<V N := Real.sqrt_pos.2 (div_pos (Real.log_pos hNR) (by linarith only [hNR]))
  exact div_mul_cancel₀ _ hv.ne'

#print axioms R44_matched_distance_scale
end StrongMaximalEndpoint
