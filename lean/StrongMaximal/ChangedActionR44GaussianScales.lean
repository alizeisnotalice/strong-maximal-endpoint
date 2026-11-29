import StrongMaximal.ChangedActionR44StandardizedLocation
import GaussianShiftControl

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

set_option maxHeartbeats 5000000 in
theorem R44_gaussian_logarithmic_scales (μ : ℝ) (hμ : 0<μ) :
    Tendsto (fun N : ℕ => Real.log (N:ℝ)/Real.sqrt (μ*(N:ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (Real.sqrt (Real.log (N:ℝ)))^3/Real.sqrt (μ*(N:ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => paperZ μ N*Real.log (N:ℝ)/Real.sqrt (μ*(N:ℝ))) atTop (𝓝 0) := by
  let L := fun N : ℕ => Real.log (N:ℝ)
  let T := fun N : ℕ => (N:ℝ)
  let W := fun N : ℕ => Real.sqrt (μ*T N)
  have hT : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hT
  have hZ : Tendsto (fun N : ℕ => L N/(T N)^((1:ℝ)/3)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/3 by norm_num)).comp_tendsto hT).tendsto_div_nhds_zero
  have hCube : Tendsto (fun N : ℕ => (L N)^3/T N) atTop (𝓝 0) := by
    have H := hZ.pow 3
    rw [zero_pow (by decide : (3:ℕ)≠0)] at H
    apply H.congr'
    exact Eventually.of_forall (fun N => by
      change (L N/(T N)^((1:ℝ)/3))^3=(L N)^3/T N
      have e : ((T N)^((1:ℝ)/3))^3=T N := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by unfold T; positivity)]
        norm_num
      rw [div_pow,e])
  have hA : Tendsto (fun N : ℕ => (Real.sqrt (L N))^3/W N) atTop (𝓝 0) := by
    have H := (Real.continuous_sqrt.continuousAt.tendsto.comp hCube).div_const (Real.sqrt μ)
    simp only [Real.sqrt_zero,zero_div] at H
    apply H.congr'
    filter_upwards [hL.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N hn hN
    have hL₀ : 0≤L N := zero_le_one.trans hn
    have hT₀ : 0≤T N := by unfold T; positivity
    change Real.sqrt ((L N)^3/T N)/Real.sqrt μ=(Real.sqrt (L N))^3/W N
    rw [Real.sqrt_div (by positivity)]
    have e : Real.sqrt ((L N)^3)=(Real.sqrt (L N))^3 := by
      rw [show (L N)^3=(L N)^2*L N by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL₀,
        pow_succ,Real.sq_sqrt hL₀]
    unfold W
    rw [e,Real.sqrt_mul hμ.le,div_div,mul_comm (Real.sqrt (T N))]
  have hB : Tendsto (fun N : ℕ => L N/W N) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
    · filter_upwards [hL.eventually_ge_atTop 1] with N hn
      exact div_nonneg (zero_le_one.trans hn) (Real.sqrt_nonneg _)
    · filter_upwards [hL.eventually_ge_atTop 1] with N hn
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have H := pow_le_pow_right₀ (Real.one_le_sqrt.2 hn) (show (2:ℕ)≤3 by decide)
      rwa [Real.sq_sqrt (zero_le_one.trans hn)] at H
  refine ⟨hB,hA,?_⟩
  have H := (paperZ_div_sqrt_log_tendsto hμ).mul hA
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [hL.eventually_ge_atTop 1] with N hn
  have hL₀ : 0<L N := zero_lt_one.trans_le hn
  have e : (Real.sqrt (L N))^3=L N*Real.sqrt (L N) := by
    rw [pow_succ,Real.sq_sqrt hL₀.le]
  change paperZ μ N/Real.sqrt (L N)*((Real.sqrt (L N))^3/W N)=paperZ μ N*L N/W N
  rw [e,← mul_div_assoc]
  field_simp [(Real.sqrt_pos.2 hL₀).ne']
  <;> ring

#print axioms R44_gaussian_logarithmic_scales
end StrongMaximalEndpoint
