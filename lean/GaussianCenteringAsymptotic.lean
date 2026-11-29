import GaussianCenteringLogBounds

namespace StrongMaximalEndpoint
open Filter
open scoped Topology
set_option maxHeartbeats 1700000

theorem paperZ_sq_div_log_tendsto {μ : ℝ} (hμ : 0<μ) :
    Tendsto (fun n : ℕ => (paperZ μ n)^2/Real.log (n:ℝ)) atTop (𝓝 1) := by
  let L (n : ℕ) := Real.log (n:ℝ)
  let d := paperCenterOffset μ
  let W (n : ℕ) := 1+L n+d
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hW : Tendsto W atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [hL.eventually_ge_atTop (t-1-d)] with n hn
    unfold W
    linarith only [hn]
  have hLL : Tendsto (fun n => Real.log (W n)/L n) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-(1+d)) 1 one_ne_zero).comp hW
    apply H.congr
    intro n
    simp only [Function.comp_apply,pow_one,one_mul]
    congr 1
    unfold W
    ring
  have hD : Tendsto (fun n => d/L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hi : Tendsto (fun n => (L n+d)/L n) atTop (𝓝 1) := by
    have H := hD.const_add (1:ℝ)
    rw [add_zero] at H
    refine H.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hlo : Tendsto (fun n => (L n+d-2*Real.log (W n))/L n) atTop (𝓝 1) := by
    have hh := hi.sub (hLL.const_mul (2:ℝ))
    rw [mul_zero,sub_zero] at hh
    apply hh.congr
    intro n
    simp only [sub_div,mul_div_assoc]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hi
  · filter_upwards [(paperZ_tendsto hμ).eventually_ge_atTop 1,hL.eventually_gt_atTop 0,
      eventually_gt_atTop (0:ℕ)] with n hz hLn hn
    exact (div_le_div_iff_of_pos_right hLn).2 (paper_z_log_bounds hμ hn hz).1
  · filter_upwards [(paperZ_tendsto hμ).eventually_ge_atTop 1,hL.eventually_gt_atTop 0,
      eventually_gt_atTop (0:ℕ)] with n hz hLn hn
    exact (div_le_div_iff_of_pos_right hLn).2 (paper_z_log_bounds hμ hn hz).2

theorem paperZ_div_sqrt_log_tendsto {μ : ℝ} (hμ : 0<μ) :
    Tendsto (fun n : ℕ => paperZ μ n/Real.sqrt (Real.log (n:ℝ))) atTop (𝓝 1) := by
  have H := Real.continuous_sqrt.continuousAt.tendsto.comp (paperZ_sq_div_log_tendsto hμ)
  rw [Real.sqrt_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨hz,_⟩ := paperZ_spec hμ hn
  simp only [Function.comp_apply,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hz.le]

/-- Exact density scale used in the Edgeworth normalization in the paper. -/
theorem paperNormalPdf_at_centering_scale {μ : ℝ} (hμ : 0<μ) :
    Tendsto (fun n : ℕ => (paperNormalPdf (paperZ μ n)/Real.sqrt (μ*(n:ℝ))) /
      (Real.log (n:ℝ)/(n:ℝ))) atTop (𝓝 1) := by
  have H := (paperZ_pdf_relative hμ).mul (paperZ_sq_div_log_tendsto hμ)
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnR1 : 1<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨hz,_⟩ := paperZ_spec hμ (show 0<n by omega)
  have hL := Real.log_pos hnR1
  have ha : 0<Real.sqrt (μ/(n:ℝ)) := Real.sqrt_pos.2 (div_pos hμ hnR)
  have hS : Real.sqrt (μ*(n:ℝ))=Real.sqrt (μ/(n:ℝ))*(n:ℝ) := by
    calc
      _ = Real.sqrt ((μ/(n:ℝ))*(n:ℝ)^2) := by
        congr 1
        field_simp [hnR.ne']
        <;> ring
      _ = _ := by
        rw [Real.sqrt_mul (div_nonneg hμ.le hnR.le),Real.sqrt_sq hnR.le]
  rw [hS]
  field_simp [ha.ne',hz.ne',hL.ne',hnR.ne'] <;> ring

#print axioms paperZ_sq_div_log_tendsto
#print axioms paperZ_div_sqrt_log_tendsto
#print axioms paperNormalPdf_at_centering_scale
end StrongMaximalEndpoint
