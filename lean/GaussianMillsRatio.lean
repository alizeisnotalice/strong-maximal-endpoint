import GaussianMills

namespace StrongMaximalEndpoint
open Filter
open scoped Topology
set_option maxHeartbeats 1200000

theorem millsDensity_pos (x : ℝ) : 0 < millsDensity x := Real.exp_pos _

theorem stdMills_ratio_bounds {z : ℝ} (hz : 0 < z) :
    z^2/(1+z^2) ≤ z*millsTail z/millsDensity z ∧
      z*millsTail z/millsDensity z ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := sharp_mills_bounds hz
  have hd : 0 < millsDensity z := millsDensity_pos z
  constructor
  · apply (le_div_iff₀ hd).2
    calc
      _ = z*(z*millsDensity z/(1+z^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hz.le
  · apply (div_le_iff₀ hd).2
    calc
      _ ≤ z*(millsDensity z/z) := mul_le_mul_of_nonneg_left hhi hz.le
      _ = _ := by field_simp [hz.ne']

/-- Sharp Mills ratio at infinity follows from the two quantitative bounds. -/
theorem stdMills_ratio_tendsto :
    Tendsto (fun z : ℝ => z*millsTail z/millsDensity z) atTop (𝓝 1) := by
  have hi : Tendsto (fun z : ℝ => 1/z^2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero : Tendsto (Inv.inv : ℝ→ℝ) atTop (𝓝 0)).pow 2
    simpa only [zero_pow (by omega : (2:ℕ)≠0),one_div,inv_pow] using h
  have hh : Tendsto (fun z : ℝ => (1+1/z^2)⁻¹) atTop (𝓝 1) := by
    have H := (hi.const_add (1:ℝ)).inv₀ (by norm_num : (1:ℝ)+0≠0)
    simpa using H
  have hlo : Tendsto (fun z : ℝ => z^2/(1+z^2)) atTop (𝓝 1) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    field_simp [hz.ne',show 1+z^2≠0 by positivity,show 1+1/z^2≠0 by positivity]
    <;> ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz using (stdMills_ratio_bounds hz).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz using (stdMills_ratio_bounds hz).2

noncomputable def paperNormalPdf (z : ℝ) : ℝ := millsDensity z/Real.sqrt (2*Real.pi)
noncomputable def paperNormalTail (z : ℝ) : ℝ := millsTail z/Real.sqrt (2*Real.pi)

theorem paperNormal_mills_tendsto :
    Tendsto (fun z : ℝ => z*paperNormalTail z/paperNormalPdf z) atTop (𝓝 1) := by
  apply stdMills_ratio_tendsto.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  unfold paperNormalTail paperNormalPdf
  field_simp [show Real.sqrt (2*Real.pi)≠0 by positivity, (millsDensity_pos z).ne'] <;> ring

#print axioms stdMills_ratio_bounds
#print axioms stdMills_ratio_tendsto
#print axioms paperNormal_mills_tendsto
end StrongMaximalEndpoint
