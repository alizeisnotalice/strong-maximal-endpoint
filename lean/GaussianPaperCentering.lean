import GaussianMillsRoot

namespace StrongMaximalEndpoint
open Filter
open scoped Topology
set_option maxHeartbeats 1300000

noncomputable def paperZ (μ : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < Real.sqrt (μ/(n:ℝ)) then
    Classical.choose (paperNormalRoot_existsUnique h).exists
  else 0

theorem paperZ_spec {μ : ℝ} (hμ : 0<μ) {n : ℕ} (hn : 0<n) :
    0 < paperZ μ n ∧ paperNormalTail (paperZ μ n)=Real.sqrt (μ/(n:ℝ))*paperZ μ n := by
  have ha : 0 < Real.sqrt (μ/(n:ℝ)) :=
    Real.sqrt_pos.2 (div_pos hμ (by exact_mod_cast hn))
  unfold paperZ
  rw [dif_pos ha]
  exact Classical.choose_spec (paperNormalRoot_existsUnique ha).exists

theorem paperZ_tendsto {μ : ℝ} (hμ : 0<μ) :
    Tendsto (paperZ μ) atTop atTop := by
  let a (n : ℕ) := Real.sqrt (μ/(n:ℝ))
  have ha : Tendsto a atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => μ/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [a,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hh
  apply tendsto_atTop.2
  intro B
  let b := max B 1
  have hB : B≤b := le_max_left _ _
  have hb1 : 1≤b := le_max_right _ _
  have hb : 0<b := zero_lt_one.trans_le hb1
  let er := paperNormalTail b/(b+1)
  have her : 0<er := div_pos (paperNormalTail_pos _) (by positivity)
  filter_upwards [ha.eventually_lt_const her, eventually_gt_atTop (0:ℕ)] with n hn hn0
  apply hB.trans
  by_contra! hlt
  obtain ⟨hz,hEq⟩ := paperZ_spec hμ hn0
  have hA : 0<a n := Real.sqrt_pos.2 (div_pos hμ (by exact_mod_cast hn0))
  have hZ : paperNormalTail b≤a n*paperZ μ n := by
    have hT := paperNormalTail_antitone hlt.le
    simpa only [hEq] using hT
  have hle : a n*paperZ μ n ≤ a n*(b+1) := by gcongr; linarith
  have hlt' : a n*(b+1)<paperNormalTail b := by
    apply (lt_div_iff₀ (by positivity : 0<b+1)).1
    exact hn
  exact (not_lt_of_ge (hZ.trans hle)) hlt'

/-- Sharp relative normalization at the implicit paper root. The later
estimate z_n² ∼ log n can be developed separately. -/
theorem paperZ_pdf_relative {μ : ℝ} (hμ : 0<μ) :
    Tendsto (fun n : ℕ => paperNormalPdf (paperZ μ n)/
      (Real.sqrt (μ/(n:ℝ))*(paperZ μ n)^2)) atTop (𝓝 1) := by
  have h := ((paperNormal_mills_tendsto.comp (paperZ_tendsto hμ)).inv₀
    (one_ne_zero : (1:ℝ)≠0))
  rw [inv_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨hz,hTail⟩ := paperZ_spec hμ hn
  have hpdf : 0 < paperNormalPdf (paperZ μ n) :=
    div_pos (millsDensity_pos _) (by positivity)
  simp only [Function.comp_apply,hTail,inv_div]
  rw [show paperZ μ n*(Real.sqrt (μ/(n:ℝ))*paperZ μ n) =
    Real.sqrt (μ/(n:ℝ))*(paperZ μ n)^2 by ring]

#print axioms paperZ_spec
#print axioms paperZ_tendsto
#print axioms paperZ_pdf_relative
end StrongMaximalEndpoint
