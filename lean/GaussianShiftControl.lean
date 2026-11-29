import PaperThresholdCDF

namespace StrongMaximalEndpoint
open MeasureTheory Set
open scoped Interval

theorem paper_pdf_integrable : Integrable paperNormalPdf := by
  have h : Integrable edgeG := ProbabilityTheory.integrable_gaussianPDFReal _ _
  exact h.congr (Filter.Eventually.of_forall edgeG_eq_paperNormalPdf)

theorem paper_pdf_nonneg (x : ℝ) : 0 ≤ paperNormalPdf x := by
  unfold paperNormalPdf millsDensity
  positivity

theorem paper_tail_sub_interval (z x : ℝ) :
    paperNormalTail x-paperNormalTail z = -(∫ u in z..x, paperNormalPdf u) := by
  have he (v : ℝ) : (∫ u in Ioi v, paperNormalPdf u) = paperNormalTail v := by
    unfold paperNormalPdf paperNormalTail millsTail
    rw [integral_div]
  have h := intervalIntegral.integral_interval_add_Ioi
    (paper_pdf_integrable.integrableOn (s := Ioi z)) (paper_pdf_integrable.integrableOn (s := Ioi x))
  rw [he, he] at h
  linarith

theorem paper_pdf_ratio_exp (z u : ℝ) :
    paperNormalPdf u = paperNormalPdf z*Real.exp ((z^2-u^2)/2) := by
  unfold paperNormalPdf millsDensity
  rw [div_mul_eq_mul_div₀, ← Real.exp_add]
  congr 2
  ring

private theorem abs_exp_sub_one_le_window {ε y : ℝ} (h : |y|≤ε) :
    |Real.exp y-1|≤Real.exp ε-1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · have hy := Real.add_one_le_exp y
    have he := Real.add_one_le_exp ε
    linarith
  · linarith [Real.exp_le_exp.mpr hu]

theorem paper_tail_shift_error (z x : ℝ) (hz : 0≤z) (hx : 0≤x) :
    |paperNormalTail x-paperNormalTail z+(x-z)*paperNormalPdf z| ≤
    |x-z| *paperNormalPdf z*(Real.exp (|x^2-z^2|/2)-1) := by
  let e := |x^2-z^2|/2
  have h (u : ℝ) (hu : u ∈ uIoc z x) :
      ‖paperNormalPdf u-paperNormalPdf z‖ ≤ paperNormalPdf z*(Real.exp e-1) := by
    have hu' : u ∈ uIcc z x := uIoc_subset_uIcc hu
    have hsq : |z^2-u^2| ≤ |x^2-z^2| := by
      rcases le_total z x with hzx|hxz
      · rw [uIcc_of_le hzx] at hu'
        have hs1 : z^2≤u^2 := pow_le_pow_left₀ hz hu'.1 _
        have hs2 : u^2≤x^2 := pow_le_pow_left₀ (hz.trans hu'.1) hu'.2 _
        rw [abs_of_nonpos (sub_nonpos.mpr hs1), abs_of_nonneg (sub_nonneg.mpr (hs1.trans hs2))]
        linarith
      · rw [uIcc_of_ge hxz] at hu'
        have hs1 : x^2≤u^2 := pow_le_pow_left₀ hx hu'.1 _
        have hs2 : u^2≤z^2 := pow_le_pow_left₀ (hx.trans hu'.1) hu'.2 _
        rw [abs_of_nonneg (sub_nonneg.mpr hs2), abs_of_nonpos (sub_nonpos.mpr (hs1.trans hs2))]
        linarith
    have he : |(z^2-u^2)/2| ≤ e := by
      unfold e
      rw [abs_div, abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
      exact div_le_div_of_nonneg_right hsq (by norm_num)
    rw [paper_pdf_ratio_exp z u, ← mul_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (paper_pdf_nonneg z)]
    exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_window he) (paper_pdf_nonneg z)
  have hi : IntervalIntegrable paperNormalPdf volume z x := paper_pdf_integrable.intervalIntegrable
  have H := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [intervalIntegral.integral_sub hi (intervalIntegrable_const), intervalIntegral.integral_const,
    smul_eq_mul, Real.norm_eq_abs] at H
  rw [paper_tail_sub_interval, show -(∫ u in z..x, paperNormalPdf u)+(x-z)*paperNormalPdf z =
    -((∫ u in z..x, paperNormalPdf u)-(x-z)*paperNormalPdf z) by ring, abs_neg]
  exact H.trans_eq (by unfold e; ring)

#print axioms paper_tail_shift_error
end StrongMaximalEndpoint
