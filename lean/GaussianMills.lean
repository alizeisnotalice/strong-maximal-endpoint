import Mathlib

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

noncomputable def millsDensity (x : ℝ) : ℝ := Real.exp (-(x^2/2))
noncomputable def millsTail (z : ℝ) : ℝ := ∫ x in Ioi z, millsDensity x

private theorem millsDensity_deriv (x : ℝ) :
    HasDerivAt millsDensity (-x*millsDensity x) x := by
  have h := (((hasDerivAt_id x).pow 2).div_const 2).neg.exp
  convert h using 1
  · rfl
  · simp [millsDensity]
    ring

private theorem mills_density_quot_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => millsDensity y/y) (-(millsDensity x+millsDensity x/x^2)) x := by
  have h := (millsDensity_deriv x).div (hasDerivAt_id x) hx.ne'
  convert h using 1
  · rfl
  · simp only [id_eq]
    field_simp [hx.ne']
    ring

private theorem mills_density_quot_tendsto :
    Tendsto (fun x : ℝ => millsDensity x/x) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_nonneg (Real.exp_pos _).le hx.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have h : millsDensity x≤1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    rw [←one_div]
    exact (div_le_div_iff_of_pos_right hx).2 h

/-- Sharp classical Mills pair for the (not yet normalized) Gaussian.
The normalization factor can be multiplied in without altering either bound. -/
theorem sharp_mills_bounds {z : ℝ} (hz : 0<z) :
    z*millsDensity z/(1+z^2) ≤ millsTail z ∧ millsTail z ≤ millsDensity z/z := by
  have hi : IntegrableOn millsDensity (Ioi z) volume := by
    apply Integrable.integrableOn
    have he : millsDensity = fun x => Real.exp (-(1/2:ℝ)*x^2) := by
      funext x
      unfold millsDensity
      congr 1
      ring
    rw [he]
    exact integrable_exp_neg_mul_sq (by norm_num)
  have hr : IntegrableOn (fun x => millsDensity x/x^2) (Ioi z) volume := by
    apply (hi.const_mul (1/z^2)).mono'
    · have hm : Measurable millsDensity := Real.measurable_exp.comp (by fun_prop)
      exact (hm.div ((continuous_pow 2).measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioi (a := z))] with x hx
      have hx0 : 0<x := hz.trans hx
      have hnum : 0 ≤ millsDensity x/x^2 := div_nonneg (Real.exp_nonneg _) (sq_nonneg x)
      rw [Real.norm_of_nonneg hnum]
      calc
        _ ≤ millsDensity x/z^2 := div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
          (pow_le_pow_left₀ hz.le hx.le 2)
        _ = _ := by ring
  have hF := integral_Ioi_of_hasDerivAt_of_nonpos'
    (g := fun x => millsDensity x/x)
    (g' := fun x => -(millsDensity x+millsDensity x/x^2))
    (a := z)
    (fun x hx => mills_density_quot_deriv (hz.trans_le hx))
    (fun x hx => neg_nonpos.2 (add_nonneg (Real.exp_nonneg _)
      (div_nonneg (Real.exp_nonneg _) (sq_nonneg _))))
    mills_density_quot_tendsto
  have he : (∫ x in Ioi z, -(millsDensity x + millsDensity x/x^2)) =
      -(millsTail z+∫ x in Ioi z, millsDensity x/x^2) := by
    unfold millsTail
    rw [integral_neg,integral_add hi hr]
  rw [he,zero_sub] at hF
  have hF' : millsTail z+(∫ x in Ioi z, millsDensity x/x^2) = millsDensity z/z := by
    exact neg_injective hF
  have hp : 0 ≤ ∫ x in Ioi z, millsDensity x / x^2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ =>
      div_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  constructor
  · have hb : (∫ x in Ioi z, millsDensity x/x^2) ≤ (1/z^2)*millsTail z := by
      unfold millsTail
      rw [←integral_const_mul]
      apply integral_mono_ae hr (hi.const_mul _)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioi (a := z))] with x hx
      have hx0 : 0<x := hz.trans hx
      change millsDensity x/x^2≤(1/z^2)*millsDensity x
      calc
        _ ≤ millsDensity x/z^2 := div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
          (pow_le_pow_left₀ hz.le hx.le 2)
        _ = _ := by ring
    have hh : z*millsDensity z/(1+z^2) = (millsDensity z/z)/(1+1/z^2) := by
      field_simp [hz.ne',show 1+z^2≠0 by positivity,show 1+1/z^2≠0 by positivity]
      ring
    rw [hh]
    apply (div_le_iff₀ (by positivity : 0<1+1/z^2)).2
    rw [←hF']
    nlinarith only [hb]
  · rw [←hF']
    linarith only [hp]

#print axioms sharp_mills_bounds
end StrongMaximalEndpoint
