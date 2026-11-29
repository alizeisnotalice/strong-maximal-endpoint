import StrongMaximal.ChangedActionDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory
namespace StrongMaximalEndpoint

theorem tiltedActionDensityFormula_measurable (r c : ℝ) :
    Measurable (tiltedActionDensityFormula r c) := by
  unfold tiltedActionDensityFormula
  exact Measurable.ite measurableSet_Ici
    ((measurable_const.mul (measurable_const.add
      (Measurable.ite (measurableSet_Ici (a:=c)) measurable_const measurable_const))).mul
      (by fun_prop)) measurable_const

/-- Integrates the moving-threshold estimate against a nonnegative weight.
Only a local sup bound on the interval between the two actions is needed. -/
theorem changedAction_formula_weighted_tv (r a c B : ℝ) (W : ℝ → ℝ)
    (hr : 0 ≤ r) (hW : Measurable W) (hW0 : ∀ z, 0 ≤ W z)
    (hE : Integrable (fun z => if 0 ≤ z then W z*Real.exp (-r*z) else 0))
    (hB : ∀ z ∈ Ico (min a c) (max a c), W z*Real.exp (-r*z) ≤ B) :
    (∫ z, W z*|tiltedActionDensityFormula r c z-tiltedActionDensityFormula r a z|) ≤
      (2*r^2*(∫ z, if 0 ≤ z then W z*Real.exp (-r*z) else 0)+r*B)*|c-a| := by
  let S := Ico (min a c) (max a c)
  let E := fun z : ℝ => if 0 ≤ z then W z*Real.exp (-r*z) else 0
  let K := 2*r^2*|c-a|
  let I := S.indicator (fun _ : ℝ => r*B)
  let F := fun z => W z*|tiltedActionDensityFormula r c z-tiltedActionDensityFormula r a z|
  have hI : Integrable I := (integrableOn_const (μ:=volume) (s:=S) (C:=r*B)
    (by unfold S; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ico
  have hg : Integrable (fun z => K*E z+I z) := (hE.const_mul K).add hI
  have hpoint (z : ℝ) : F z ≤ K*E z+I z := by
    have hf := mul_le_mul_of_nonneg_left (tiltedActionDensityFormula_change_le r a c z hr) (hW0 z)
    by_cases hz : 0 ≤ z
    · by_cases hS : z ∈ S
      · have hS' : min a c ≤ z ∧ z < max a c := hS
        rw [ite_eq_left hz,ite_eq_left hS'] at hf
        have hmul := mul_le_mul_of_nonneg_left (hB z hS) hr
        unfold F E I K
        rw [ite_eq_left hz,indicator_of_mem hS]
        nlinarith only [hf,hmul]
      · have hS' : ¬(min a c ≤ z ∧ z < max a c) := hS
        rw [ite_eq_left hz,ite_eq_right hS',add_zero] at hf
        unfold F E I K
        rw [ite_eq_left hz,indicator_of_notMem hS,add_zero]
        convert hf using 1 <;> ring
    · unfold F at *
      rw [ite_eq_right hz,mul_zero] at hf
      unfold E I
      rw [ite_eq_right hz,mul_zero,zero_add]
      by_cases hS : z ∈ S
      · rw [indicator_of_mem hS]
        exact hf.trans (mul_nonneg hr ((mul_nonneg (hW0 z) (Real.exp_nonneg _)).trans (hB z hS)))
      · rwa [indicator_of_notMem hS]
  have hFm : Measurable F := hW.mul (continuous_abs.measurable.comp ((tiltedActionDensityFormula_measurable r c).sub
    (tiltedActionDensityFormula_measurable r a)))
  have hFi : Integrable F := hg.mono' hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (mul_nonneg (hW0 z) (abs_nonneg _))]
    exact hpoint z)
  calc
    _ ≤ ∫ z, K*E z+I z := integral_mono hFi hg hpoint
    _ = _ := by
      rw [integral_add (hE.const_mul K) hI,integral_const_mul]
      have hti : (∫ z, I z) = r*B*(max a c-min a c) := by
        unfold I S
        rw [integral_indicator_const _ measurableSet_Ico,
          Real.volume_real_Ico_of_le (le_trans (min_le_left a c) (le_max_left a c)), smul_eq_mul]
        ring
      rw [hti]
      have hwid : max a c-min a c = |c-a| := by
        rcases le_total a c with h | h
        · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
        · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      rw [hwid]
      unfold K
      ring

#print axioms changedAction_formula_weighted_tv
end StrongMaximalEndpoint
