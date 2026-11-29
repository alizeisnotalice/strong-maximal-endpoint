import StrongMaximal.ChangedActionActualWeighted
import StrongMaximal.ChangedActionEnvelope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open scoped ENNReal
namespace StrongMaximalEndpoint

noncomputable def changedActionDecay (z : ℝ) : ℝ :=
  if 0 ≤ z then Real.exp (-(1/4:ℝ)*z) else 0

private theorem decay_integrable : Integrable changedActionDecay := by
  have h : IntegrableOn (fun z : ℝ => Real.exp (-(1/4:ℝ)*z)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
      (integrableOn_exp_mul_Ioi (a:= -(1/4:ℝ)) (by norm_num) 0)
  change Integrable ((Ici (0:ℝ)).indicator (fun z => Real.exp (-(1/4:ℝ)*z)))
  exact h.integrable_indicator measurableSet_Ici

private theorem decay_integral : (∫ z, changedActionDecay z) = 4 := by
  have h : changedActionDecay = (Ici (0:ℝ)).indicator (fun z => Real.exp (-(1/4:ℝ)*z)) := by
    funext z
    rfl
  rw [h,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (a:= -(1/4:ℝ)) (by norm_num)]
  norm_num

private theorem exp_cancel_le {θ z : ℝ} (hθ : θ ≤ 1/12) (hz : 0 ≤ z) :
    Real.exp ((1/4:ℝ)*z)*Real.exp (-(1-θ)*z) ≤ Real.exp (-(1/4:ℝ)*z) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hz (show 0 ≤ 1/12-θ by linarith)])

theorem tiltedIncrement_expGrowth_integrable
    (a θ A : ℝ) (ha : 0 ≤ a) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) (hA : 0 ≤ A)
    (V : ℝ → ℝ) (hV : Measurable V)
    (hg : ∀ z ≥ 0, |V z| ≤ A*Real.exp ((1/4:ℝ)*z)) :
    Integrable V (tiltedIncrement a θ) := by
  let f := tiltedActionDensityFormula (1-θ) a
  have hθ1 : θ < 1 := by linarith
  have hf0 (z : ℝ) : 0 ≤ f z :=
    tiltedActionDensityFormula_nonneg (1-θ) a z (by linarith)
  have hfm : Measurable f := tiltedActionDensityFormula_measurable (1-θ) a
  rw [tiltedIncrement_with_actionDensity a θ ha hθ1]
  apply (integrable_withDensity_iff_integrable_smul' (μ:=volume)
    (ENNReal.measurable_ofReal.comp hfm)
    (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)).2
  have he : (fun z => (ENNReal.ofReal (f z)).toReal • V z) = (fun z => f z*V z) := by
    funext z
    change (ENNReal.ofReal (f z)).toReal * V z = _
    rw [ENNReal.toReal_ofReal (hf0 z)]
  change Integrable (fun z => (ENNReal.ofReal (f z)).toReal • V z)
  rw [he]
  refine (decay_integrable.const_mul (2*A)).mono' (hfm.mul hV).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf0 z)]
  by_cases hz : 0 ≤ z
  · have hf := tiltedActionDensityFormula_le_envelope θ a z hθ0 hθ
    rw [ite_eq_left hz] at hf
    change f z ≤ _ at hf
    rw [changedActionDecay,ite_eq_left hz]
    apply (mul_le_mul hf (hg z hz) (abs_nonneg _) (by positivity)).trans
    have he' : Real.exp (-(11/12:ℝ)*z)*Real.exp ((1/4:ℝ)*z) ≤ Real.exp (-(1/4:ℝ)*z) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    calc
      2*Real.exp (-(11/12:ℝ)*z) * (A*Real.exp ((1/4:ℝ)*z)) =
          (2*A)*(Real.exp (-(11/12:ℝ)*z)*Real.exp ((1/4:ℝ)*z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he' (by positivity)
  · simp [f,tiltedActionDensityFormula,changedActionDecay,hz]

/-- Explicit uniform control of a signed observable under a change in the
actual tilted transition law. Its factor does not grow with time or dimension. -/
theorem changedAction_actual_expGrowth_le
    (a c θ A : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hA : 0 ≤ A) (V : ℝ → ℝ) (hV : Measurable V)
    (hg : ∀ z ≥ 0, |V z| ≤ A*Real.exp ((1/4:ℝ)*z)) :
    |(∫ z, V z ∂tiltedIncrement c θ) - ∫ z, V z ∂tiltedIncrement a θ| ≤
      9*A*|c-a| := by
  let E := fun z : ℝ => if 0 ≤ z then |V z| * Real.exp (-(1-θ)*z) else 0
  have hE0 (z : ℝ) : 0 ≤ E z := by unfold E; split_ifs <;> positivity
  have hpoint (z : ℝ) : E z ≤ A*changedActionDecay z := by
    by_cases hz : 0 ≤ z
    · simp only [E,changedActionDecay,ite_eq_left hz]
      calc
        _ ≤ A*Real.exp ((1/4:ℝ)*z)*Real.exp (-(1-θ)*z) :=
          mul_le_mul_of_nonneg_right (hg z hz) (Real.exp_nonneg _)
        _ = A*(Real.exp ((1/4:ℝ)*z)*Real.exp (-(1-θ)*z)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_cancel_le hθ hz) hA
    · simp [E,changedActionDecay,hz]
  have hEm : Measurable E := by
    unfold E
    exact Measurable.ite measurableSet_Ici
      ((continuous_abs.measurable.comp hV).mul (by fun_prop)) measurable_const
  have hI : Integrable E := (decay_integrable.const_mul A).mono' hEm.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hE0 z)]; exact hpoint z)
  have hint : (∫ z, E z) ≤ 4*A := by
    refine (integral_mono hI (decay_integrable.const_mul A) hpoint).trans_eq ?_
    rw [integral_const_mul,decay_integral,mul_comm]
  have hint0 : 0 ≤ ∫ z, E z := integral_nonneg hE0
  have hB : ∀ z ∈ Ico (min a c) (max a c), |V z| * Real.exp (-(1-θ)*z) ≤ A := by
    intro z hz
    have hz0 : 0 ≤ z := (le_min ha hc).trans hz.1
    have h1 : changedActionDecay z ≤ 1 := by
      rw [changedActionDecay,ite_eq_left hz0]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hh := (hpoint z).trans (by simpa using mul_le_mul_of_nonneg_left h1 hA)
    simpa only [E,ite_eq_left hz0] using hh
  have haI := tiltedIncrement_expGrowth_integrable a θ A ha hθ0 hθ hA V hV hg
  have hcI := tiltedIncrement_expGrowth_integrable c θ A hc hθ0 hθ hA V hV hg
  refine (changedAction_actual_weighted_expectation_le a c θ A ha hc (by linarith)
    V hV haI hcI hI hB).trans ?_
  have hr : 0 ≤ 1-θ := by linarith
  have hr1 : 1-θ ≤ 1 := by linarith
  have hrs : (1-θ)^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hr1 hr]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right hrs hint0
  have h2 := mul_le_mul_of_nonneg_right hr1 hA
  linarith [hint,h1,h2]

#print axioms tiltedIncrement_expGrowth_integrable
#print axioms changedAction_actual_expGrowth_le
end StrongMaximalEndpoint
