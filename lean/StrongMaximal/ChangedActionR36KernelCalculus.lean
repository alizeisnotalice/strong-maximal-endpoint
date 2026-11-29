import StrongMaximal.ChangedActionR40FixedInterface
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable def R36_exponentialBackward (F : ℝ→ℝ) (x : ℝ) : ℝ :=
  Real.exp (-x)*(∫ u in Iic x,Real.exp u*F u)

theorem R36_backward_hasDerivAt (F : ℝ→ℝ) (hF : Continuous F)
    (hI : ∀ x, IntegrableOn (fun u : ℝ => Real.exp u*F u) (Iic x)) (x : ℝ) :
    HasDerivAt (R36_exponentialBackward F) (F x-R36_exponentialBackward F x) x := by
  let G := fun u => Real.exp u*F u
  let A := fun v => ∫ u in Iic v,G u
  have hG : Continuous G := Real.continuous_exp.mul hF
  have eh (v : ℝ) : A v=A 0+∫ u in (0:ℝ)..v,G u := by
    have H := intervalIntegral.integral_Iic_sub_Iic (hI 0) (hI v)
    change A v-A 0=(∫ u in (0:ℝ)..v,G u) at H
    linarith
  have hA : HasDerivAt A (G x) x := by
    have H := (intervalIntegral.integral_hasDerivAt_right
      (hG.intervalIntegrable (0:ℝ) x) hG.stronglyMeasurable.stronglyMeasurableAtFilter
      hG.continuousAt).const_add (A 0)
    convert H using 1
    funext v
    exact eh v
  have he := (((hasDerivAt_id x).neg).exp).mul hA
  convert he using 1
  · rfl
  · change F x-Real.exp (-x)*A x=Real.exp (-x)*(-1)*A x+Real.exp (-x)*(Real.exp x*F x)
    have e : Real.exp (-x)*Real.exp x=1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    have E := congrArg (fun z : ℝ => z*F x) e
    nlinarith only [E]

noncomputable def R36_parametricKernel (F : ℝ→ℝ) (r c : ℝ) : ℝ :=
  (1-actionP c)*R36_exponentialBackward F r+
    actionP c*R36_exponentialBackward F (r-c)

theorem R36_parametricKernel_hasDerivAt (F : ℝ→ℝ) (hF : Continuous F)
    (hI : ∀ x, IntegrableOn (fun u : ℝ => Real.exp u*F u) (Iic x)) (r c : ℝ) :
    HasDerivAt (R36_parametricKernel F r)
      (actionP c*(R36_parametricKernel F r c-F (r-c))) c := by
  have hp := R41_actionP_deriv_action c
  have h₁ := (hp.const_sub 1).mul_const (R36_exponentialBackward F r)
  have h₂ := (R36_backward_hasDerivAt F hF hI (r-c)).comp c ((hasDerivAt_id c).const_sub r)
  have h := h₁.add (hp.mul h₂)
  convert h using 1
  · rfl
  · simp only [Function.comp_def,id_eq,Pi.mul_apply]
    unfold R36_parametricKernel
    ring

/-- Exact curvature in the action parameter. The calendar-layer source
does not appear here, only the actual predecessor payoff. -/
theorem R36_parametricKernel_second_action (F : ℝ→ℝ) (hF : Continuous F)
    (hI : ∀ x, IntegrableOn (fun u : ℝ => Real.exp u*F u) (Iic x))
    (r c D : ℝ) (hD : HasDerivAt F D (r-c)) :
    HasDerivAt (deriv (R36_parametricKernel F r))
      (actionP c*((2*actionP c-1)*(R36_parametricKernel F r c-F (r-c))+D)) c := by
  have he : deriv (R36_parametricKernel F r) =
      fun c => actionP c*(R36_parametricKernel F r c-F (r-c)) :=
    funext (fun u => (R36_parametricKernel_hasDerivAt F hF hI r u).deriv)
  rw [he]
  have H := (R41_actionP_deriv_action c).mul
    ((R36_parametricKernel_hasDerivAt F hF hI r c).sub (hD.comp c ((hasDerivAt_id c).const_sub r)))
  convert H using 1
  · rfl
  · simp only [Function.comp_def,id_eq,Pi.sub_apply]
    ring

#print axioms R36_backward_hasDerivAt
#print axioms R36_parametricKernel_hasDerivAt
#print axioms R36_parametricKernel_second_action
end StrongMaximalEndpoint
