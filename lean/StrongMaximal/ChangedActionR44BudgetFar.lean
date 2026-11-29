import StrongMaximal.ChangedActionR44BudgetGammaScalar
import StrongMaximal.ChangedActionR44HistoryLinearity
import StrongMaximal.ChangedActionR44AdaptiveChernoff

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option maxHeartbeats 6200000 in
/-- Actual budget absorption for *all* predictable histories, without
independence of controlled increments or pointwise double spending. -/
theorem R44_far_tail_actual_budget (μ y η : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (m : ℕ) (hm : 0 < m) (hStep : 32/((m+1:ℕ):ℝ)+η ≤ 1/2)
    (h : ℝ→ℝ) (hMeas : Measurable h)
    (P : List PredictableRankAction) (hP : P.length=m+1) :
    historyFeedbackValue ((Ioi y).indicator (fun x => ENNReal.ofReal (h x))) P 0 (fun _ => (0,0)) ≤
      expBudget (profileModular (m+1) h)+
      ENNReal.ofReal (Real.exp (-η*y+((m+1:ℕ):ℝ)*
        (μ*(32/((m+1:ℕ):ℝ)+η)+18*(32/((m+1:ℕ):ℝ)+η)^2))) := by
  let θ : ℝ := 32/((m+1:ℕ):ℝ)
  let large := Ioi y ∩ {x : ℝ | Real.exp (θ*x)≤h x}
  let odd := fun x : ℝ => ENNReal.ofReal (h x)
  let A := large.indicator odd
  let B := (Ioi y).indicator (fun x => ENNReal.ofReal (Real.exp (θ*x)))
  have hLarge : MeasurableSet large :=
    measurableSet_Ioi.inter (measurableSet_le (by fun_prop) hMeas)
  have hA : Measurable A := (ENNReal.measurable_ofReal.comp hMeas).indicator hLarge
  have hSplit (x : ℝ) : (Ioi y).indicator odd x≤A x+B x := by
    by_cases hy' : x∈Ioi y
    · rw [indicator_of_mem hy']
      by_cases hL : x∈large
      · exact (show A x=odd x from indicator_of_mem hL _).symm.le.trans le_self_add
      · have hh : h x<Real.exp (θ*x) := lt_of_not_ge (fun hc => hL ⟨hy',hc⟩)
        unfold B
        rw [indicator_of_mem hy']
        exact (ENNReal.ofReal_le_ofReal hh.le).trans le_add_self
    · rw [indicator_of_notMem hy']
      exact bot_le
  have hAbsorb : historyFeedbackValue A P 0 (fun _ => (0,0))≤expBudget (profileModular (m+1) h) := by
    refine (historyFeedbackValue_le_gamma hA m P hP).trans ?_
    unfold gammaMeasure expBudget
    rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold gammaPDF; fun_prop) hA,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
    rw [← lintegral_indicator measurableSet_Ici]
    apply lintegral_mono
    intro x
    change (2:ℝ≥0∞)^(m+1)*(gammaPDF ((m:ℝ)+1) 1 x*A x)≤_
    by_cases hx : x∈large
    · have hx₀ : 0≤x := hy.trans (show y<x from hx.1).le
      rw [indicator_of_mem (show x∈Ici (0:ℝ) from hx₀)]
      unfold A odd
      rw [indicator_of_mem hx,gammaPDF_eq_real_continuous hm,
        ← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ)),
        ← ENNReal.ofReal_mul (positiveGammaDensity_nonneg m x),← ENNReal.ofReal_mul (by positivity)]
      unfold profileModular
      have hh : Real.exp (32*x/((m+1:ℕ):ℝ))≤h x := by
        have H : Real.exp (θ*x)≤h x := hx.2
        unfold θ at H
        convert H using 2
        ring
      have hh₀ : 0≤h x := (Real.exp_pos _).le.trans hh
      rw [abs_of_nonneg hh₀,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using R44_large_profile_gamma_weight m hm x (h x) hx₀ hh)
    · unfold A
      rw [indicator_of_notMem hx,mul_zero,mul_zero]
      exact bot_le
  have hB := R44_history_exp_tail μ θ η y hμ (by unfold θ; positivity) hη hStep P
  rw [hP] at hB
  have H := R44_history_value_mono hSplit P 0 (fun _ => (0,0))
  refine H.trans ?_
  rw [R44_history_value_add hA]
  exact add_le_add hAbsorb hB

#print axioms R44_far_tail_actual_budget
end StrongMaximalEndpoint
