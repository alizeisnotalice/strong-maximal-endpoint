import StrongMaximal.ChangedActionR44BudgetFar
import StrongMaximal.ChangedActionR44BudgetNearMoment

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R44_history_value_mono_on_nonnegative {f g : ℝ→ℝ≥0∞}
    (H : ∀ x : ℝ, 0 ≤ x → f x ≤ g x)
    (P : List PredictableRankAction) (k : ℕ) (h : RankHistory)
    (hs : 0 ≤ historyLogSum k h) :
    historyFeedbackValue f P k h ≤ historyFeedbackValue g P k h := by
  induction P generalizing k h with
  | nil => exact H _ hs
  | cons act P ih =>
    simp only [historyFeedbackValue]
    apply lintegral_mono_ae
    filter_upwards [R43_rank_increment_nonneg_ae (act.allowed k h).1 (act.allowed k h).2] with z hz
    apply ih (k+1)
    rw [historyLogSum_new]
    exact add_nonneg hs hz

set_option maxHeartbeats 6700000 in
/-- Uniform finite-budget comparison to the true adaptive upper payoff.
The error separates the near window, the single modular budget tail
payment, and the all-history Chernoff term. -/
theorem R44_budget_to_actual_adaptive_payoff (μ s y η : ℝ) (hμ : μ=1+Real.exp (-μ))
    (hy : 0 ≤ y) (hη : 0 ≤ η) (m : ℕ) (hm : 3 ≤ m)
    (hStep : 32/((m+1:ℕ):ℝ)+η ≤ 1/2) (hWindow : (y-s)/((m+1:ℕ):ℝ) ≤ 1/2)
    (h : ℝ→ℝ) (hMono : Monotone h) (h₀ : ∀ t ≥ 0, 0 ≤ h t)
    (hSmall : expBudget (profileModular (m+1) h) ≤ ENNReal.ofReal (Real.exp (-s)))
    (P : List PredictableRankAction) (hP : P.length=m+1) :
    let N : ℕ := m+1
    let T := (N:ℝ)
    historyFeedbackValue (fun x => ENNReal.ofReal (h x)) P 0 (fun _ => (0,0)) ≤
      adaptiveU N s + ENNReal.ofReal (4/T^2*(4*T*Real.exp 18+2*(max (T*μ-s) 0)^2))+
      ENNReal.ofReal (Real.exp (-s))+
      ENNReal.ofReal (Real.exp (-η*y+T*(μ*(32/T+η)+18*(32/T+η)^2))) := by
  intro N T
  let W := fun x : ℝ => upperPayoffModel N (s-x)
  let E := fun x : ℝ => ENNReal.ofReal ((max (x-s) 0)^2)
  let A := fun x : ℝ => ENNReal.ofReal (4/T^2)*E x
  let F := (Ioi y).indicator (fun x => ENNReal.ofReal (h x))
  have hT : 0 < T := by unfold T N; positivity
  have hW : Measurable W := (measurable_upperPayoffModel N).comp (measurable_const.sub measurable_id)
  have hE : Measurable E := by unfold E; fun_prop
  have hA : Measurable A := measurable_const.mul hE
  have H (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal (h x)≤W x+A x+F x := by
    by_cases hyx : y<x
    · have he : F x=ENNReal.ofReal (h x) := indicator_of_mem hyx _
      rw [he]
      exact le_add_self
    · by_cases hxs : x<s
      · exact (upperPayoff_left_of_expBudget N h hMono h₀ hx hxs hSmall).trans
          ((show W x≤W x+A x from le_self_add).trans le_self_add)
      · have hsx : s≤x := le_of_not_gt hxs
        have hz : (x-s)/T≤1/2 :=
          (div_le_div_of_nonneg_right (sub_le_sub_right (le_of_not_gt hyx) s) hT.le).trans hWindow
        have J := upperPayoff_near_of_expBudget N (by unfold N; omega) hMono h₀ hx hsx hz hSmall
        have J' : ENNReal.ofReal (h x)≤W x+A x := by
          unfold W A E upperPayoffModel
          rw [if_neg (not_lt_of_ge (sub_nonpos.mpr hsx)),max_eq_left (sub_nonneg.mpr hsx),
            ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by
              have H : (s-x)/T≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsx) hT.le
              linarith only [H]) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          refine J.trans_eq ?_
          change 1+(x-s)/T+4*((x-s)/T)^2=1-(s-x)/T+(4/T^2)*(x-s)^2
          ring
        exact J'.trans le_self_add
  have K := R44_history_value_mono_on_nonnegative H P 0 (fun _ => (0,0)) (by simp [historyLogSum])
  refine K.trans ?_
  have hWA : Measurable (fun x => W x+A x) := hW.add hA
  rw [R44_history_value_add (g:=F) hWA,R44_history_value_add (g:=A) hW,
    R44_history_value_const_mul _ ENNReal.ofReal_ne_top]
  have hU : historyFeedbackValue W P 0 (fun _ => (0,0))≤adaptiveU N s := by
    unfold adaptiveU
    exact le_iSup_of_le P (le_iSup_of_le (show P.length=N from hP) le_rfl)
  have hB := R44_history_near_positive_square μ s hμ N (by unfold N; omega) P hP
  have hB' : ENNReal.ofReal (4/T^2)*historyFeedbackValue E P 0 (fun _ => (0,0)) ≤
      ENNReal.ofReal (4/T^2*(4*T*Real.exp 18+2*(max (T*μ-s) 0)^2)) := by
    have H := mul_le_mul' (le_rfl : ENNReal.ofReal (4/T^2)≤ENNReal.ofReal (4/T^2)) hB
    rwa [← ENNReal.ofReal_mul (by positivity)] at H
  have hF := R44_far_tail_actual_budget μ y η hμ hy hη m (by omega) hStep h hMono.measurable P hP
  have hF' := hF.trans (add_le_add hSmall (le_rfl : ENNReal.ofReal (_)≤ENNReal.ofReal (_)))
  exact (add_le_add (add_le_add hU hB') hF').trans_eq (by ac_rfl)

#print axioms R44_budget_to_actual_adaptive_payoff
end StrongMaximalEndpoint
