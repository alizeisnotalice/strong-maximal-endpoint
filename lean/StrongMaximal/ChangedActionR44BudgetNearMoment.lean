import StrongMaximal.ChangedActionR44HistoryLinearity
import StrongMaximal.ChangedActionR44AdaptiveChernoff

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

theorem R44_pospart_triangle_square (x y s : ℝ) :
    (max (x-s) 0)^2  ≤  2*(max (x-y) 0)^2+2*(max (y-s) 0)^2 := by
  have e : max (x-s) 0 ≤ max (x-y) 0+max (y-s) 0 := by
    refine max_le ?_ (by positivity)
    have H := add_le_add (le_max_left (x-y) 0) (le_max_left (y-s) 0)
    linarith only [H]
  have H := pow_le_pow_left₀ (le_max_right _ _) e 2
  have J := sq_nonneg (max (x-y) 0-max (y-s) 0)
  nlinarith only [H,J]

theorem R44_pospart_square_exp (x θ : ℝ) (hθ : 0 < θ) :
    (max x 0)^2  ≤  (2/θ^2)*Real.exp (θ*x) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    have H := Real.pow_div_factorial_le_exp (x:=θ*x) (mul_nonneg hθ.le hx) 2
    norm_num [mul_pow] at H
    have hθ₂ : 0<θ^2 := by positivity
    rw [show 2/θ^2*Real.exp (θ*x)=2*Real.exp (θ*x)/θ^2 by ring]
    apply (le_div_iff₀ hθ₂).2
    linarith only [H]
  · rw [max_eq_right (le_of_not_ge hx),zero_pow (by decide : (2:ℕ)≠0)]
    positivity

/-- Near-window squared excess for every actual predictable strategy.
The positive MGF at slope N^(-1/2) avoids a martingale-moment premise. -/
theorem R44_history_near_positive_square (μ s : ℝ) (hμ : μ=1+Real.exp (-μ))
    (N : ℕ) (hN : 4 ≤ N) (P : List PredictableRankAction) (hP : P.length=N) :
    historyFeedbackValue (fun x => ENNReal.ofReal ((max (x-s) 0)^2)) P 0 (fun _ => (0,0)) ≤ 
      ENNReal.ofReal (4*(N:ℝ)*Real.exp 18+2*(max ((N:ℝ)*μ-s) 0)^2) := by
  let θ := (Real.sqrt (N:ℝ))⁻¹
  let c : ℝ := (N:ℝ)*μ
  let D := 2*(max (c-s) 0)^2
  let F (x : ℝ) := ENNReal.ofReal (Real.exp (-θ*c+θ*x))
  have hNR : 4 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn : 0<(N:ℝ) := by linarith only [hNR]
  have hθ : 0<θ := inv_pos.mpr (Real.sqrt_pos.2 hn)
  have hθ' : θ ≤ 1/2 := by
    have J := Real.sqrt_le_sqrt hNR
    rw [show Real.sqrt 4=2 by norm_num] at J
    have H := inv_anti₀ (show (0:ℝ)<2 by norm_num) J
    simpa only [one_div] using H
  have hθsq : θ^2*(N:ℝ)=1 := by
    unfold θ
    rw [inv_pow,Real.sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']
  have e : 2*(2/θ^2)=4*(N:ℝ) := by
    field_simp [hθ.ne']
    nlinarith only [hθsq]
  have hB : ∀ x : ℝ, ENNReal.ofReal ((max (x-s) 0)^2) ≤ 
      ENNReal.ofReal (4*(N:ℝ))*F x+ENNReal.ofReal D := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by unfold D; positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (R44_pospart_triangle_square x c s).trans ?_
    have H := mul_le_mul_of_nonneg_left (R44_pospart_square_exp (x-c) θ hθ) (by norm_num : (0:ℝ) ≤ 2)
    rw [← mul_assoc,e,show θ*(x-c)= -θ*c+θ*x by ring] at H
    exact add_le_add H (le_rfl : D ≤ D)
  have HM := R44_history_exp_majorant μ θ (-θ*c) hμ hθ.le hθ' F (fun _ => le_rfl) P
  rw [hP] at HM
  have ee : -θ*c+(N:ℝ)*(μ*θ+18*θ^2)=18 := by
    unfold c
    linear_combination 18*hθsq
  rw [ee] at HM
  have HH := R44_history_value_mono hB P 0 (fun _ => (0,0))
  refine HH.trans ?_
  have hf : Measurable F := by unfold F; fun_prop
  have Hf : Measurable (fun x => ENNReal.ofReal (4*(N:ℝ))*F x) := measurable_const.mul hf
  rw [R44_history_value_add Hf,
    R44_history_value_const_mul _ ENNReal.ofReal_ne_top,R44_history_value_const]
  refine (add_le_add (mul_le_mul' (le_rfl : ENNReal.ofReal (4*(N:ℝ)) ≤ _) HM) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by unfold D; positivity)]

#print axioms R44_history_near_positive_square
end StrongMaximalEndpoint
