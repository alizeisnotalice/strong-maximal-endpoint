import StrongMaximal.ChangedActionR43AllLeftRemainder
import StrongMaximal.ChangedActionR36FarActionBound
import StrongMaximal.ChangedActionR43LinearGapLedger

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter

private theorem R43_exp_action_poly_integrable (c : ℝ) (hc : 0 ≤ c) (j : ℕ) (hj : j ≤ 6) :
    Integrable (fun z : ℝ => z^j*Real.exp (z/8)) (incrementLaw c) := by
  rw [← R41_tiltedIncrement_zero c]
  apply tiltedIncrement_expGrowth_integrable c 0 R41_doobMomentPolyConst hc le_rfl (by norm_num)
    R41_doobMomentPolyConst_pos.le (fun z : ℝ => z^j*Real.exp (z/8)) (by fun_prop)
  intro z hz
  have H := R41_centered_pow_exp8 (y:=0) (by norm_num) hz j hj
  rw [zero_sub,abs_neg,abs_of_nonneg hz] at H
  rw [abs_of_nonneg (by positivity : 0 ≤ z^j*Real.exp (z/8)),
    show (1/4:ℝ)*z=z/8+z/8 by ring,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right H (Real.exp_nonneg _)

theorem R43_exponential_uniform_action_tail
    (F : ℝ→ℝ) (c L A B : ℝ) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hI : Integrable F (incrementLaw c))
    (hF : ∀ z ≥ 0, |F z| ≤ A+B*z^2) :
    |∫ z in Ioi L,F z ∂incrementLaw c| ≤
      (8*R41_doobMomentPolyConst)*(A+B)*Real.exp (-L/8) := by
  let μ := incrementLaw c
  let e := Real.exp (-L/8)
  let p (j : ℕ) (z : ℝ) := z^j*Real.exp (z/8)
  let H := fun z => e*(A*p 0 z+B*p 2 z)
  have hp₀ : Integrable (p 0) μ := R43_exp_action_poly_integrable c hc 0 (by decide)
  have hp₂ : Integrable (p 2) μ := R43_exp_action_poly_integrable c hc 2 (by decide)
  have hH : Integrable H μ := ((hp₀.const_mul A).add (hp₂.const_mul B)).const_mul e
  have hev : ∀ᵐ z ∂μ, 0 ≤ z := R41_increment_nonneg_ae hc
  have hBound : ∀ᵐ z ∂μ, |(Ioi L).indicator F z| ≤ H z := by
    filter_upwards [hev] with z hz
    have hH₀ : 0 ≤ H z := by unfold H p e; positivity
    by_cases hp : z ∈ Ioi L
    · rw [indicator_of_mem hp]
      have he : 1 ≤ e*Real.exp (z/8) := by
        unfold e
        rw [← Real.exp_add]
        change L<z at hp
        exact Real.one_le_exp_iff.mpr (by linarith only [hp])
      unfold H p
      simp only [pow_zero,one_mul]
      refine (hF z hz).trans ?_
      have h := mul_le_mul_of_nonneg_right he (show 0 ≤ A+B*z^2 by positivity)
      convert h using 1 <;> ring
    · rw [indicator_of_notMem hp,abs_zero]
      exact hH₀
  have hI' : Integrable ((Ioi L).indicator F) μ := hI.indicator measurableSet_Ioi
  have hi := integral_mono_ae hI'.norm hH (by
    filter_upwards [hBound] with z hz
    change ‖(Ioi L).indicator F z‖ ≤ H z
    rw [Real.norm_eq_abs]
    exact hz)
  rw [← integral_indicator measurableSet_Ioi,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (hi.trans ?_)
  have hg (j : ℕ) (hj : j ≤ 6) : |∫ z,p j z ∂μ| ≤ 8*R41_doobMomentPolyConst := by
    have E := R36_increment_poly_envelope_uniform c 1 (1/8) hc (by norm_num) le_rfl j hj
      (p j) (by unfold p; fun_prop)
      (fun z hz => by unfold p; rw [abs_of_nonneg (by positivity),one_mul,show (1/8:ℝ)*z=z/8 by ring])
    simpa only [mul_one,one_mul] using E
  have hi₀ := (le_abs_self _).trans (hg 0 (by decide))
  have hi₂ := (le_abs_self _).trans (hg 2 (by decide))
  have eH : (∫ z,H z ∂μ) = e*(A*(∫ z,p 0 z ∂μ)+B*(∫ z,p 2 z ∂μ)) := by
    unfold H
    rw [integral_const_mul,integral_add (hp₀.const_mul A) (hp₂.const_mul B),
      integral_const_mul,integral_const_mul]
  rw [eH]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hi₀ hA) (mul_le_mul_of_nonneg_left hi₂ hB))
    (Real.exp_nonneg _)).trans_eq (by ring)

/-- The action-law comparison only needs a polynomial majorant outside
the log window. The bound includes the constant floor on the far left. -/
theorem R43_early_gap_mark_tail_numeric (T q z f A U floor C₀ C₁ C₂ : ℝ)
    (hT : 1 ≤ T) (hq : 0<q) (hq' : q ≤ 1) (hz : 0 ≤ z) (hf : 0 ≤ f)
    (hS : 1 ≤ T*q^2) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hA : |A| ≤ C₀*f/q) (hU : |U| ≤ C₁*(T+z^2/T+Real.log T)*f)
    (hF : |floor| ≤ C₂*f/q) :
    |A-U-floor| ≤ (C₀+2*C₁+C₂)*f*(T+z^2) := by
  have hT₀ : 0<T := by linarith only [hT]
  have hQ : 1/q ≤ T := by
    apply (div_le_iff₀ hq).2
    have H := mul_le_mul_of_nonneg_left hq' hq.le
    have H' := mul_le_mul_of_nonneg_left H hT₀.le
    nlinarith only [hS,H']
  have hz' : z^2/T ≤ z^2 := by
    apply (div_le_iff₀ hT₀).2
    exact le_mul_of_one_le_right (sq_nonneg z) hT
  have hlog : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT₀).trans (by linarith)
  have H₀ := mul_le_mul_of_nonneg_left hQ (show 0 ≤ C₀*f by positivity)
  have H₂ := mul_le_mul_of_nonneg_left hQ (show 0 ≤ C₂*f by positivity)
  have H₁ : C₁*(T+z^2/T+Real.log T)*f ≤ (C₁*f)*(2*T+z^2) := by
    have e : C₁*(T+z^2/T+Real.log T)*f=(C₁*f)*(T+z^2/T+Real.log T) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith only [hz',hlog]) (by positivity)
  have H₃ : (C₀*f)*T+(C₁*f)*(2*T+z^2)+(C₂*f)*T ≤ (C₀+2*C₁+C₂)*f*(T+z^2) := by
    nlinarith only [mul_nonneg (mul_nonneg hC₀ hf) (sq_nonneg z),
      mul_nonneg (mul_nonneg hC₁ hf) (sq_nonneg z),mul_nonneg (mul_nonneg hC₂ hf) (sq_nonneg z)]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  have h₀ : |A| ≤ (C₀*f)*T := hA.trans ((le_of_eq (show C₀*f/q=(C₀*f)*(1/q) by ring)).trans H₀)
  have h₂ : |floor| ≤ (C₂*f)*T := hF.trans ((le_of_eq (show C₂*f/q=(C₂*f)*(1/q) by ring)).trans H₂)
  exact (add_le_add (add_le_add h₀ (hU.trans H₁)) h₂).trans H₃

#print axioms R43_exponential_uniform_action_tail
#print axioms R43_early_gap_mark_tail_numeric
end StrongMaximalEndpoint
