import StrongMaximal.ChangedActionR43ExactEarlyLedger
import StrongMaximal.ChangedActionR43EarlyClippedLedger

namespace StrongMaximalEndpoint
open MeasureTheory Filter

/-- A one-sided, uniform quadratic estimate, requiring no spatial
derivatives of the exponential remainder. -/
theorem R43_exp_remainder_of_uniform_potential {v U c B : ℝ}
    (hc : 0<c) (hv : c≤v) (hU : 0≤U) (hB : U≤B) (hBc : B≤c) :
    0≤v*Real.exp (U/v)-v-U ∧
      v*Real.exp (U/v)-v-U≤(Real.exp 1/(2*c))*B^2 := by
  have hp : 0<v := hc.trans_le hv
  have h1 : U/v≤1 := (div_le_iff₀ hp).2 (by linarith only [hB,hBc,hv])
  obtain ⟨hE,hE'⟩ := R43_exp_remainder_bound hp hU
  refine ⟨hE,hE'.trans ?_⟩
  have hX : U^2*Real.exp (U/v)≤B^2*Real.exp 1 :=
    mul_le_mul (pow_le_pow_left₀ hU hB 2) (Real.exp_le_exp.mpr h1) (Real.exp_nonneg _) (sq_nonneg B)
  exact ((div_le_div_of_nonneg_right hX (by positivity : 0≤2*v)).trans
    (div_le_div_of_nonneg_left (by positivity : 0≤B^2*Real.exp 1) (by positivity : 0<2*c)
      (by linarith only [hv]))).trans_eq (by ring)

/-- Apply the action comparison to G, then charge the nonlinear remainder
only once against the action kernel. The present remainder has a favorable
sign. This lemma does not prove the kernel's uniform envelope. -/
theorem R43_linearized_action_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (G E : ℝ→ℝ) (G₁ E₁ B ε : ℝ)
    (hG : Integrable G μ) (hE : Integrable E μ)
    (hE₁ : 0≤E₁) (hBound : ∀ᵐ z ∂μ, E z≤B) (hB : B≤ε)
    (hGain : ε≤(∫ z,G z ∂μ)-G₁) :
    G₁-E₁≤∫ z,G z-E z ∂μ := by
  have H := integral_mono_ae hE (integrable_const B) hBound
  rw [integral_const,probReal_univ,one_smul] at H
  rw [integral_sub hG hE]
  linarith only [H,hB,hGain,hE₁]

theorem R43_exp_damped_quadratic (q z : ℝ) (hq : 0<q) (hz : 0≤z) :
    z^2*Real.exp (-q*z)≤2/q^2 := by
  have H := Real.pow_div_factorial_le_exp (x:=q*z) (mul_nonneg hq.le hz) 2
  norm_num [Nat.factorial] at H
  have h := mul_le_mul_of_nonneg_right H (Real.exp_nonneg (-q*z))
  rw [← Real.exp_add,show q*z+(-q*z)=0 by ring,Real.exp_zero] at h
  apply (le_div_iff₀ (sq_pos_of_pos hq)).2
  nlinarith only [h]

/-- Uniform bound for the polynomial-times-exponential predecessor
envelope. The constants are deliberately loose; only the power matters. -/
theorem R43_early_predecessor_polynomial_envelope (T q z : ℝ)
    (hT : 1≤T) (hq : 0<q) (hz : 0≤z) (hScale : 1≤T*q^2) :
    (T+z^2/T+Real.log T)*Real.exp (-q*z)≤4*T := by
  have hT₀ : 0<T := by linarith only [hT]
  have hE : Real.exp (-q*z)≤1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hq.le hz])
  have hL₀ : 0≤Real.log T := Real.log_nonneg hT
  have hL : Real.log T≤ T := (Real.log_le_sub_one_of_pos hT₀).trans (by linarith)
  have hZ := R43_exp_damped_quadratic q z hq hz
  have hZ' : (z^2/T)*Real.exp (-q*z)≤2 := by
    have e : (z^2/T)*Real.exp (-q*z)=(z^2*Real.exp (-q*z))/T := by ring
    rw [e]
    refine (div_le_div_of_nonneg_right hZ hT₀.le).trans ?_
    rw [div_div,mul_comm (q^2)]
    exact (div_le_iff₀ (by positivity : 0<T*q^2)).2 (by linarith only [hScale])
  have h1 := mul_le_mul_of_nonneg_left hE hT₀.le
  have h2 := mul_le_mul_of_nonneg_left hE hL₀
  nlinarith only [hZ',h1,h2,hL,hT]

theorem R43_early_active_linear_budget (A U E floor : ℝ)
    (hU : 0≤U) (hE : 0≤E) (hFloor : 0≤floor)
    (hF : 0<A-U-E-floor) :
    0<A ∧ 0<A-U-floor ∧ U/A<1 ∧ floor<A := by
  have hA : 0<A := by linarith only [hU,hE,hFloor,hF]
  exact ⟨hA,by linarith only [hF,hE],
    (div_lt_iff₀ hA).2 (by linarith only [hF,hE,hFloor]),by linarith only [hF,hU,hE]⟩

#print axioms R43_exp_damped_quadratic
#print axioms R43_early_predecessor_polynomial_envelope
#print axioms R43_early_active_linear_budget
#print axioms R43_exp_remainder_of_uniform_potential
#print axioms R43_linearized_action_transfer
end StrongMaximalEndpoint
