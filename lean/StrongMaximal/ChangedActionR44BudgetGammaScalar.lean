import FixedContinuousDensity
import StrongMaximal.UpperBudgetScalar
import Mathlib.Analysis.Complex.ExponentialBounds

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem R44_factorial_ge_pow_third (m : ℕ) : ((m:ℝ)/3)^m ≤ (m.factorial:ℝ) := by
  have A := Real.pow_div_factorial_le_exp (x:=(m:ℝ)) (by positivity) m
  have B : Real.exp (m:ℝ) ≤ (3:ℝ)^m := by
    have e : Real.exp (m:ℝ)=(Real.exp 1)^m := by
      rw [← Real.exp_nat_mul,mul_one]
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  have C := (div_le_iff₀ (show 0<(m.factorial:ℝ) by positivity)).1 (A.trans B)
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : 0<(3:ℝ)^m)).2
  exact C.trans_eq (by ring)

theorem R44_gamma_power_coefficient (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 0  ≤  x) :
    (2:ℝ)^(m+1)*x^m/(m.factorial:ℝ) ≤ (32*x/((m+1:ℕ):ℝ))^m := by
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hN : 0<((m+1:ℕ):ℝ) := by positivity
  have h2 : (2:ℝ)^(m+1) ≤ (4:ℝ)^m := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show m+1 ≤ 2*m by omega)).trans_eq ?_
    rw [pow_mul]
    norm_num
  have hd : 12/((m:ℝ)) ≤ 32/((m+1:ℕ):ℝ) := by
    apply (div_le_div_iff₀ hmp hN).2
    push_cast
    have A : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    linarith only [A]
  calc
    _  ≤  (4:ℝ)^m*x^m/((m:ℝ)/3)^m :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (pow_nonneg hx _)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (R44_factorial_ge_pow_third m))
    _ = (12*x/(m:ℝ))^m := by rw [← mul_pow,← div_pow]; congr 1; field_simp [hmp.ne']; ring
    _  ≤  _ := by
      apply pow_le_pow_left₀ (by positivity)
      have H := mul_le_mul_of_nonneg_right hd hx
      convert H using 1 <;> ring

/-- A single Orlicz budget absorbs the high-profile part of the
Gamma-dominated tails. The fixed factor 32 is intentionally nonsharp. -/
theorem R44_large_profile_gamma_weight (m : ℕ) (hm : 0 < m) (x v : ℝ) (hx : 0  ≤  x)
    (hv : Real.exp (32*x/((m+1:ℕ):ℝ)) ≤ v) :
    (2:ℝ)^(m+1)*positiveGammaDensity m x*v ≤ Real.exp (-x)*Phi (m+1) v := by
  have hx₀ : 0 ≤ 32*x/((m+1:ℕ):ℝ) := by positivity
  have hv₁ : 1 ≤ v := by
    have e := (Real.exp_le_exp.mpr hx₀).trans hv
    rwa [Real.exp_zero] at e
  have hvp : 0<v := zero_lt_one.trans_le hv₁
  have hl : 32*x/((m+1:ℕ):ℝ) ≤ Real.log v := (Real.le_log_iff_exp_le hvp).2 hv
  have H := (R44_gamma_power_coefficient m hm x hx).trans
    (pow_le_pow_left₀ hx₀ (show 32*x/((m+1:ℕ):ℝ)  ≤  1+Real.log v by linarith only [hl]) m)
  unfold positiveGammaDensity Phi
  rw [max_eq_left hx,logPos_eq_log hv₁, Nat.add_sub_cancel]
  have J := mul_le_mul_of_nonneg_right H (show 0 ≤ Real.exp (-x)*v by positivity)
  convert J using 1 <;> ring

#print axioms R44_large_profile_gamma_weight
end StrongMaximalEndpoint
