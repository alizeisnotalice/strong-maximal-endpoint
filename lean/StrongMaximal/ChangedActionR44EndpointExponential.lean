import StrongMaximal.ChangedActionPhaseTaylor

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

/-- First-order exponentialization with a varying reference payoff,
valid on the actual small positive normalization scale. -/
theorem R44_exponentiated_reference_scale (v U A : ℕ→ℝ) (b c : ℝ)
    (hA : Tendsto A atTop (𝓝 0)) (hAp : ∀ᶠ n in atTop, 0 < A n)
    (hv : Tendsto (fun n => (v n-1)/A n) atTop (𝓝 b))
    (hU : Tendsto (fun n => U n/A n) atTop (𝓝 c)) :
    Tendsto (fun n => (v n*Real.exp (U n/v n)-1)/A n) atTop (𝓝 (b+c)) := by
  have hv₁ : Tendsto v atTop (𝓝 1) := by
    have H := (hv.mul hA).const_add 1
    simp only [mul_zero,add_zero] at H
    apply H.congr'
    filter_upwards [hAp] with n hn
    change 1+(v n-1)/A n*A n=v n
    field_simp [hn.ne']
    <;> ring
  have hUp : Tendsto U atTop (𝓝 0) := by
    have H := hU.mul hA
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [hAp] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  let z := fun n : ℕ => U n/v n
  have hz : Tendsto z atTop (𝓝 0) := by
    have H := hUp.div hv₁ (one_ne_zero : (1:ℝ)≠0)
    rw [show U / v = z from rfl,zero_div] at H
    exact H
  have hzmax := hz.max (tendsto_const_nhds (x:=(0:ℝ)))
  simp only [max_self] at hzmax
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hzmax
  rw [Real.exp_zero] at hexp
  let R (n : ℕ) := (v n*(Real.exp (z n)-1-z n))/A n
  have hR : Tendsto R atTop (𝓝 0) := by
    have H := (((hU.mul hz).mul hexp).div_const 2)
    simp only [mul_zero,zero_mul,zero_div] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    · filter_upwards [hAp,hv₁.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with n hA hv
      have H := Real.add_one_le_exp (z n)
      change 0≤v n*(Real.exp (z n)-1-z n)/A n
      exact div_nonneg (mul_nonneg hv.le (by linarith only [H])) hA.le
    · filter_upwards [hAp,hv₁.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with n hA hv
      have H := R41_exp_quadratic_upper (z n)
      have H' : Real.exp (z n)-1-z n≤(z n)^2*Real.exp (max 0 (z n))/2 := by linarith only [H]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H' hv.le) hA.le).trans_eq ?_
      change v n*((z n)^2*Real.exp (max 0 (z n))/2)/A n=
        ((U n/A n)*(z n)*Real.exp (max (z n) 0))/2
      rw [max_comm 0]
      unfold z
      field_simp [hA.ne',hv.ne']
      <;> ring
  have H := (hv.add hU).add hR
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [hAp,hv₁.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with n hA hv
  change (v n-1)/A n+U n/A n+R n=(v n*Real.exp (z n)-1)/A n
  unfold R z
  field_simp [hA.ne',hv.ne']
  <;> ring

#print axioms R44_exponentiated_reference_scale
end StrongMaximalEndpoint
