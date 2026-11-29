import StrongMaximal.ChangedActionR36SummableSource

namespace StrongMaximalEndpoint
open Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 2000000 in
/-- The tube smallness gate is automatic at large times with a cutoff
uniform over every width whose square obeys the logarithmic budget. -/
theorem R36_natural_tube_eventual_smallness (D U : ℝ) (hD : 1≤D) (hU : 0<U) :
    ∀ᶠ t : ℕ in atTop, ∀ ρ≥0, (t:ℝ)*ρ^2≤D*Real.log (t:ℝ) →
      (Real.sqrt (t:ℝ))^2*ρ^3≤U := by
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  let C := U^2/D^3
  have hC : 0<C := by unfold C; positivity
  have h := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (s:=1) (by norm_num)).def hC
  have h' := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h',eventually_ge_atTop (1:ℕ)] with t ht ht₁
  intro ρ hρ hρlog
  have hT₁ : 1≤(t:ℝ) := by exact_mod_cast ht₁
  have hT : 0<(t:ℝ) := zero_lt_one.trans_le hT₁
  have hLog : 0≤Real.log (t:ℝ) := Real.log_nonneg hT₁
  change ‖(Real.log (t:ℝ))^(3:ℝ)‖≤C*‖(t:ℝ)^(1:ℝ)‖ at ht
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hLog 3),abs_of_pos hT] at ht
  have H := pow_le_pow_left₀ (show 0≤(t:ℝ)*ρ^2 by positivity) hρlog 3
  have H' := mul_le_mul_of_nonneg_left ht (pow_nonneg hD₀.le 3)
  have he : D^3*C=U^2 := by unfold C; field_simp [hD₀.ne']
  have HH : ((t:ℝ)*ρ^2)^3≤U^2*(t:ℝ) := by
    rw [mul_pow] at H
    nlinarith only [H,H',congrArg (fun x : ℝ => x*(t:ℝ)) he]
  have HB : ((t:ℝ)*ρ^3)^2≤U^2 := by
    have E : (((t:ℝ)*ρ^2)^3)/(t:ℝ)≤U^2 := (div_le_iff₀ hT).2 HH
    have e : ((t:ℝ)*ρ^3)^2=(((t:ℝ)*ρ^2)^3)/(t:ℝ) := by
      field_simp [hT.ne'] <;> ring
    rw [e]
    exact E
  rw [Real.sq_sqrt hT.le]
  nlinarith only [HB,show 0≤(t:ℝ)*ρ^3 by positivity,hU]

#print axioms R36_natural_tube_eventual_smallness
end StrongMaximalEndpoint
