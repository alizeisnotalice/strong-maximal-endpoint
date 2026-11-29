import StrongMaximal.ChangedActionR43AdjacentActualQ

namespace StrongMaximalEndpoint

/-- Remove the two finite-endpoint corrections in the relative deficit
budget using the true finite-endpoint gate N q ≥ 2. -/
theorem R43_adjacent_deficit_budget_numeric (D E c τ q N : ℝ)
    (hD : 0≤ D) (hE : 0≤ E) (hc : 0< c) (hτ : 0< τ) (hq : 0< q)
    (hN : 0< N) (hGate : 2≤N*q) :
    let v := D*τ/c
    let u := (D*(1/q+1/(N*q^2))+E*(1/q^2+2/(N*q^3)))*8*τ*q/c
    2*(u+v)≤(34*D+32*(E/q))*τ/c := by
  intro v u
  have hA : 1/(N*q^2)≤1/q := by
    apply (div_le_div_iff₀ (by positivity) hq).2
    have H := mul_le_mul_of_nonneg_right hGate hq.le
    nlinarith only [H,hq]
  have hB : 2/(N*q^3)≤1/q^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have H := mul_le_mul_of_nonneg_right hGate (sq_nonneg q)
    nlinarith only [H]
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1/q)) hA) hD
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1/q^2)) hB) hE
  have hU : u≤(D*(1/q+1/q)+E*(1/q^2+1/q^2))*8*τ*q/c := by
    apply div_le_div_of_nonneg_right _ hc.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)) hτ.le) hq.le
  refine mul_le_mul_of_nonneg_left (add_le_add hU (show v≤D*τ/c from le_rfl))
    (by norm_num : 0≤(2:ℝ)) |>.trans_eq ?_
  field_simp [hq.ne',hc.ne'] <;> ring

/-- With τ = sqrt T, the common moment bounds contain only the time T
and its effective tilted scale Tq. -/
theorem R43_adjacent_deficit_budget_time (C c τ q N x T : ℝ)
    (hC : 0≤ C) (hc : 0< c) (hτ : 0< τ) (hq : 0< q)
    (hN : 0< N) (hGate : 2≤N*q) (hT : τ^2=T) :
    let D := (C/τ^3)*(|x|+11)+((C/τ^3)/2)*(x^2+10)
    let E := (C/τ^3)*(|x|+11)
    let v := D*τ/c
    let u := (D*(1/q+1/(N*q^2))+E*(1/q^2+2/(N*q^3)))*8*τ*q/c
    2*(u+v)≤ (C/c)*(34*(|x|+11+(x^2+10)/2)/T+32*(|x|+11)/(T*q)) := by
  intro D E v u
  have hD : 0≤ D := by unfold D; positivity
  have hE : 0≤ E := by unfold E; positivity
  refine (R43_adjacent_deficit_budget_numeric D E c τ q N hD hE hc hτ hq hN hGate).trans_eq ?_
  rw [← hT]
  unfold D E
  field_simp [hτ.ne',hc.ne',hq.ne'] <;> ring

#print axioms R43_adjacent_deficit_budget_numeric
#print axioms R43_adjacent_deficit_budget_time
end StrongMaximalEndpoint
