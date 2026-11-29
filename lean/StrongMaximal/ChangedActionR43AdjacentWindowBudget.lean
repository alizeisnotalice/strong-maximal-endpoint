import StrongMaximal.ChangedActionR43AdjacentDeficitBudget

namespace StrongMaximalEndpoint

set_option maxHeartbeats 3100000 in
/-- The deficit quotient changes by at most a uniform multiple of w⁻¹¹
on the short-step window, with w = T^(1/24). Requires only sqrt(T) q ≥ 1,
not the two-sided contact cube-root scale. -/
theorem R43_adjacent_deficit_budget_window (C c w τ q N x T K : ℝ)
    (hC : 0≤ C) (hc : 0< c) (hw : 1≤ w) (hτ : 0< τ) (hq : 0< q)
    (hN : 0< N) (hGate : 2≤N*q) (hT : τ^2=T) (hW : w^24=T)
    (hL : w^12≤T*q) (hK : 0≤ K) (hx : |x|≤K*w) :
    let D := (C/τ^3)*(|x|+11)+((C/τ^3)/2)*(x^2+10)
    let E := (C/τ^3)*(|x|+11)
    let v := D*τ/c
    let u := (D*(1/q+1/(N*q^2))+E*(1/q^2+2/(N*q^3)))*8*τ*q/c
    2*(u+v)≤ ((C/c)*(34*(K+11+(K^2+10)/2)+32*(K+11)))/w^11 := by
  intro D E v u
  have hw₀ : 0<w := by linarith only [hw]
  have hT₀ : 0<T := by rw [← hW]; positivity
  have hw₁ : w^13≤T := by rw [← hW]; exact pow_le_pow_right₀ hw (by decide)
  have hw₂ : w≤w^2 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hw (by decide : (1:ℕ)≤2))
  have hX : |x|+11≤(K+11)*w := by
    have H := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤11)
    linarith only [hx,H]
  have hX₂ : x^2+10≤(K^2+10)*w^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs,mul_pow] at h
    have H : 1≤w^2 := by simpa only [pow_zero] using (pow_le_pow_right₀ hw (by decide : (0:ℕ)≤2))
    have H' := mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤10)
    nlinarith only [h,H']
  have hX₃ : |x|+11+(x^2+10)/2≤(K+11+(K^2+10)/2)*w^2 := by
    have H := mul_le_mul_of_nonneg_left hw₂ (by positivity : 0≤K+11)
    nlinarith only [hX,hX₂,H]
  have hD₁ : w^2/T≤1/w^11 := by
    apply (div_le_div_iff₀ hT₀ (by positivity)).2
    rw [← pow_add,one_mul]
    exact hw₁
  have hD₂ : w/(T*q)≤1/w^11 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simpa only [pow_succ',one_mul] using hL
  let A := K+11+(K^2+10)/2
  let B := K+11
  have h₁ : (|x|+11+(x^2+10)/2)/T≤ A/w^11 := by
    calc
      _ ≤ A*w^2/T := div_le_div_of_nonneg_right hX₃ hT₀.le
      _ = A*(w^2/T) := by ring
      _ ≤ A*(1/w^11) := mul_le_mul_of_nonneg_left hD₁ (by unfold A; positivity)
      _ = _ := by ring
  have h₂ : (|x|+11)/(T*q)≤B/w^11 := by
    calc
      _ ≤ B*w/(T*q) := div_le_div_of_nonneg_right hX (by positivity)
      _ = B*(w/(T*q)) := by ring
      _ ≤ B*(1/w^11) := mul_le_mul_of_nonneg_left hD₂ (by unfold B; positivity)
      _ = _ := by ring
  have H := R43_adjacent_deficit_budget_time C c τ q N x T hC hc hτ hq hN hGate hT
  refine H.trans ?_
  rw [show 34*(|x|+11+(x^2+10)/2)/T=34*((|x|+11+(x^2+10)/2)/T) by ring,
    show 32*(|x|+11)/(T*q)=32*((|x|+11)/(T*q)) by ring]
  have H' := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤34))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤32)))
    (show 0≤C/c by positivity)
  exact H'.trans_eq (by change (C/c)*(34*(A/w^11)+32*(B/w^11))=((C/c)*(34*A+32*B))/w^11; ring)

/-- A w⁻¹¹ absolute error is at most a w⁻³ fraction of the contact
buffer d = Q/(T ν q²), using only Q ≥ 1/2, ν ≤ 10 and q ≤ U/w⁸. -/
theorem R43_adjacent_window_contact_scale (w q T Q ν U A E : ℝ)
    (hw : 1≤ w) (hq : 0< q) (hν : 0< ν) (hν' : ν≤10)
    (hU : 0≤ U) (hA : 0≤ A) (hW : w^24=T) (hQ : 1/2≤Q)
    (hq' : w^8*q≤U) (hE : E≤A/w^11) :
    E≤ (20*U^2*A/w^3)*(Q/(T*ν*q^2)) := by
  have hw₀ : 0<w := by linarith only [hw]
  have hT : 0<T := by rw [← hW]; positivity
  have hX := pow_le_pow_left₀ (by positivity : 0≤ w^8*q) hq' 2
  rw [mul_pow,← pow_mul] at hX
  norm_num only at hX
  let V := T*ν*q^2
  have hV : 0<V := by unfold V; positivity
  have hV' : V≤10*U^2*w^8 := by
    have H := mul_le_mul_of_nonneg_right hX (show 0≤w^8 by positivity)
    have e : w^16*q^2*w^8=T*q^2 := by rw [← hW]; ring
    rw [e] at H
    calc
      _ ≤ 10*(T*q^2) := by
        unfold V
        rw [show T*ν*q^2=ν*(T*q^2) by ring]
        exact mul_le_mul_of_nonneg_right hν' (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left H (by norm_num)
  have h := mul_le_mul_of_nonneg_left hV' (show 0≤A/w^11 by positivity)
  have h' := mul_le_mul_of_nonneg_left hQ (show 0≤20*U^2*A/w^3 by positivity)
  refine hE.trans ?_
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hV).2
  calc
    _ ≤ (A/w^11)*(10*U^2*w^8) := h
    _ = (20*U^2*A/w^3)*(1/2) := by field_simp [hw₀.ne']; ring
    _ ≤ _ := h'

#print axioms R43_adjacent_deficit_budget_window
#print axioms R43_adjacent_window_contact_scale
end StrongMaximalEndpoint
