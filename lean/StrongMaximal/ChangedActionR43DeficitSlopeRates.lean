import StrongMaximal.ChangedActionR43PhysicalQuotientTransfer

namespace StrongMaximalEndpoint

theorem R43_contact_abs_moment_caps (N q : ℝ)
    (hq : 0< q) (hGate : 2*(1+q)≤ N*q) :
    1/q^2+2/(N*q^3)≤2/q^2 ∧ 2/q^3+6/(N*q^4)≤5/q^3 := by
  have hNq : 0< N*q := by linarith only [hGate,hq]
  have hN : 0< N := pos_of_mul_pos_left hNq hq.le
  have h : 2≤ N*q := by linarith only [hGate,hq]
  constructor
  · have e : 2/(N*q^3)=(2/(N*q))/q^2 := by field_simp [hN.ne',hq.ne'] <;> ring
    rw [e,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have H := (div_le_iff₀ hNq).2 (show 2≤1*(N*q) by linarith only [h])
    linarith only [H]
  · have e : 6/(N*q^4)=(6/(N*q))/q^3 := by field_simp [hN.ne',hq.ne'] <;> ring
    rw [e,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have H := (div_le_iff₀ hNq).2 (show 6≤3*(N*q) by linarith only [h])
    linarith only [H]

set_option maxHeartbeats 5500000 in
/-- Explicit normalized slope error, on the whole early active tilt band.
The signed terminal defect is not dropped. Only the powers are simplified. -/
theorem R43_contact_slope_rates_numeric (τ q N d k B₂ B₃ V mass c C : ℝ)
    (hτ : 1≤τ) (hq : 0< q) (hc : 0< c) (hC : 0≤ C)
    (hGate : 2*(1+q)≤ N*q)
    (hd : c/τ≤ d) (hm : c/q≤ mass)
    (hk : |k|≤ C/τ^3) (hb₂ : 0≤ B₂) (hB₂ : B₂≤ C/τ^3)
    (hb₃ : 0≤ B₃) (hB₃ : B₃≤ C/τ^4) (hV : 0≤ V) (hV' : V≤ C*τ^2) :
    let E := (|k|^2/d)*(1/q^2+2/(N*q^3))+
      (B₃+(|k|/d)*(B₂/2))*(2/q^3+6/(N*q^4))
    V*q*E/(d*mass)≤ (2*C^3/c^3)/τ^2+(5*C*(C+C^2/(2*c))/c^2)/(τ*q) := by
  intro E
  have ht : 0<τ := by linarith only [hτ]
  have hd₀ : 0< d := (by positivity : 0< c/τ).trans_le hd
  have hm₀ : 0< mass := (by positivity : 0< c/q).trans_le hm
  have hNq : 0< N*q := by linarith only [hGate,hq]
  have hN : 0< N := pos_of_mul_pos_left hNq hq.le
  obtain ⟨hL₁,hL₂⟩ := R43_contact_abs_moment_caps N q hq hGate
  have hK : |k|/d≤(C/c)/τ^2 := by
    refine (div_le_div_of_nonneg_right hk hd₀.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0< c/τ) hd).trans_eq ?_
    field_simp [ht.ne',hc.ne'] <;> ring
  have hK₂ : |k|^2/d≤(C^2/c)/τ^5 := by
    have H := mul_le_mul hK hk (abs_nonneg _) (by positivity)
    convert H using 1 <;> field_simp [ht.ne',hc.ne',hd₀.ne'] <;> ring
  have hK₃ : (|k|/d)*(B₂/2)≤(C^2/(2*c))/τ^4 := by
    have h := mul_le_mul hK (div_le_div_of_nonneg_right hB₂ (by norm_num : (0:ℝ)≤2))
      (by positivity) (by positivity)
    have e : (C/c/τ^2)*(C/τ^3/2)=(C^2/(2*c))/τ^5 := by
      field_simp [ht.ne',hc.ne'] <;> ring
    rw [e] at h
    exact h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<τ^4)
      (pow_le_pow_right₀ hτ (by decide : (4:ℕ)≤5)))
  have hE' : E≤(C^2/c)/τ^5*(2/q^2)+((C+C^2/(2*c))/τ^4)*(5/q^3) := by
    have H := add_le_add hB₃ hK₃
    rw [← add_div] at H
    unfold E
    exact add_le_add (mul_le_mul hK₂ hL₁ (by positivity) (by positivity))
      (mul_le_mul H hL₂ (by positivity) (by positivity))
  have hE₀ : 0≤ E := by unfold E; positivity
  have hD : (c/τ)*(c/q)≤ d*mass := mul_le_mul hd hm (by positivity) hd₀.le
  calc
    _ ≤ (C*τ^2)*q*E/(d*mass) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV' hq.le) hE₀) (by positivity)
    _ ≤ (C*τ^2)*q*E/((c/τ)*(c/q)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    _ ≤ (C*τ^2)*q*((C^2/c)/τ^5*(2/q^2)+((C+C^2/(2*c))/τ^4)*(5/q^3))/((c/τ)*(c/q)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE' (by positivity)) (by positivity)
    _ = _ := by field_simp [ht.ne',hc.ne',hq.ne'] <;> ring

#print axioms R43_contact_abs_moment_caps
#print axioms R43_contact_slope_rates_numeric
end StrongMaximalEndpoint
