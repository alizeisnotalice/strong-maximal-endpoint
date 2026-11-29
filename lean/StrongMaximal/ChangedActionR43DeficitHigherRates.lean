import StrongMaximal.ChangedActionR43DeficitSlopePhysical

namespace StrongMaximalEndpoint

set_option maxHeartbeats 6200000 in
/-- Third-jet numerical budget from the canceled signed convolution.
No absolute-moment bound is applied before subtracting the mass term. -/
theorem R43_contact_higher_rates_numeric (τ q N d h h₁ h₂ h₃ M H c C B : ℝ)
    (hτ : 1≤τ) (hq : 0< q) (hc : 0< c) (hC : 0≤ C) (hB : 0≤ B)
    (hGate : 2*(1+q)≤ N*q)
    (hd : c/τ≤ d) (hh : (1/8:ℝ)/q≤ h) (hM : M≤2*h) (hH : 0≤ H)
    (hSlope : |τ*h₁/h|≤ B/(τ*q))
    (h2 : |h₂|≤(C/τ^4*(1/q^2+2/(N*q^3))+H*M*(C/τ^3)+2* |h₁| *(C/τ^3))/d)
    (h3 : |h₃|≤(C/τ^5*(1/q^2+2/(N*q^3))+H*M*(C/τ^4)+3* |h₁| *(C/τ^3)+3* |h₂| *(C/τ^3))/d) :
    let W := τ*q
    let U₂ := (C/c)*((16+2*B)/W+2*H)
    let U₃ := (C/c)*((16+3*B)/W+2*H+3*U₂)
    |τ^2*h₂/h|≤ U₂ ∧ |τ^3*h₃/h|≤ U₃ := by
  intro W U₂ U₃
  have ht : 0<τ := by linarith only [hτ]
  have hW : 0< W := mul_pos ht hq
  have hd₀ : 0< d := (by positivity : 0< c/τ).trans_le hd
  have hh₀ : 0< h := (by positivity : 0<(1/8:ℝ)/q).trans_le hh
  let L := 1/q^2+2/(N*q^3)
  have hCap : L≤2/q^2 := (R43_contact_abs_moment_caps N q hq hGate).1
  have hL : L/(τ*h)≤16/W := by
    refine (div_le_div_of_nonneg_right hCap (by positivity)).trans ?_
    have hDen : τ*((1/8:ℝ)/q)≤τ*h := mul_le_mul_of_nonneg_left hh ht.le
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<τ*((1/8:ℝ)/q)) hDen).trans_eq ?_
    unfold W
    field_simp [ht.ne',hq.ne'] <;> ring
  have hMass : H*M/h≤2*H := by
    apply (div_le_iff₀ hh₀).2
    have A := mul_le_mul_of_nonneg_left hM hH
    linarith only [A]
  have hS₁ : τ* |h₁| /h≤ B/W := by
    rw [abs_div,abs_of_pos hh₀,abs_mul,abs_of_pos ht] at hSlope
    exact hSlope
  have hS₁' : |h₁|/h≤ B/W := by
    have H := mul_le_mul_of_nonneg_right hτ (abs_nonneg h₁)
    exact (div_le_div_of_nonneg_right (by simpa only [one_mul] using H) hh₀.le).trans hS₁
  have hDen : c≤τ*d := by
    have H := (div_le_iff₀ ht).1 hd
    linarith only [H]
  have h2' : (τ*d)* |τ^2*h₂/h|≤ C*(L/(τ*h)+H*M/h+2*(|h₁|/h)) := by
    rw [abs_div,abs_of_pos hh₀,abs_mul,abs_of_nonneg (sq_nonneg τ)]
    have H := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd₀).1 h2) (show 0≤τ^3/h by positivity)
    unfold L

    convert H using 1 <;> field_simp [ht.ne',hh₀.ne'] <;> ring
  have h2B : |τ^2*h₂/h|≤ U₂ := by
    have H := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hL hMass)
        (mul_le_mul_of_nonneg_left hS₁' (by norm_num : (0:ℝ)≤2))) hC
    have H' := (mul_le_mul_of_nonneg_right hDen (abs_nonneg (τ^2*h₂/h))).trans (h2'.trans H)
    unfold U₂
    refine ((le_div_iff₀ hc).2 (by simpa only [mul_comm c] using H')).trans_eq ?_
    field_simp [hc.ne',hW.ne'] <;> ring
  have hS₂ : τ* |h₂| /h≤ U₂ := by
    rw [abs_div,abs_of_pos hh₀,abs_mul,abs_of_nonneg (sq_nonneg τ)] at h2B
    have H : τ≤τ^2 := by nlinarith only [mul_le_mul_of_nonneg_left hτ ht.le]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H (abs_nonneg _)) hh₀.le).trans h2B
  have h3' : (τ*d)* |τ^3*h₃/h|≤ C*(L/(τ*h)+H*M/h+3*(τ* |h₁| /h)+3*(τ* |h₂| /h)) := by
    rw [abs_div,abs_of_pos hh₀,abs_mul,abs_of_nonneg (pow_nonneg ht.le 3)]
    have H := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd₀).1 h3) (show 0≤τ^4/h by positivity)
    unfold L

    convert H using 1 <;> field_simp [ht.ne',hh₀.ne'] <;> ring
  have h3B : |τ^3*h₃/h|≤ U₃ := by
    have H := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hL hMass)
        (mul_le_mul_of_nonneg_left hS₁ (by norm_num : (0:ℝ)≤3)))
        (mul_le_mul_of_nonneg_left hS₂ (by norm_num : (0:ℝ)≤3))) hC
    have H' := (mul_le_mul_of_nonneg_right hDen (abs_nonneg (τ^3*h₃/h))).trans (h3'.trans H)
    unfold U₃
    refine ((le_div_iff₀ hc).2 (by simpa only [mul_comm c] using H')).trans_eq ?_
    field_simp [hc.ne',hW.ne'] <;> ring
  exact ⟨h2B,h3B⟩

#print axioms R43_contact_higher_rates_numeric
end StrongMaximalEndpoint
