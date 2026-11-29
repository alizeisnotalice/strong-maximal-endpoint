import StrongMaximal.ChangedActionR43AuxRatioBound

namespace StrongMaximalEndpoint
open scoped ContDiff

private theorem R43_normalize_signed_aux_bound (d s C v : ℝ) (j : ℕ)
    (hd : 0<d) (hs : 0≤ s) (hs' : s≤2) (hC : 0≤C)
    (hv : |v|≤ s^j*C/d^j) : |d^j*v|≤(2:ℝ)^j*C := by
  rw [abs_mul,abs_of_nonneg (pow_nonneg hd.le _)]
  have h := mul_le_mul_of_nonneg_left hv (pow_nonneg hd.le j)
  have e : d^j*(s^j*C/d^j)=s^j*C := by
    field_simp [(pow_pos hd j).ne']
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' j) hC)

set_option maxHeartbeats 4800000 in
/-- The true tilted auxiliary components have bounded jets in common
units, for any shift and the full signed tilt interval needed below. -/
theorem R43_signed_aux_common_scale :
    ∃ C : ℝ, 0≤C ∧ ∀ (a θ b x : ℝ) (n t : ℕ),
      |(1-θ)*a|≤3 → -1≤θ → θ<1 → 0<n →
      let τ := Real.sqrt (n:ℝ)
      let f := R41_auxPhysicalDensity a θ (n+15) (n+14) t b
      ∀ j≤3, |τ^(j+1)*iteratedDeriv j f x|≤C := by
  obtain ⟨C₀,hC₀,H₀⟩ := R36_aux_signed_value_le
  obtain ⟨C₁,hC₁,H₁⟩ := R36_aux_signed_deriv_le
  obtain ⟨C₂,hC₂,H₂⟩ := R36_aux_signed_second_le
  obtain ⟨C₃,hC₃,H₃⟩ := R43_aux_signed_third_le
  set C := 2*C₀+4*C₁+8*C₂+16*C₃
  refine ⟨C,by positivity,?_⟩
  intro a θ b x n t ha hθ₀ hθ hn τ f j hj
  let s := 1-θ
  have hs : 0≤ s := (sub_pos.mpr hθ).le
  have hs' : s≤2 := by unfold s; linarith only [hθ₀]
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast hn
  have hτ : 0<τ := Real.sqrt_pos.mpr hn₀
  have eτ : τ^2=(n:ℝ) := Real.sq_sqrt hn₀.le
  interval_cases j
  · have h : |f x|≤ s^1*C₀/τ^1 := by simpa only [pow_one] using H₀ a θ b x n t ha hθ hn
    have h' := R43_normalize_signed_aux_bound τ s C₀ (f x) 1 hτ hs hs' hC₀ h
    have b' : (2:ℝ)^1*C₀≤C := by unfold C; rw [pow_one]; linarith only [hC₁,hC₂,hC₃]
    simpa only [iteratedDeriv_zero,pow_one,zero_add] using h'.trans b'
  · have h : |deriv f x|≤ s^2*C₁/τ^2 := by rw [eτ]; exact (H₁ a θ b x n t ha hθ hn).2
    have h' := R43_normalize_signed_aux_bound τ s C₁ (deriv f x) 2 hτ hs hs' hC₁ h
    have b' : (2:ℝ)^2*C₁≤C := by unfold C; norm_num; linarith only [hC₀,hC₂,hC₃]
    simpa only [iteratedDeriv_one,Nat.reduceAdd] using h'.trans b'
  · obtain ⟨d,hd,h⟩ := H₂ a θ b x n t ha hθ hn
    have he : iteratedDeriv 2 f x=d := by
      rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
      exact hd.deriv
    rw [he]
    have h' := R43_normalize_signed_aux_bound τ s C₂ d 3 hτ hs hs' hC₂ h
    have b' : (2:ℝ)^3*C₂≤C := by unfold C; norm_num; linarith only [hC₀,hC₁,hC₃]
    exact h'.trans b'
  · obtain ⟨d,hd,h⟩ := H₃ a θ b x n t ha hθ hn
    have he : iteratedDeriv 3 f x=d := by
      rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,
        show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
      exact hd.deriv
    rw [he]
    have h' := R43_normalize_signed_aux_bound τ s C₃ d 4 hτ hs hs' hC₃ h
    have b' : (2:ℝ)^4*C₃≤C := by unfold C; norm_num; linarith only [hC₀,hC₁,hC₂]
    exact h'.trans b'

#print axioms R43_signed_aux_common_scale
end StrongMaximalEndpoint
