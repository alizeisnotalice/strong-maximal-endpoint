import StrongMaximal.ChangedActionR36TubeNumeric

namespace StrongMaximalEndpoint

set_option maxHeartbeats 1800000 in
/-- Both normalized remainders fit the same pre-existing summable source:
Jensen is at most log^4(T)/T^(3/2) and the squared action error is at most
log^6(T)/T^2. This lemma keeps log powers integral. -/
theorem R36_tube_monomials_summable (τ ρ L D : ℝ)
    (hτ : 1≤τ) (hρ : 0≤ρ) (hL : 1≤L) (hD : 1≤D)
    (hτρ : 1≤τ*ρ) (hLog : (τ*ρ)^2≤D*L) :
    τ^4*ρ^7≤D^4*L^6/τ^3 ∧
      (τ^2*ρ^4+τ^4*ρ^6)^2≤4*D^6*L^6/τ^3 := by
  have hτp : 0<τ := zero_lt_one.trans_le hτ
  have hLp : 0≤L := zero_le_one.trans hL
  have hDp : 0≤D := zero_le_one.trans hD
  let X := τ*ρ
  have hX : 0≤X := zero_le_one.trans hτρ
  have hX₇ : X^7≤X^8 := by
    have h := mul_le_mul_of_nonneg_left hτρ (pow_nonneg hX 7)
    unfold X at *
    nlinarith only [h]
  have hX₈ : X^8≤D^4*L^4 := by
    have h := pow_le_pow_left₀ (sq_nonneg X) hLog (4:ℕ)
    change (X^2)^4≤(D*L)^4 at h
    convert h using 1 <;> ring
  have hL₄ : L^4≤L^6 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hL (2:ℕ)
    have h := mul_le_mul_of_nonneg_left H (pow_nonneg hLp 4)
    nlinarith only [h]
  have h₁ : τ^4*ρ^7≤D^4*L^6/τ^3 := by
    apply (le_div_iff₀ (pow_pos hτp 3)).2
    have h := hX₇.trans (hX₈.trans (mul_le_mul_of_nonneg_left hL₄ (pow_nonneg hDp 4)))
    unfold X at h
    rw [mul_pow] at h
    nlinarith only [h]
  have hX₆ : X^6≤D^3*L^3 := by
    have h := pow_le_pow_left₀ (sq_nonneg X) hLog (3:ℕ)
    change (X^2)^3≤(D*L)^3 at h
    convert h using 1 <;> ring
  have hX₄ : X^4≤X^6 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ (2:ℕ)
    change (1:ℝ)^2≤X^2 at hh
    have h := mul_le_mul_of_nonneg_left hh (pow_nonneg hX 4)
    nlinarith only [h]
  have h₂ : τ^2*ρ^4+τ^4*ρ^6≤(2*D^3*L^3)/τ^2 := by
    apply (le_div_iff₀ (pow_pos hτp 2)).2
    have h₀ := hX₄.trans hX₆
    unfold X at hX₆ h₀
    rw [mul_pow] at hX₆ h₀
    nlinarith only [h₀,hX₆]
  have h₃ := pow_le_pow_left₀ (show 0≤τ^2*ρ^4+τ^4*ρ^6 by positivity) h₂ (2:ℕ)
  have h₄ : ((2*D^3*L^3)/τ^2)^2=4*D^6*L^6/τ^4 := by ring
  rw [h₄] at h₃
  have hp : τ^3≤τ^4 := by
    have h := mul_le_mul_of_nonneg_left hτ (pow_nonneg hτp.le 3)
    nlinarith only [h]
  exact ⟨h₁,h₃.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hτp 3) hp)⟩

#print axioms R36_tube_monomials_summable
end StrongMaximalEndpoint
