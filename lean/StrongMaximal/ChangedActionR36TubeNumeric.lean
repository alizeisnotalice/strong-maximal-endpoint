import StrongMaximal.ChangedActionR36LikelihoodJensen

namespace StrongMaximalEndpoint

set_option maxHeartbeats 3000000 in
/-- Calibration of nonlinear jets from the signed likelihood budgets.
Write T = τ² and use 1/τ ≤ ρ along the central tube. -/
theorem R36_nonlinear_likelihood_numeric (E₀ E₁ E₂ B₁ B₂ W R N C τ ρ : ℝ)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hτ : 0 < τ) (hρ : 0 ≤ ρ)
    (hτN : τ^2≤N) (hτρ : 1≤τ*ρ) (hsmall : τ^2*ρ^3≤1)
    (h₀ : E₀≤C*τ*ρ^2) (h₁ : E₁≤C*τ*ρ^3) (h₂ : E₂≤C*τ*ρ^4)
    (hb₁ : B₁≤C/τ) (hb₂ : B₂≤C/τ)
    (hw : W≤C*τ^2*ρ^3) (hr : R≤C*τ*ρ) :
    let L := E₁+W*B₁+E₀/N
    let P := W^2*B₁+W*E₀/N+E₁
    let Q := W^2*B₂+E₂+R*L^2
    L≤(2*C+C^2)*τ*ρ^3 ∧
      P≤(C+C^2+C^3)*τ*ρ^3 ∧
      Q≤(C+C^3+C*(2*C+C^2)^2)*τ^3*ρ^6 := by
  intro L P Q
  have hN : 0 < N := (sq_pos_of_pos hτ).trans_le hτN
  have hr1 : ρ≤1 := by
    have H := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ (2:ℕ)) hρ
    nlinarith only [H,hsmall]
  have hws : W≤C := hw.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsmall hC])
  have hinv : E₀/N≤C*τ*ρ^3 := by
    have hτσ : τ^2*ρ≥1 := by
      have ht1 := mul_le_mul_of_nonneg_left hr1 hτ.le
      nlinarith only [ht1,hτρ,mul_le_mul_of_nonneg_left hτρ hτ.le]
    have hNρ := mul_le_mul_of_nonneg_right hτN hρ
    apply (div_le_iff₀ hN).2
    exact h₀.trans (by
      have h := mul_le_mul_of_nonneg_left (hτσ.trans hNρ) (show 0≤C*τ*ρ^2 by positivity)
      nlinarith only [h])
  have hwB : W*B₁≤C^2*τ*ρ^3 := by
    refine (mul_le_mul hw hb₁ hB₁ (by positivity)).trans_eq ?_
    field_simp [hτ.ne']
  have hL : L≤(2*C+C^2)*τ*ρ^3 := by unfold L; nlinarith only [h₁,hwB,hinv]
  have hp : W^2*B₁≤C^3*τ*ρ^3 := by
    have h := mul_le_mul hws hwB (mul_nonneg hW hB₁) hC
    nlinarith only [h]
  have hp' : W*E₀/N≤C^2*τ*ρ^3 := by
    have h := mul_le_mul hws hinv (div_nonneg hE₀ hN.le) hC
    rw [← mul_div_assoc] at h
    nlinarith only [h]
  have hq : W^2*B₂≤C^3*τ^3*ρ^6 := by
    refine (mul_le_mul (pow_le_pow_left₀ hW hw (2:ℕ)) hb₂ hB₂
      (sq_nonneg _)).trans_eq ?_
    field_simp [hτ.ne'] <;> ring
  have hq' : E₂≤C*τ^3*ρ^6 := h₂.trans (by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ (2:ℕ))
      (show 0≤C*τ*ρ^4 by positivity)
    nlinarith only [h])
  have hL₀ : 0 ≤ L := by unfold L; positivity
  have hq'' : R*L^2≤(C*(2*C+C^2)^2)*τ^3*ρ^6 := by
    have H := mul_le_mul hr (pow_le_pow_left₀ hL₀ hL (2:ℕ)) (sq_nonneg _) (by positivity)
    have e := mul_le_mul_of_nonneg_left hr1
      (show 0≤(C*(2*C+C^2)^2)*τ^3*ρ^6 by positivity)
    nlinarith only [H,e]
  exact ⟨hL, by unfold P; nlinarith only [hp,hp',h₁],
    by unfold Q; nlinarith only [hq,hq',hq'']⟩

#print axioms R36_nonlinear_likelihood_numeric
end StrongMaximalEndpoint
