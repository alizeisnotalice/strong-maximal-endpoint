import StrongMaximal.ChangedActionR36TubeNumeric

namespace StrongMaximalEndpoint

set_option maxHeartbeats 3300000 in
/-- Convert the three explicit Poisson potential budget expressions to their
common tube scales. The harmonic term consumes the bound H ≤ D τ²ρ². -/
theorem R36_potential_likelihood_numeric (τ ρ D P J H B F₀ F₁ F₂ G₀ G₁ G₂ : ℝ)
    (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hτρ : 1≤τ*ρ) (hD₁ : 1 ≤ D)
    (hP : 0 ≤ P) (hJ : 0 ≤ J) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hf₀ : 0 ≤ F₀) (hf₁ : 0 ≤ F₁) (hf₂ : 0 ≤ F₂)
    (hg₀ : 0 ≤ G₀) (hg₁ : 0 ≤ G₁) (hg₂ : 0 ≤ G₂)
    (hp : P≤D) (hj : J≤τ^2*ρ^2) (hh : H≤D*τ^2*ρ^2) (hb : B≤D*ρ)
    (hf0 : F₀≤D/τ) (hf1 : F₁≤D*ρ/τ) (hf2 : F₂≤D*ρ^2/τ)
    (hg0 : G₀≤D/τ) (hg1 : G₁≤D*ρ/τ) (hg2 : G₂≤D*ρ^2/τ) :
    let E₀ := P*(τ^2*F₀*B^2+G₀*H)+J*F₀
    let E₁ := P*(τ^2*F₁*B^2+2*F₀*B+G₁*H)+J*F₁
    let E₂ := P*(τ^2*F₂*B^2+4*F₁*B+2*F₀/τ^2+G₂*H)+J*F₂
    let C := D^4+5*D^3+3*D^2
    E₀≤C*τ*ρ^2 ∧ E₁≤C*τ*ρ^3 ∧ E₂≤C*τ*ρ^4 := by
  intro E₀ E₁ E₂ C
  have hD : 0≤D := zero_le_one.trans hD₁
  have hτρ₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ (2:ℕ)
  have hτρ₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ (4:ℕ)
  have ht₂ := sq_pos_of_pos hτ
  have hb₂ := pow_le_pow_left₀ hB hb (2:ℕ)
  have hn (k : ℕ) : 0≤D*ρ^k/τ := by positivity
  have f (Q : ℝ) (k : ℕ) (hQ : 0 ≤ Q) (hQu : Q≤D*ρ^k/τ) :
      τ^2*Q*B^2≤D^3*τ*ρ^(k+2) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hQu ht₂.le) hb₂ (sq_nonneg _)
      (mul_nonneg ht₂.le (hn k))
    refine h.trans_eq ?_
    rw [pow_add]
    field_simp [hτ.ne'] <;> ring
  have g (Q : ℝ) (k : ℕ) (hQ : Q≤D*ρ^k/τ) :
      Q*H≤D^2*τ*ρ^(k+2) := by
    refine (mul_le_mul hQ hh hH (hn k)).trans_eq ?_
    rw [pow_add]
    field_simp [hτ.ne'] <;> ring
  have j (Q : ℝ) (k : ℕ) (hQ : 0 ≤ Q) (hQu : Q≤D*ρ^k/τ) :
      J*Q≤D^2*τ*ρ^(k+2) := by
    refine (mul_le_mul hj hQu hQ (by positivity)).trans ?_
    rw [pow_add]
    have he : τ^2*ρ^2*(D*ρ^k/τ)=D*τ*(ρ^k*ρ^2) := by
      field_simp [hτ.ne'] <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (show D*τ≤D^2*τ by
      have hDmul := mul_le_mul_of_nonneg_right (show 1≤D from hD₁) (mul_nonneg hD hτ.le)
      nlinarith only [hDmul]) (by positivity)
  have f₀ := f F₀ 0 hf₀ (by simpa using hf0)
  have f₁ := f F₁ 1 hf₁ (by simpa using hf1)
  have f₂ := f F₂ 2 hf₂ hf2
  have g₀ := g G₀ 0 (by simpa using hg0)
  have g₁ := g G₁ 1 (by simpa using hg1)
  have g₂ := g G₂ 2 hg2
  have j₀ := j F₀ 0 hf₀ (by simpa using hf0)
  have j₁ := j F₁ 1 hf₁ (by simpa using hf1)
  have j₂ := j F₂ 2 hf₂ hf2
  norm_num at f₀ f₁ f₂ g₀ g₁ g₂ j₀ j₁ j₂
  have hFB (Q : ℝ) (k : ℕ) (hQ : Q ≤ D*ρ^k/τ) :
      Q*B≤D^2*τ*ρ^(k+3) := by
    refine (mul_le_mul hQ hb hB (hn k)).trans ?_
    have h := mul_le_mul_of_nonneg_left hτρ₂ (show 0≤D^2*ρ^k*ρ by positivity)
    rw [show (D*ρ^k/τ)*(D*ρ)=(D*ρ^k*(D*ρ))/τ by ring]
    apply (div_le_iff₀ hτ).2
    rw [pow_add]
    rw [mul_pow] at h
    rw [pow_succ ρ 2]
    nlinarith only [h]
  have hfb₀ := hFB F₀ 0 (by simpa using hf0)
  have hfb₁ := hFB F₁ 1 (by simpa using hf1)
  norm_num at hfb₀ hfb₁
  have hdiv : F₀/τ^2≤D*τ*ρ^4 := by
    refine (div_le_div_of_nonneg_right hf0 ht₂.le).trans ?_
    rw [div_div]
    apply (div_le_iff₀ (mul_pos hτ ht₂)).2
    have h := mul_le_mul_of_nonneg_left hτρ₄ hD
    rw [mul_pow] at h
    nlinarith only [h]
  have hS₀ : τ^2*F₀*B^2+G₀*H≤(D^3+D^2)*τ*ρ^2 := by nlinarith only [f₀,g₀]
  have hS₁ : τ^2*F₁*B^2+2*F₀*B+G₁*H≤(D^3+3*D^2)*τ*ρ^3 := by
    nlinarith only [f₁,g₁,hfb₀]
  have hS₂ : τ^2*F₂*B^2+4*F₁*B+2*F₀/τ^2+G₂*H≤(D^3+5*D^2+2*D)*τ*ρ^4 := by
    rw [mul_div_assoc]
    nlinarith only [f₂,g₂,hfb₁,hdiv]
  have h₀ := mul_le_mul hp hS₀ (show 0≤τ^2*F₀*B^2+G₀*H by positivity) hD
  have h₁ := mul_le_mul hp hS₁ (show 0≤τ^2*F₁*B^2+2*F₀*B+G₁*H by positivity) hD
  have h₂ := mul_le_mul hp hS₂ (show 0≤τ^2*F₂*B^2+4*F₁*B+2*F₀/τ^2+G₂*H by positivity) hD
  have h₃ : 0≤D^3*τ*ρ^2 := by positivity
  have h₄ : 0≤D^2*τ*ρ^2 := by positivity
  have h₅ : 0≤D^3*τ*ρ^3 := by positivity
  have h₆ : 0≤D^2*τ*ρ^3 := by positivity
  exact ⟨by unfold E₀ C; nlinarith only [h₀,j₀,h₃,h₄],
    by unfold E₁ C; nlinarith only [h₁,j₁,h₅,h₆],
    by unfold E₂ C; nlinarith only [h₂,j₂]⟩

#print axioms R36_potential_likelihood_numeric
end StrongMaximalEndpoint
