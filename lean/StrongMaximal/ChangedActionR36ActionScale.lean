import StrongMaximal.ChangedActionR36SourceMonomials

namespace StrongMaximalEndpoint

/-- Normalize the actual perturbation of the reference action derivative by
the next physical density. The factor |b| must remain in the first term. -/
theorem R36_nonlinear_action_scale (A f τ ρ b W C D P Q k : ℝ)
    (hA : 0≤A) (hf : 0≤f) (hτ : 0≤τ) (hρ : 0≤ρ)
    (hC : 0≤C) (hD : 0≤D) (hP : 0≤P) (hQ : 0≤Q) (hk : 0≤k)
    (hW : W≤C) (hb : |b|≤ρ) (hAf : A≤D*τ*f)
    (hp : P≤C*τ*ρ^3) (hq : Q≤C*τ^3*ρ^6) :
    Real.exp W*(|b| *P+k*Q)*A ≤
      (Real.exp C*C*D*(1+k))*f*(τ^2*ρ^4+τ^4*ρ^6) := by
  have h₁ := mul_le_mul hb hp hP hρ
  have h₂ := mul_le_mul_of_nonneg_left hq hk
  have h₃ := add_le_add h₁ h₂
  have H₀ : 0≤|b| *P+k*Q := by positivity
  have H₁ : 0≤ρ*(C*τ*ρ^3)+k*(C*τ^3*ρ^6) := by positivity
  have H₂ := mul_le_mul (Real.exp_le_exp.mpr hW) h₃ H₀ (Real.exp_nonneg _)
  have H₃ := mul_le_mul H₂ hAf hA (mul_nonneg (Real.exp_nonneg _) H₁)
  have h₄ : 0≤Real.exp C*C*D*f*τ^2*ρ^4*k := by positivity
  have h₅ : 0≤Real.exp C*C*D*f*τ^4*ρ^6 := by positivity
  exact H₃.trans (by nlinarith only [h₄,h₅])

#print axioms R36_nonlinear_action_scale
end StrongMaximalEndpoint
