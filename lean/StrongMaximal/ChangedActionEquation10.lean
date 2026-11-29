import StrongMaximal.ChangedActionActualCoefficients

open MeasureTheory
open scoped ENNReal
namespace StrongMaximalEndpoint

/-- R41 equation (10) for the actual finite-terminal reference payoff. The
constant in the O(θ/t) error is independent of the terminal parameter N.
The explicit horizon gates ensure the uniform lower bound on the denominator. -/
theorem R41_equation10_actual (a c θ μ K₀ K : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (ha : 0 ≤ a) (ha3 : a ≤ 3) (hc : 0 ≤ c)
    (hμ : 0 ≤ μ) (hroot : μ = 1 + Real.exp (-μ))
    (hK₀ : 0 ≤ K₀) (hK : 0 ≤ K)
    (hNear : |a-μ| ≤ K₀*θ) (hChange : |c-a| ≤ K*θ)
    (hCut : (16:ℝ)^6 ≤ ((p+4:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+4:ℕ):ℝ)*θ^2) :
    let t := p+3
    let x := ((t+1:ℕ):ℝ)*saddleMean a θ
    ∃ e : ℝ,
      |e| ≤ ((2*(K₀+K+3)+15*changedActionMomentConst)*R41_payoffConst*K)*θ/(t:ℝ) ∧
      ((∫⁻ z, referencePayoff a N t (x-z) ∂incrementLaw c) /
        referencePayoff a N (t+1) x).toReal =
        (actionMGF c θ/actionMGF a θ).toReal*(1+e) := by
  let t := p+3
  let H := normalizedTiltedPayoff a θ N t
  let L := R41_payoffConst
  let D := K₀+K+3
  have ha' : |a| ≤ 3 := by rwa [abs_of_nonneg ha]
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by dsimp [t]; omega)
  have ht2 : ((p+4:ℕ):ℝ) ≤ 2*(t:ℝ) := by
    exact_mod_cast (show p+4 ≤ 2*t by dsimp [t]; omega)
  have hθ2 : θ^2 ≤ θ := by
    have h := mul_le_mul_of_nonneg_right (show θ ≤ 1 by linarith) hθ0.le
    nlinarith only [h]
  have htθ : 1 ≤ (t:ℝ)*θ := by
    have h1 := mul_le_mul_of_nonneg_left hθ2 (Nat.cast_nonneg (α:=ℝ) (p+4))
    have h2 := mul_le_mul_of_nonneg_right ht2 hθ0.le
    linarith only [hWidth,h1,h2]
  have hA0 : |(1-θ)*a-μ| ≤ (K₀+3)*θ := by
    rw [show (1-θ)*a-μ = (a-μ) + -(θ*a) by ring]
    have hb := mul_le_mul_of_nonneg_left ha3 hθ0.le
    have h := abs_add_le (a-μ) (-(θ*a))
    rw [abs_neg,abs_of_nonneg (mul_nonneg hθ0.le ha)] at h
    linarith only [hNear,h,hb]
  have hA : |(1-θ)*a-μ| ≤ D*θ := hA0.trans (by
    unfold D
    exact mul_le_mul_of_nonneg_right (by linarith) hθ0.le)
  have hC : |(1-θ)*c-μ| ≤ D*θ := by
    rw [show (1-θ)*c-μ = ((1-θ)*a-μ)+(1-θ)*(c-a) by ring]
    have h := abs_add_le ((1-θ)*a-μ) ((1-θ)*(c-a))
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-θ)] at h
    have ht := mul_le_mul_of_nonneg_right (show 1-θ ≤ 1 by linarith) (abs_nonneg (c-a))
    unfold D
    linarith only [h,hA0,hChange,ht]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := R41_actual_payoff_rates a θ hN hp ha' hθ0 hθ hCut hSkew hErr hWidth
  exact R41_near_action_factor a c θ hN t ht htθ hθ0 hθ ha ha3 hc
    μ D K L _ _ _ (L/(t:ℝ)^2) hμ hroot (by unfold D; positivity) hK
    R41_payoffConst_nonneg hA hC hChange
    (div_nonneg R41_payoffConst_nonneg (sq_nonneg _)) h₁ h₂ h₃ le_rfl h₄

#print axioms R41_equation10_actual
end StrongMaximalEndpoint
