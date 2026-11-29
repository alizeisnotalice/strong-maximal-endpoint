import StrongMaximal.ChangedActionReferenceSource

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

/-- Physical payoff and the tilted density, with their identical tilt
factors explicitly cancelled at the saddle. -/
theorem R41_reference_saddle_ratio (a θ : ℝ) (N t : ℕ) (hθ : θ < 1)
    {r f g : ℝ} (hr : r = (t:ℝ)*saddleMean a θ)
    (hf : f = (actionMGF a θ ^ t * weightExp (-θ*r)).toReal*g) :
    f/(referencePayoff a N t r).toReal =
      g/(centeredWeightedPayoff a θ N t 0).toReal := by
  let A := actionMGF a θ ^ t * weightExp (-θ*r)
  have hA : A.toReal ≠ 0 := (ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a θ hθ).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a θ hθ))
      (weightExp_ne_top _))).ne'
  have hz : r-(t:ℝ)*saddleMean a θ = 0 := sub_eq_zero.mpr hr
  rw [referencePayoff_centeredTilt a θ N t hθ, hz, ENNReal.toReal_mul, hf]
  change (A.toReal*g)/(A.toReal*(centeredWeightedPayoff a θ N t 0).toReal) = _
  rw [mul_div_mul_left _ _ hA]

/-- Eq. (15) with the actual finite terminal payoff and actual tilted
density. The physical density identification and Poisson source are
explicit premises rather than implicit analytic assumptions. -/
theorem R41_equation15_actual_of_source (a θ : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p) (ha : |a| ≤ 3)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (horizon : p+3 ≤ N)
    (hCut : (16:ℝ)^6 ≤ ((p+3:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+3:ℕ):ℝ)*θ^2)
    (hSmall : 2*R41_millsValueConst ≤ ((p+3:ℕ):ℝ)*θ^2)
    {r f α β d M γ : ℝ}
    (hr : r = ((p+3:ℕ):ℝ)*saddleMean a θ)
    (hf : f = (actionMGF a θ ^ (p+3) * weightExp (-θ*r)).toReal *
      actualCenteredTiltedDensity a θ (p+2) 0)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hd : |d| ≤ M*θ) (hγ : α*β*f*d^2 ≤ γ) :
    let t := p+3
    α*(β*θ*(1-θ)*d^2) - (α*β*M^2*(1+2*R41_millsValueConst))*θ/(t:ℝ) ≤
      γ/(referencePayoff a N t r).toReal := by
  have hθ1 : θ < 1 := by linarith
  have hm := R41_mills_inverse_actual a θ hN hp ha hθ0 hθ hCut hSkew hErr hWidth hSmall
  dsimp only at hm ⊢
  rw [← R41_reference_saddle_ratio a θ N (p+3) hθ1 hr hf] at hm
  obtain ⟨hv0, hvfin⟩ := R41_referencePayoff_finite_pos a θ hN (p+3) r hθ0 hθ1
  apply R41_equation15_of_source (N:=N) (by positivity) hθ0 hθ1.le
    (by exact_mod_cast horizon) (ENNReal.toReal_pos hv0 hvfin) hα hβ _ hM hd hγ hm
  have hG : 0 ≤ R41_centerConst 1 := by unfold R41_centerConst; positivity [Real.pi_pos]
  have hB : 0 ≤ R41_densityConst 2 := by unfold R41_densityConst; positivity [Real.pi_pos]
  unfold R41_millsValueConst
  positivity [halfNormalFloor_pos]

/-- Lower scale for the exact coefficient; no Taylor remainder is used
here beyond the explicit saddle-displacement lower bound. -/
theorem R41_reference_scale_lower {β b₀ θ c d : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hb₀ : 0 ≤ b₀) (hβ : b₀ ≤ β) (hc : 0 ≤ c) (hd : c*θ ≤ d) :
    (11/12*b₀*c^2)*θ^3 ≤ β*θ*(1-θ)*d^2 := by
  have h0 : 0 ≤ c*θ := mul_nonneg hc hθ0
  have hd2 : (c*θ)^2 ≤ d^2 := pow_le_pow_left₀ h0 hd _
  have he : 0 ≤ 1-θ := by linarith
  calc
    _ = (b₀*θ*(11/12))*(c*θ)^2 := by ring
    _ ≤ (b₀*θ*(1-θ))*(c*θ)^2 := by gcongr; linarith
    _ ≤ (β*θ*(1-θ))*(c*θ)^2 := by gcongr
    _ ≤ (β*θ*(1-θ))*d^2 := mul_le_mul_of_nonneg_left hd2
      (mul_nonneg (mul_nonneg (hb₀.trans hβ) hθ0) he)

#print axioms R41_reference_saddle_ratio
#print axioms R41_equation15_actual_of_source
#print axioms R41_reference_scale_lower
end StrongMaximalEndpoint
