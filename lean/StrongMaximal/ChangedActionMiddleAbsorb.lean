import StrongMaximal.ChangedActionBellmanMiddle
import StrongMaximal.ChangedActionMGFMiddle

namespace StrongMaximalEndpoint

/-- A reusable absorption for the five actual error scales in the
middle band. All constraints are scalar and uniform in the horizon. -/
theorem R41_middle_absorb {X q d θ T C : ℝ}
    (hq : 0<q) (hC : 0≤C) (hθ : 0<θ) (hx : θ≤d) (hθ1 : θ≤1) (hT : 0<T)
    (hD : 8*C*θ≤q*d) (hS : 8*C*θ≤q) (hW : 8*C/q≤T*θ^2)
    (hX : X≤ -q*θ*d^2+C*(θ^3+θ^2*d+θ^2*d^2+d^2/(T*θ)+θ^4)) :
    X≤ -(q/4)*θ*d^2 := by
  have hd : 0<d := hθ.trans_le hx
  have u₂ : C*(θ^2*d)≤q/8*θ*d^2 := by
    have H := mul_le_mul_of_nonneg_right hD (show 0≤θ*d by positivity)
    nlinarith only [H]
  have u₁ : C*θ^3≤q/8*θ*d^2 := by
    have H := mul_le_mul_of_nonneg_left hx (show 0≤C*θ^2 by positivity)
    nlinarith only [H,u₂]
  have u₃ : C*(θ^2*d^2)≤q/8*θ*d^2 := by
    have H := mul_le_mul_of_nonneg_right hS (show 0≤θ*d^2 by positivity)
    nlinarith only [H]
  have u₄ : C*(d^2/(T*θ))≤q/8*θ*d^2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hT hθ)).mpr
    have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp hW) (sq_nonneg d)
    nlinarith only [H]
  have u₅ : C*θ^4≤q/8*θ*d^2 := by
    have H := mul_le_mul_of_nonneg_left hθ1 (show 0≤C*θ^3 by positivity)
    nlinarith only [H,u₁]
  have hN : 0≤q*θ*d^2 := by positivity
  nlinarith only [hX,u₁,u₂,u₃,u₄,u₅,hN]

#print axioms R41_middle_absorb
end StrongMaximalEndpoint
