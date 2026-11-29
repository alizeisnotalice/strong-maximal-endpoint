import StrongMaximal.ChangedActionR36LeftSaddle

namespace StrongMaximalEndpoint

theorem R36_quadratic_absorb_small_exp (z : ℝ) (hz : 0 ≤ z) :
    (1+z)^2≤8321*Real.exp (z/64) := by
  have h₀ : 1≤Real.exp (z/64) := Real.one_le_exp_iff.mpr (by positivity)
  have h₁ : z≤64*Real.exp (z/64) := by linarith only [Real.add_one_le_exp (z/64)]
  have hs : 0≤z/64 := by positivity
  have h₂ : z^2≤8192*Real.exp (z/64) := by
    have h := Real.pow_div_factorial_le_exp (x:=z/64) hs 2
    norm_num at h
    nlinarith only [h]
  nlinarith only [h₀,h₁,h₂]

/-- Translate the exact quadratic dependence on the saddle displacement into
one integrable exponential weight, preserving the length scale T. -/
theorem R36_reachable_quadratic_weight {T B z θ A₀ A₁ A₂ : ℝ}
    (hT : 0 < T) (hB : 0 ≤ B) (hz : 0 ≤ z) (hθ : θ≤3/64)
    (h₀ : 0 ≤ A₀) (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) :
    Real.exp (θ*z)*(A₂*(B+z/T)^2+A₁*(B+z/T)+A₀)≤
      (8321*(A₂*(B+1/T)^2+A₁*(B+1/T)+A₀))*Real.exp (z/16) := by
  let X := B+z/T
  let Y := B+1/T
  let C := A₂*Y^2+A₁*Y+A₀
  have hx : 0 ≤ X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hz₁ : 1≤1+z := by linarith
  have hL : X≤Y*(1+z) := by
    unfold X Y
    have h := mul_nonneg hB hz
    have d := one_div_pos.mpr hT
    rw [show z/T=(1/T)*z by ring]
    nlinarith only [h,d]
  have hL₂ : X^2≤(Y*(1+z))^2 :=
    pow_le_pow_left₀ hx hL 2
  have hL₁ : X≤Y*(1+z)^2 := hL.trans
    (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg z,hz]) hy)
  have hAtom : A₂*X^2+A₁*X+A₀≤C*(1+z)^2 := by
    have g₂ := mul_le_mul_of_nonneg_left hL₂ h₂
    have g₁ := mul_le_mul_of_nonneg_left hL₁ h₁
    have g₀ := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg z,hz] : (1:ℝ)≤(1+z)^2) h₀
    unfold C
    nlinarith only [g₀,g₁,g₂]
  change Real.exp (θ*z)*(A₂*X^2+A₁*X+A₀)≤8321*C*Real.exp (z/16)
  calc
    _ ≤ Real.exp (θ*z)*(C*(1+z)^2) := mul_le_mul_of_nonneg_left hAtom (Real.exp_nonneg _)
    _ ≤ Real.exp (θ*z)*(C*(8321*Real.exp (z/64))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (R36_quadratic_absorb_small_exp z hz) hC)
        (Real.exp_nonneg _)
    _ = (8321*C)*Real.exp (θ*z+z/64) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right hθ hz])) (by positivity)

#print axioms R36_reachable_quadratic_weight
end StrongMaximalEndpoint
