import StrongMaximal.ChangedActionR43ActualLeftMills
import StrongMaximal.ActionTiltClosed

namespace StrongMaximalEndpoint
open scoped ContDiff

theorem R43_signed_saddle_rate_one (a θ : ℝ) (hθ : θ<1) :
    (1-θ)*saddleMean a θ=saddleMean ((1-θ)*a) 0 := by
  have h : 1-θ≠0 := (sub_pos.mpr hθ).ne'
  have hp : tiltedActionP a θ=actionP ((1-θ)*a) := tiltedActionP_closed a θ
  unfold saddleMean
  rw [hp,show tiltedActionP ((1-θ)*a) 0=actionP ((1-θ)*a) by simp [tiltedActionP,actionP]]
  simp only [sub_zero,inv_one]
  rw [mul_add,mul_inv_cancel₀ h,mul_assoc]

/-- Signed tilt is exactly reducible to zero tilt of the scaled action. -/
theorem R43_signed_centered_density_rescale (a θ x : ℝ) {k : ℕ} (hk : 0<k) (hθ : θ<1) :
    actualCenteredTiltedDensity a θ k x =
      (1-θ)*actualCenteredTiltedDensity ((1-θ)*a) 0 k ((1-θ)*x) := by
  rw [R41_actualCenteredDensity_mixed a θ hk hθ,
    R41_actualCenteredDensity_mixed ((1-θ)*a) 0 hk (by norm_num)]
  have hp : tiltedActionP a θ=actionP ((1-θ)*a) := tiltedActionP_closed a θ
  have hq : tiltedActionP ((1-θ)*a) 0=actionP ((1-θ)*a) := by simp [tiltedActionP,actionP]
  unfold R41_auxPhysicalDensity
  simp only [hp,hq,sub_zero,one_mul]
  have e : (1-θ)*(x+((k+1:ℕ):ℝ)*saddleMean a θ) =
      (1-θ)*x+((k+1:ℕ):ℝ)*saddleMean ((1-θ)*a) 0 := by
    rw [← R43_signed_saddle_rate_one a θ hθ]
    ring
  rw [e]

theorem R43_signed_centered_deriv_rescale (a θ x : ℝ) {k j : ℕ} (hk : 0<k) (hθ : θ<1)
    (hG : ContDiff ℝ j (actualCenteredTiltedDensity ((1-θ)*a) 0 k)) :
    iteratedDeriv j (actualCenteredTiltedDensity a θ k) x =
      (1-θ)^(j+1)*iteratedDeriv j (actualCenteredTiltedDensity ((1-θ)*a) 0 k) ((1-θ)*x) := by
  let s := 1-θ
  let g := actualCenteredTiltedDensity ((1-θ)*a) 0 k
  have he : actualCenteredTiltedDensity a θ k = fun x => s*g (s*x) :=
    funext fun x => R43_signed_centered_density_rescale a θ x hk hθ
  rw [he,iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hG s]
  simp only [Pi.mul_apply,Function.comp_apply,pow_succ]
  ring

theorem R43_signed_centered_smooth (a θ : ℝ) {k j : ℕ} (hk : 0<k) (hθ : θ<1)
    (hG : ContDiff ℝ j (actualCenteredTiltedDensity ((1-θ)*a) 0 k)) :
    ContDiff ℝ j (actualCenteredTiltedDensity a θ k) := by
  rw [show actualCenteredTiltedDensity a θ k = fun x => (1-θ)*
      actualCenteredTiltedDensity ((1-θ)*a) 0 k ((1-θ)*x) from
    funext fun x => R43_signed_centered_density_rescale a θ x hk hθ]
  exact contDiff_const.mul (hG.comp (show ContDiff ℝ j (fun x : ℝ => (1-θ)*x) by fun_prop))

#print axioms R43_signed_centered_density_rescale
#print axioms R43_signed_centered_deriv_rescale
end StrongMaximalEndpoint
