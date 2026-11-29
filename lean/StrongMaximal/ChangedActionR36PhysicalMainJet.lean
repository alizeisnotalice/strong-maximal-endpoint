import StrongMaximal.ChangedActionR36PositiveSlope

namespace StrongMaximalEndpoint
open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 1600000 in
/-- Quantitative physical first jet with one common nonnegative tilt for
every translated state, not a reselected saddle depending on the translation. -/
theorem R36_positive_shifted_density_derivative (a θ : ℝ) {p : ℕ} (hp : 9≤p)
    (ha : |a|≤3) (hθ : 0 ≤ θ) (hθ1 : θ≤1/12) (w : ℝ) :
    let t := p+3
    let S := tiltedStandardDeviation a θ t
    let r := (t:ℝ)*saddleMean a θ
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    let f := R41_referenceDensity a t
    DifferentiableAt ℝ f (r-w) ∧
      |deriv f (r-w)|≤A*Real.exp (θ*w)*
        (R41_densityConst 1/S^2+θ*(R41_densityConst 0/S)) := by
  intro t S r A f
  let g := actualCenteredTiltedDensity a θ (p+2)
  have hk : 0 < p+2 := by omega
  have ht : θ < 1 := by linarith
  have he : f=R41_physicalDensity a 0 (p+2) := by unfold f t; cases p <;> rfl
  rw [R41_physicalDensity_independent a 0 θ (by norm_num) ht hk] at he
  have e : f = (fun x => A*Real.exp (θ*(r-x))*g (x-r)) := by
    rw [he]
    funext x
    unfold R41_physicalDensity
    have hS : ((p+2+1:ℕ):ℝ)*saddleMean a θ=r := rfl
    rw [hS,show -θ*x = -θ*r+θ*(r-x) by ring,← weightExp_mul,← mul_assoc,ENNReal.toReal_mul]
    rw [show (weightExp (θ*(r-x))).toReal=Real.exp (θ*(r-x)) from ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hG : Differentiable ℝ g :=
    (actualCenteredTiltedDensity_higher_bound a θ p 1 (by omega) ha hθ hθ1).1.differentiable (by norm_num)
  have hx : (r-w)-r = -w := by ring
  have hw : r-(r-w)=w := by ring
  have hL := ((hasDerivAt_id (r-w)).const_sub r).const_mul θ
  have hL' := hL.exp.const_mul A
  have hR' : HasDerivAt (fun x => g (x-r)) (deriv g (-w)) (r-w) := by
    have hg : HasDerivAt g (deriv g (-w)) ((r-w)-r) := hx.symm ▸ (hG (-w)).hasDerivAt
    exact hg.comp_sub_const (r-w) r
  have hD : HasDerivAt f
      (A*Real.exp (θ*w)*(deriv g (-w)-θ*g (-w))) (r-w) := by
    rw [e]
    have H := hL'.mul hR'
    convert H using 1
    · rfl
    · change _ = A*(Real.exp (θ*(r-(r-w)))*(θ*(-1)))*g (r-w-r)+
        (A*Real.exp (θ*(r-(r-w))))*deriv g (-w)
      rw [hw,hx]
      ring
  refine ⟨hD.differentiableAt,?_⟩
  have h0 := R41_density_uniform a θ hp ha hθ hθ1 0 (by decide) (-w)
  have h1 := R41_density_uniform a θ hp ha hθ hθ1 1 (by decide) (-w)
  rw [hD.deriv,abs_mul,abs_of_nonneg (mul_nonneg (show 0 ≤ A from ENNReal.toReal_nonneg) (Real.exp_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (show 0 ≤ A from ENNReal.toReal_nonneg) (Real.exp_nonneg _))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hθ]
  exact add_le_add (by simpa only [iteratedDeriv_one,show 1+1=2 by decide] using h1)
    (mul_le_mul_of_nonneg_left (by simpa only [iteratedDeriv_zero,zero_add,pow_one] using h0) hθ)

#print axioms R36_positive_shifted_density_derivative
end StrongMaximalEndpoint
