import StrongMaximal.ChangedActionR36PhysicalMainJet
import StrongMaximal.ChangedActionSignedTiltRescale

namespace StrongMaximalEndpoint
open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 1600000 in
/-- Quantitative physical first jet with one common signed tilt for
every translated state, not a reselected saddle depending on the translation. -/
theorem R36_signed_shifted_density_derivative (a θ : ℝ) {p : ℕ} (hp : 9≤p)
    (ha : |(1-θ)*a|≤3) (ht : θ<1) (w : ℝ) :
    let t := p+3
    let S := tiltedStandardDeviation ((1-θ)*a) 0 t
    let r := (t:ℝ)*saddleMean a θ
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    let f := R41_referenceDensity a t
    DifferentiableAt ℝ f (r-w) ∧
      |deriv f (r-w)|≤A*Real.exp (θ*w)*
        ((1-θ)^2*(R41_densityConst 1/S^2)+|θ| *((1-θ)*(R41_densityConst 0/S))) := by
  intro t S r A f
  let g := actualCenteredTiltedDensity a θ (p+2)
  have hk : 0 < p+2 := by omega
  have he : f=R41_physicalDensity a 0 (p+2) := by unfold f t; cases p <;> rfl
  rw [R41_physicalDensity_independent a 0 θ (by norm_num) ht hk] at he
  have e : f = (fun x => A*Real.exp (θ*(r-x))*g (x-r)) := by
    rw [he]
    funext x
    unfold R41_physicalDensity
    have hS : ((p+2+1:ℕ):ℝ)*saddleMean a θ=r := rfl
    rw [hS,show -θ*x = -θ*r+θ*(r-x) by ring,← weightExp_mul,← mul_assoc,ENNReal.toReal_mul]
    rw [show (weightExp (θ*(r-x))).toReal=Real.exp (θ*(r-x)) from ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  let b := (1-θ)*a
  let gb := actualCenteredTiltedDensity b 0 (p+2)
  have h0θ : (0:ℝ)≤1/12 := by norm_num
  have hGb : ContDiff ℝ 1 gb :=
    (actualCenteredTiltedDensity_higher_bound b 0 p 1 (by omega) ha le_rfl h0θ).1
  have hG : Differentiable ℝ g :=
    (R43_signed_centered_smooth a θ hk ht hGb).differentiable (by norm_num)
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
  have hS : 0 < 1-θ := sub_pos.mpr ht
  have hB0 := R41_density_uniform b 0 hp ha le_rfl h0θ 0 (by decide) ((1-θ)*(-w))
  have hB1 := R41_density_uniform b 0 hp ha le_rfl h0θ 1 (by decide) ((1-θ)*(-w))
  have h0 : |g (-w)|≤(1-θ)*(R41_densityConst 0/S) := by
    unfold g
    rw [R43_signed_centered_density_rescale a θ (-w) hk ht,abs_mul,abs_of_pos hS]
    exact mul_le_mul_of_nonneg_left (by simpa only [iteratedDeriv_zero,zero_add,pow_one] using hB0) hS.le
  have h1 : |deriv g (-w)|≤(1-θ)^2*(R41_densityConst 1/S^2) := by
    have h := R43_signed_centered_deriv_rescale a θ (-w) hk ht hGb
    simp only [iteratedDeriv_one,show (1:ℕ)+1=2 by decide] at h hB1
    change deriv g (-w)=_ at h
    rw [h,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hB1 (sq_nonneg _)
  rw [hD.deriv,abs_mul,abs_of_nonneg (mul_nonneg (show 0 ≤ A from ENNReal.toReal_nonneg) (Real.exp_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (show 0 ≤ A from ENNReal.toReal_nonneg) (Real.exp_nonneg _))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h0 (abs_nonneg θ))

theorem R36_signed_shifted_density_value (a θ : ℝ) {p : ℕ} (hp : 9≤p)
    (ha : |(1-θ)*a|≤3) (ht : θ<1) (w : ℝ) :
    let t := p+3
    let S := tiltedStandardDeviation ((1-θ)*a) 0 t
    let r := (t:ℝ)*saddleMean a θ
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    let f := R41_referenceDensity a t
    |f (r-w)|≤A*Real.exp (θ*w)*((1-θ)*(R41_densityConst 0/S)) := by
  intro t S r A f
  have hk : 0 < p+2 := by omega
  have he : f=R41_physicalDensity a 0 (p+2) := by unfold f t; cases p <;> rfl
  rw [R41_physicalDensity_independent a 0 θ (by norm_num) ht hk] at he
  rw [he]
  unfold R41_physicalDensity
  have hR : ((p+2+1:ℕ):ℝ)*saddleMean a θ=r := rfl
  rw [hR,show r-w-r = -w by ring,show -θ*(r-w) = -θ*r+θ*w by ring,
    ← weightExp_mul,← mul_assoc,ENNReal.toReal_mul]
  rw [show (weightExp (θ*w)).toReal=Real.exp (θ*w) from ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  change |A*Real.exp (θ*w)*actualCenteredTiltedDensity a θ (p+2) (-w)| ≤ _
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hS : 0 < 1-θ := sub_pos.mpr ht
  rw [R43_signed_centered_density_rescale a θ (-w) hk ht,abs_mul,abs_of_nonneg (mul_nonneg hA (Real.exp_nonneg _)),
    abs_mul,abs_of_pos hS]
  have h := R41_density_uniform ((1-θ)*a) 0 hp ha le_rfl (by norm_num) 0 (by decide) ((1-θ)*(-w))
  simp only [iteratedDeriv_zero,zero_add,pow_one] at h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hS.le) (mul_nonneg hA (Real.exp_nonneg _))

#print axioms R36_signed_shifted_density_derivative
#print axioms R36_signed_shifted_density_value
end StrongMaximalEndpoint
