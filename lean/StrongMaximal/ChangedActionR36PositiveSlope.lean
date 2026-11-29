import StrongMaximal.ChangedActionR36PayoffDerivatives
import StrongMaximal.ChangedActionR36SmallTiltFloor
import StrongMaximal.ChangedActionR43PhysicalLaplace

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ENNReal

theorem R36_positive_shifted_density_le (a θ : ℝ) {p : ℕ} (hp : 9≤p)
    (ha : |a|≤3) (hθ : 0 ≤ θ) (hθ1 : θ≤1/12) (w : ℝ) :
    let t := p+3
    let S := tiltedStandardDeviation a θ t
    let r := (t:ℝ)*saddleMean a θ
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    R41_referenceDensity a t (r-w)≤(A*(R41_densityConst 0/S))*Real.exp (θ*w) := by
  intro t S r A
  have hk : 0 < p+2 := by omega
  have ht : θ < 1 := by linarith
  have he : R41_referenceDensity a t=R41_physicalDensity a 0 (p+2) := by
    cases p <;> rfl
  rw [he,R41_physicalDensity_independent a 0 θ (by norm_num) ht hk]
  unfold R41_physicalDensity
  have hS : ((p+2+1:ℕ):ℝ)*saddleMean a θ=r := rfl
  rw [hS,show r-w-r = -w by ring,show -θ*(r-w)= -θ*r+θ*w by ring,
    ← weightExp_mul,← mul_assoc,ENNReal.toReal_mul]
  rw [show (weightExp (θ*w)).toReal=Real.exp (θ*w) from ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have h := R41_density_uniform a θ hp ha hθ hθ1 0 (by norm_num) (-w)
  simp only [iteratedDeriv_zero,zero_add,pow_one] at h
  change A*Real.exp (θ*w)*actualCenteredTiltedDensity a θ (p+2) (-w) ≤ _
  calc
    _ ≤ A*Real.exp (θ*w)*(R41_densityConst 0/S) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (mul_nonneg (show 0 ≤ A from ENNReal.toReal_nonneg) (Real.exp_nonneg _))
    _ = _ := by ring

theorem R36_positive_slope_at_reachable (a μ θ : ℝ) {N p : ℕ} (hN : 0<N) (hp : 9≤p)
    (ha : 0 ≤ a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (hθ : 0 ≤ θ) (hθ1 : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) (z : ℝ) (hz : 0 ≤ z) :
    let t := p+3
    let S := tiltedStandardDeviation a θ t
    let r := (t:ℝ)*saddleMean a θ
    let v := fun x => (referencePayoff a N t x).toReal
    |deriv v (r-z)|/v (r-z) ≤
      (R41_densityConst 0/R41_zeroTiltFloorConst)*((θ+2/S)/(1-θ))*Real.exp (θ*z)+1/(N:ℝ) := by
  intro t S r v
  let f := R41_referenceDensity a t
  let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
  let B := centeredWeightedPayoff a θ N t 0
  let C := R41_densityConst 0/S
  let F := R41_zeroTiltFloorConst/(2+S*θ)
  have ht : θ < 1 := by linarith
  have hS : 0 < S := tiltedStandardDeviation_pos a θ (by unfold t; omega) ht
  have hA : 0 < A := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a θ ht).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a θ ht)) (weightExp_ne_top _))
  have hC : 0 ≤ C := by unfold C R41_densityConst; positivity
  have hF : 0 < F := by unfold F; positivity [R41_zeroTiltFloorConst_pos]
  have hi := R41_closed_tilt_payoff_floor a θ N (p:=p) (by omega) ha' hθ hθ1 hCut hSkew hErr
  have hB : B≠⊤ := R41_closed_tilt_payoff_finite a θ hN t ht
  have hi' := ENNReal.toReal_mono hB hi
  rw [ENNReal.toReal_ofReal hF.le] at hi'
  have e0 : v r=A*B.toReal := by
    unfold v A B
    rw [referencePayoff_centeredTilt a θ N t ht r,show r-(t:ℝ)*saddleMean a θ=0 by unfold r; ring,ENNReal.toReal_mul]
  have hvr : A*F ≤ v (r-z) := by
    have h := mul_le_mul_of_nonneg_left hi' hA.le
    change A*F ≤ A*B.toReal at h
    rw [← e0] at h
    exact h.trans (R36_reference_antitone_toReal a hN t (sub_le_self _ hz))
  have hD : R36_exponentialBackward f (r-z) ≤ A*C*Real.exp (θ*z)/(1-θ) := by
    rw [R43_backward_as_left_shift]
    let M := A*C*Real.exp (θ*z)
    have eI : (∫ u : ℝ in Ioi 0,M*Real.exp ((θ-1)*u))=M/(1-θ) := by
      rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : θ-1<0)]
      rw [mul_zero,Real.exp_zero,div_eq_mul_inv]
      have e : (-1:ℝ)*(θ-1)⁻¹=(1-θ)⁻¹ := by
        rw [show θ-1 = -(1-θ) by ring,inv_neg]
        ring
      rw [e]
      exact (div_eq_mul_inv M (1-θ)).symm
    rw [← eI]
    refine integral_mono_of_nonneg ?_
      ((integrableOn_exp_mul_Ioi (by linarith : θ-1<0) 0).const_mul M) ?_
    · exact Eventually.of_forall fun u => mul_nonneg (Real.exp_nonneg _)
        ((R41_referenceDensity_bounds ha t ((r-z)-u)).1)
    · filter_upwards with u
      have H := R36_positive_shifted_density_le a θ hp ha' hθ hθ1 (z+u)
      change f (r-(z+u)) ≤ A*C*Real.exp (θ*(z+u)) at H
      rw [show r-(z+u)=r-z-u by ring] at H
      refine (mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)).trans_eq ?_
      unfold M
      rw [show θ*(z+u)=θ*z+θ*u by ring,Real.exp_add]
      rw [show (θ-1)*u = -u+(θ*u) by ring,Real.exp_add]
      ring
  have hv := R36_actual_reference_deriv_relative a μ ha hμ hN (t:=t) (by unfold t; omega) (r-z)
  refine hv.trans (add_le_add ?_ le_rfl)
  have hV : 0 < v (r-z) := (R36_reference_toReal_finite a hN t (r-z)).1
  calc
    _ ≤ (A*C*Real.exp (θ*z)/(1-θ))/v (r-z) := div_le_div_of_nonneg_right hD hV.le
    _ ≤ (A*C*Real.exp (θ*z)/(1-θ))/(A*F) :=
      div_le_div_of_nonneg_left (by positivity [sub_pos.mpr ht]) (mul_pos hA hF) hvr
    _ = _ := by
      unfold C F
      field_simp [hA.ne',hS.ne',sub_ne_zero.mpr ht.ne',R41_zeroTiltFloorConst_pos.ne',
        show 2+S*θ ≠ 0 from ne_of_gt (by positivity)]
      <;> ring

#print axioms R36_positive_shifted_density_le
#print axioms R36_positive_slope_at_reachable
end StrongMaximalEndpoint
