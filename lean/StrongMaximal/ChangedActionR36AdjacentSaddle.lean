import StrongMaximal.ChangedActionR36ShiftedPhysicalScore
import StrongMaximal.ChangedActionR36FarActionBound
import StrongMaximal.ChangedActionR36MgfReal

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ENNReal

theorem R36_actual_increment_real_mgf (a θ : ℝ) (ht : θ<1) :
    (∫ z : ℝ,Real.exp (θ*z) ∂incrementLaw a)=(actionMGF a θ).toReal := by
  have hi := R43_increment_exp_integrable a θ ht
  unfold actionMGF weightExp
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => Real.exp_nonneg _)]
  exact (ENNReal.toReal_ofReal (integral_nonneg fun z => Real.exp_nonneg _)).symm

set_option maxHeartbeats 2500000 in
/-- The adjacent-layer density is compared with the previous centered
density at one fixed signed tilt, retaining the actual likelihood. -/
theorem R36_actual_adjacent_density_center_error (a θ : ℝ) (n : ℕ)
    (ha : 0 ≤ a) (hY : |saddleMean a θ|≤5)
    (hθ : |θ|≤1/12) (hscaled : |(1-θ)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let y := saddleMean a θ
    let r := ((t+1:ℕ):ℝ)*y
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    let g := actualCenteredTiltedDensity a θ (n+15)
    |R41_referenceDensity a (t+1) r-A*(actionMGF a θ).toReal*g 0|≤
      (8*R41_doobMomentPolyConst*(2*R41_centerConst 1+R41_densityConst 2))*
        A/(T*Real.sqrt T) := by
  intro t T y r A g
  let S := Real.sqrt T
  let D := 2*R41_centerConst 1
  let E := 2*R41_densityConst 2
  let C := (D+E/2)/(T*S)*R41_doobMomentPolyConst
  let M := (actionMGF a θ).toReal
  let F := fun z : ℝ => Real.exp (θ*z)*(g (y-z)-g 0)
  have ht : θ<1 := by linarith only [(abs_le.mp hθ).2]
  have hT : 0 < T := by unfold T t; positivity
  have hS : 0 < S := Real.sqrt_pos.mpr hT
  have hD : 0 ≤ D := by unfold D R41_centerConst; positivity [Real.pi_pos]
  have hE : 0 ≤ E := by unfold E R41_densityConst; positivity
  have hC : 0 ≤ C := by unfold C; positivity [R41_doobMomentPolyConst_pos]
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  obtain ⟨hg,_,hD',hE'⟩ := R36_both_signed_centered_bounds a θ n hθ hscaled hCut hSkew hErr
  have hy : r=(T*y)+y := by unfold r T; push_cast; ring
  have e (z : ℝ) : R41_referenceDensity a t (r-z)=A*(Real.exp (θ*z)*g (y-z)) := by
    let u := z-y
    have H := R36_actual_density_shift_signed a θ (k:=n+15) (by omega) ht u
    simp only [show n+15+1=n+16 by omega] at H
    change R41_referenceDensity a t (T*y-u)=
      (actionMGF a θ^t*weightExp (-θ*(T*y))).toReal*Real.exp (θ*u)*g (-u) at H
    rw [show T*y-u=r-z by unfold u; rw [hy]; ring,show -u=y-z by unfold u; ring] at H
    rw [H]
    have eq : -θ*r+θ*z= -θ*(T*y)+θ*u := by rw [hy]; unfold u; ring
    unfold A
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul]
    simp only [weightExp,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have Hexp : Real.exp (-θ*(T*y))*Real.exp (θ*u)=Real.exp (-θ*r)*Real.exp (θ*z) := by
      rw [← Real.exp_add,← Real.exp_add,eq]
    calc
      _ = (actionMGF a θ^t).toReal*(Real.exp (-θ*(T*y))*Real.exp (θ*u))*g (y-z) := by ring
      _ = _ := by rw [Hexp]; ring
  have hPoly (z : ℝ) (hz : 0≤z) : |F z|≤C*Real.exp ((1/4:ℝ)*z) := by
    have hL := R41_quadratic_center_control hg (E/(T*S)) hE' (y-z)
    change |deriv g 0| ≤ D/(T*S) at hD'
    rw [sq_abs] at hL
    have hG : |g (y-z)-g 0|≤(D/(T*S))*|y-z|+(E/(T*S)/2)*(y-z)^2 :=
      hL.trans (by nlinarith only [mul_le_mul_of_nonneg_right hD' (abs_nonneg (y-z))])
    have hx₁ := R41_centered_pow_exp8 hY hz 1 (by norm_num)
    have hx₂ := R41_centered_pow_exp8 hY hz 2 (by norm_num)
    rw [pow_one] at hx₁
    rw [sq_abs] at hx₂
    have hq : |g (y-z)-g 0|≤C*Real.exp (z/8) := by
      refine hG.trans ?_
      have H := add_le_add (mul_le_mul_of_nonneg_left hx₁ (by positivity : 0≤D/(T*S)))
        (mul_le_mul_of_nonneg_left hx₂ (by positivity : 0≤E/(T*S)/2))
      exact H.trans_eq (by unfold C; ring)
    have hθ' := (abs_le.mp hθ).2
    have hExp : Real.exp (θ*z)≤Real.exp (z/8) := Real.exp_le_exp.mpr (by
      have H := mul_le_mul_of_nonneg_right (hθ'.trans (show (1/12:ℝ)≤1/8 by norm_num)) hz
      linarith only [H])
    unfold F
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (z/8)*(C*Real.exp (z/8)) := mul_le_mul hExp hq (abs_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [show (1/4:ℝ)*z=z/8+z/8 by ring,Real.exp_add]; ring
  have hFm : Measurable F := by
    have H := (hg.continuous.comp (by fun_prop : Continuous (fun z : ℝ => y-z))).measurable
    unfold F
    exact (by fun_prop : Measurable (fun z : ℝ => Real.exp (θ*z))).mul (H.sub_const _)
  have hi := tiltedIncrement_expGrowth_integrable a 0 C ha le_rfl (by norm_num) hC F hFm hPoly
  have hB := tiltedIncrement_expGrowth_integral_abs_le a 0 C ha le_rfl (by norm_num) hC F hFm hPoly
  rw [R41_tiltedIncrement_zero] at hi hB
  have hEint := (R43_increment_exp_integrable a θ ht).mul_const (g 0)
  have eStep : R41_referenceDensity a (t+1) r=A*((∫ z,F z ∂incrementLaw a)+M*g 0) := by
    rw [R41_referenceDensity_step a (by unfold t; omega) r]
    simp_rw [e]
    have hM : M*g 0=(∫ z,Real.exp (θ*z)*g 0 ∂incrementLaw a) := by
      unfold M
      rw [integral_mul_const,R36_actual_increment_real_mgf a θ ht]
    rw [integral_const_mul,hM]
    have hInt := integral_add hi hEint
    rw [← hInt]
    apply congrArg (fun u : ℝ => A*u)
    apply integral_congr_ae
    filter_upwards with z
    unfold F
    ring
  rw [eStep,show A*((∫ z,F z ∂incrementLaw a)+M*g 0)-A*M*g 0=A*(∫ z,F z ∂incrementLaw a) by ring,
    abs_mul,abs_of_nonneg hA]
  exact (mul_le_mul_of_nonneg_left hB hA).trans_eq (by unfold C D E S; ring)

#print axioms R36_actual_adjacent_density_center_error
end StrongMaximalEndpoint
