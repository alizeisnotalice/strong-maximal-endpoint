import StrongMaximal.ChangedActionSaddleJet
import StrongMaximal.ChangedActionPhaseSaddle

namespace StrongMaximalEndpoint
open Set Filter
open scoped Topology ContDiff

theorem R41_optimal_actionP (μ : ℝ) (hμ : μ=1+Real.exp (-μ)) :
    0<μ ∧ actionP μ=(μ-1)/μ ∧ 1-actionP μ=μ⁻¹ := by
  have hp : 0<μ-1 := by have H := Real.exp_pos (-μ); linarith
  have hm : 0<μ := by linarith
  have he : Real.exp μ*(μ-1)=1 := by
    rw [show μ-1=Real.exp (-μ) by linarith,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hE : Real.exp μ=(μ-1)⁻¹ := (eq_inv_of_mul_eq_one_left he)
  have e : actionP μ=(μ-1)/μ := by unfold actionP; rw [hE]; field_simp; ring
  exact ⟨hm,e,by rw [e]; field_simp; ring⟩

theorem R41_actionP_deriv_action (a : ℝ) :
    HasDerivAt actionP (-(actionP a*(1-actionP a))) a := by
  have h := ((Real.hasDerivAt_exp a).const_add 1).inv (by positivity : 1+Real.exp a≠0)
  convert h using 1
  · rfl
  · unfold actionP
    field_simp
    ring

noncomputable def R41_zeroTiltMeanFirstAction (a : ℝ) : ℝ :=
  actionP a-a*(actionP a*(1-actionP a))

theorem R41_zeroTiltMean_action_deriv (a : ℝ) :
    HasDerivAt (fun a => saddleMean a 0) (R41_zeroTiltMeanFirstAction a) a := by
  have h := ((hasDerivAt_id a).mul (R41_actionP_deriv_action a)).const_add 1
  convert h using 1
  · funext z
    simp [saddleMean,tiltedActionP,actionP]
  · unfold R41_zeroTiltMeanFirstAction
    simp only [id_eq,one_mul]
    ring

theorem R41_zeroTiltMean_action_critical (μ : ℝ) (hμ : μ=1+Real.exp (-μ)) :
    deriv (fun a => saddleMean a 0) μ=0 ∧
    iteratedDeriv 2 (fun a => saddleMean a 0) μ=-(actionP μ) := by
  obtain ⟨hm,_,hq⟩ := R41_optimal_actionP μ hμ
  let P := actionP μ
  let D := -(P*(1-P))
  have he : μ*(1-P)=1 := by rw [show 1-P=μ⁻¹ from hq]; exact mul_inv_cancel₀ hm.ne'
  have e₁ : deriv (fun a => saddleMean a 0) = R41_zeroTiltMeanFirstAction :=
    funext (fun a => (R41_zeroTiltMean_action_deriv a).deriv)
  constructor
  · rw [e₁]
    unfold R41_zeroTiltMeanFirstAction
    change P-μ*(P*(1-P))=0
    linear_combination -P*he
  · change iteratedDeriv (1+1) (fun a => saddleMean a 0) μ=_
    rw [iteratedDeriv_succ,iteratedDeriv_one,e₁]
    have H := (R41_actionP_deriv_action μ).sub ((hasDerivAt_id μ).mul
      ((R41_actionP_deriv_action μ).mul ((R41_actionP_deriv_action μ).const_sub 1)))
    have H' : HasDerivAt R41_zeroTiltMeanFirstAction
        ((-(P*(1-P)))-(P*(1-P)+μ*(-P*(1-P)*(1-P)+P*(P*(1-P))))) μ := by
      convert H using 1
      · rfl
      · simp only [id_eq,one_mul,Pi.mul_apply]; unfold P; ring
    rw [H'.deriv]
    have p := congrArg (fun h : ℝ => P*h) he
    linear_combination (P*(1-2*P)-2*P)*he + 2*P*he

theorem R41_zeroTiltVariance_action_deriv (a : ℝ) :
    HasDerivAt (fun a => tiltedVariance a 0)
      (2*a*actionP a*(1-actionP a)-a^2*actionP a*(1-actionP a)*(1-2*actionP a)) a := by
  have d := R41_actionP_deriv_action a
  have h := (((hasDerivAt_id a).pow 2).mul (d.mul (d.const_sub 1))).const_add 1
  convert h using 1
  · funext x
    simp [tiltedVariance,tiltedActionP,actionP]
    ring
  · simp only [Pi.mul_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,one_mul]
    ring

theorem R41_zeroTilt_optimal_coefficients (μ : ℝ) (hμ : μ=1+Real.exp (-μ)) :
    saddleMean μ 0=μ ∧ tiltedVariance μ 0=μ ∧
      deriv (fun a => tiltedVariance a 0) μ=μ*actionP μ := by
  obtain ⟨hm,hp,hq⟩ := R41_optimal_actionP μ hμ
  let P := actionP μ
  have he : μ*(1-P)=1 := by rw [show 1-P=μ⁻¹ from hq]; exact mul_inv_cancel₀ hm.ne'
  have hP : μ*P=μ-1 := by rw [show P=(μ-1)/μ from hp]; field_simp
  refine ⟨?_,?_,?_⟩
  · have h : saddleMean μ 0=1+μ*P := by simp [P,saddleMean,tiltedActionP,actionP]
    linarith
  · have H : tiltedVariance μ 0=1+μ^2*P*(1-P) := by
      simp [P,tiltedVariance,tiltedActionP,actionP]
    rw [H]
    have h : μ^2*P*(1-P)=μ*P := by linear_combination μ*P*he
    rw [h,hP]
    ring
  · rw [(R41_zeroTiltVariance_action_deriv μ).deriv]
    change 2*μ*P*(1-P)-μ^2*P*(1-P)*(1-2*P)=μ*P
    linear_combination (-μ*P*(1-2*P))*he

/-- The cubic coefficient in R41 (17). The constants are tied to the
physical action law, and the negative square is exact. -/
theorem R41_equation17_cubic_identity (μ u v : ℝ) (hμ : μ=1+Real.exp (-μ)) :
    (actionP μ/2)*(u^2-v^2)+(μ*actionP μ/2)*(v-u) -
      (actionP μ/8)*(μ-2*u)^2 =
      -((μ-1)/(8*μ))*(μ-2*v)^2 := by
  obtain ⟨hpos,hP,_⟩ := R41_optimal_actionP μ hμ
  rw [hP]
  ring

#print axioms R41_zeroTiltMean_action_critical
#print axioms R41_zeroTilt_optimal_coefficients
#print axioms R41_equation17_cubic_identity
end StrongMaximalEndpoint
