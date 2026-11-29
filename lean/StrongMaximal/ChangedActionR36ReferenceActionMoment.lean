import StrongMaximal.ChangedActionR36IncrementSquare
import StrongMaximal.ChangedActionR36ShiftedLaplace
import StrongMaximal.ChangedActionR36SharpAction

namespace StrongMaximalEndpoint
open MeasureTheory

theorem R36_actual_reference_action_deriv (a μ : ℝ) (ha : 0 ≤ a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (r c : ℝ) :
    let v := fun x => (referencePayoff a N t x).toReal
    let K := fun u => ∫ z,v (r-z) ∂incrementLaw u
    HasDerivAt K (actionP c*(K c-v (r-c))) c := by
  intro v K
  have hF := R36_reference_toReal_continuous a μ ha hμ hN t
  let U := 1+(t:ℝ)*actionMean a/N
  let D := -(1/(N:ℝ))
  have hL (x : ℝ) (hx : x<0) : v x=U+D*x := by
    unfold v U D
    rw [R36_reference_left_affine a μ ha hμ hN t x hx.le]
    ring
  apply R36_actual_kernel_action_deriv v hF (R36_left_affine_weighted_integrable hF U D hL)
  intro x
  rw [← incrementLaw_zero]
  exact R36_left_affine_increment_integrable hF U D hL x 0 le_rfl

set_option maxHeartbeats 1900000 in
/-- The reference action's second-moment expansion, preserving the exact
variance and drift of the actual increment law. -/
theorem R36_actual_reference_action_taylor (a μ : ℝ) (ha : 0 ≤ a) (ha3 : a≤3)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N)
    (r D B E k : ℝ) (hE : 0≤E) (hk : k≤1/8) :
    let v := fun x => (referencePayoff a N t x).toReal
    let K := fun u => ∫ z,v (r-z) ∂incrementLaw u
    let b := actionMean a-a
    (∀ z≥0, |v (r-z)-v (r-a)+D*(z-a)-(B/2)*(z-a)^2|≤
      E*|z-a|^3*Real.exp (k*z)) →
    |deriv K a-actionP a*(-b*D+(tiltedVariance a 0+b^2)*B/2)|≤
      8*actionP a*E*R41_doobMomentPolyConst := by
  intro v K b hT
  let U := fun z => v (r-a)+(-D)*(z-a)+(B/2)*(z-a)^2
  let R := fun z => v (r-z)-U z
  let C := E*R41_doobMomentPolyConst
  have hC : 0 ≤ C := mul_nonneg hE R41_doobMomentPolyConst_pos.le
  have hV : Continuous v := R36_reference_toReal_continuous a μ ha hμ hN t
  have hm : Measurable R := by
    have h : Measurable (fun z => v (r-z)) := hV.measurable.comp (by fun_prop)
    unfold R
    exact h.sub (by unfold U; fun_prop)
  have hB (z : ℝ) (hz : 0≤z) : |R z|≤C*Real.exp ((1/4:ℝ)*z) := by
    have ha' : |a|≤5 := by rw [abs_of_nonneg ha]; linarith
    have hZ := R41_centered_pow_exp8 (y:=a) ha' hz 3 (by norm_num)
    rw [show a-z= -(z-a) by ring,abs_neg] at hZ
    rw [show R z=v (r-z)-v (r-a)+D*(z-a)-(B/2)*(z-a)^2 by unfold R U; ring]
    refine (hT z hz).trans ?_
    have hK := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hz)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hZ hE) hK (Real.exp_nonneg _)
      (by positivity [R41_doobMomentPolyConst_pos])).trans_eq ?_
    unfold C
    rw [show (1/8:ℝ)*z=z/8 by ring,show (1/4:ℝ)*z=z/8+z/8 by ring,Real.exp_add]
    ring
  have hAbs := tiltedIncrement_expGrowth_integral_abs_le a 0 C ha le_rfl (by norm_num) hC R hm hB
  rw [R41_tiltedIncrement_zero] at hAbs
  obtain ⟨hsq,hsq'⟩ := R36_increment_shifted_square a a
  have hAff : (fun z => v (r-a)+(-D)*(z-a))=fun z => (v (r-a)+D*a)+(-D)*z := by funext z; ring
  have hU₂ : Integrable (fun z => (B/2)*(z-a)^2) (incrementLaw a) := hsq.const_mul _
  have hU₁ : Integrable (fun z => v (r-a)+(-D)*(z-a)) (incrementLaw a) := by
    rw [hAff]
    exact (R43_integral_affine a _ _).1
  have hUI : Integrable U (incrementLaw a) := hU₁.add hU₂
  have hVi : Integrable (fun z => v (r-z)) (incrementLaw a) :=
    R43_ref_toReal_integrable a μ ha hμ N t r
  have h : (∫ z,R z ∂incrementLaw a)=K a-(v (r-a)-b*D+(tiltedVariance a 0+b^2)*B/2) := by
    unfold R
    rw [integral_sub hVi hUI]
    have h₁ : (∫ z,v (r-a)+(-D)*(z-a) ∂incrementLaw a)=
        v (r-a)+D*a+(-D)*actionMean a := by
      change integral (incrementLaw a) (fun z => v (r-a)+(-D)*(z-a))=_
      rw [hAff]
      exact (R43_integral_affine a _ _).2
    unfold U
    rw [integral_add hU₁ hU₂,h₁,integral_const_mul,hsq']
    unfold K b
    ring
  rw [(R36_actual_reference_action_deriv a μ ha hμ hN (t:=t) r a).deriv]
  have he : actionP a*(K a-v (r-a))-actionP a*(-b*D+(tiltedVariance a 0+b^2)*B/2)=
      actionP a*(∫ z,R z ∂incrementLaw a) := by rw [h]; ring
  change |actionP a*(K a-v (r-a))-actionP a*(-b*D+(tiltedVariance a 0+b^2)*B/2)|≤_
  have hp := actionP_pos a
  rw [he,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hAbs hp.le).trans_eq (by unfold C; ring)

#print axioms R36_actual_reference_action_deriv
#print axioms R36_actual_reference_action_taylor
end StrongMaximalEndpoint
