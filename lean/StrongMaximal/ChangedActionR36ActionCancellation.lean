import StrongMaximal.ChangedActionR36SharpAction
import StrongMaximal.ChangedActionR36PhysicalAuxJet

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

noncomputable def R36_nonlinearCorrection (a ℓ α : ℝ) (s : ℕ→ℝ) (N t : ℕ) (x : ℝ) : ℝ :=
  R36_correctedReal a ℓ α s N t x-(referencePayoff a N t x).toReal

theorem R36_nonlinearCorrection_cont_left (a ℓ α μ : ℝ) (s : ℕ→ℝ) (ha : 0 ≤ a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) :
    let F := R36_nonlinearCorrection a ℓ α s N t
    Continuous F ∧ (∀ x<0, F x=0) := by
  intro F
  refine ⟨(R36_correctedReal_continuous a ℓ α μ s ha hμ hN ht).sub
    (R36_reference_toReal_continuous a μ ha hμ hN t),?_⟩
  intro x hx
  change R36_correctedReal a ℓ α s N t x-(referencePayoff a N t x).toReal=0
  rw [R36_correctedReal_left_affine a ℓ α μ s ha hμ hN t hx,
    R36_reference_left_affine a μ ha hμ hN t x hx.le,sub_self]

theorem R36_nonlinearCorrection_action (a ℓ α μ : ℝ) (s : ℕ→ℝ) (ha : 0 ≤ a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r c : ℝ) :
    let F := R36_nonlinearCorrection a ℓ α s N t
    let G := fun u => ∫ z,F (r-z) ∂incrementLaw u
    HasDerivAt G (actionP c*(G c-F (r-c))) c := by
  intro F G
  obtain ⟨hF,hzero⟩ := R36_nonlinearCorrection_cont_left a ℓ α μ s ha hμ hN ht
  have hL (x : ℝ) (hx : x<0) : F x=0+0*x := by
    have H : F x=0 := hzero x hx
    rw [H]; ring
  apply R36_actual_kernel_action_deriv F hF (R36_left_affine_weighted_integrable hF 0 0 hL)
  intro x
  rw [← incrementLaw_zero]
  exact R36_left_affine_increment_integrable hF 0 0 hL x 0 le_rfl

set_option maxHeartbeats 1400000 in
/-- The actual nonlinear action derivative has an exact mean cancellation.
A pointwise Taylor remainder suffices; no third spatial derivative enters. -/
theorem R36_nonlinear_action_taylor_cancel (a μ ℓ α : ℝ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (ha3 : a≤3) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ}
    (hN : 0<N) (ht : 2≤t) (r D B k : ℝ) (hB : 0 ≤ B) (hk : k≤1/8) :
    let F := R36_nonlinearCorrection a ℓ α s N t
    let G := fun c => ∫ z,F (r-z) ∂incrementLaw c
    let b := actionMean a-a
    (∀ z≥0, |F (r-z)-F (r-a)+D*(z-a)|≤B*(z-a)^2*Real.exp (k*z)) →
    |deriv G a+actionP a*b*D|≤8*actionP a*B*R41_doobMomentPolyConst := by
  intro F G b hRem
  let A := fun z : ℝ => (F (r-a)+D*a)+(-D)*z
  let R := fun z : ℝ => F (r-z)-A z
  let C := B*R41_doobMomentPolyConst
  obtain ⟨hF,hZ⟩ := R36_nonlinearCorrection_cont_left a ℓ α μ s ha hμ hN ht
  have hR : Measurable R := by
    have H : Measurable (fun z => F (r-z)) := hF.measurable.comp (by fun_prop)
    unfold R
    exact H.sub (by unfold A; fun_prop)
  have hC : 0 ≤ C := mul_nonneg hB R41_doobMomentPolyConst_pos.le
  have hp := actionP_pos a
  have hEnvelope (z : ℝ) (hz : 0 ≤ z) : |R z|≤C*Real.exp ((1/4:ℝ)*z) := by
    have hA : |a|≤5 := by rw [abs_of_nonneg ha]; linarith
    have hTall := R41_centered_pow_exp8 (y:=a) hA hz 2 (by norm_num)
    rw [sq_abs] at hTall
    have hZ' : (z-a)^2≤R41_doobMomentPolyConst*Real.exp (z/8) := by
      rwa [show (a-z)^2=(z-a)^2 by ring] at hTall
    have e : R z=F (r-z)-F (r-a)+D*(z-a) := by unfold R A; ring
    rw [e]
    refine (hRem z hz).trans ?_
    have hK := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hz)
    calc
      _ ≤ (B*(R41_doobMomentPolyConst*Real.exp (z/8)))*Real.exp ((1/8:ℝ)*z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hZ' hB) hK (Real.exp_nonneg _) (by positivity [R41_doobMomentPolyConst_pos])
      _ = _ := by
        unfold C
        rw [show (1/8:ℝ)*z=z/8 by ring,show (1/4:ℝ)*z=z/8+z/8 by ring,Real.exp_add]
        ring
  have hZ₀ : (0:ℝ)≤1/12 := by norm_num
  have hAbs := tiltedIncrement_expGrowth_integral_abs_le a 0 C ha le_rfl hZ₀ hC R hR hEnvelope
  rw [R41_tiltedIncrement_zero] at hAbs
  have he : (∫ z,R z ∂incrementLaw a)=G a-(F (r-a)-b*D) := by
    have hi : Integrable (fun z => F (r-z)) (incrementLaw a) :=
      R36_left_affine_increment_integrable hF 0 0 (fun x hx => by rw [hZ x hx]; ring) r a ha
    have hA : Integrable A (incrementLaw a) := (R43_integral_affine a _ _).1
    unfold R
    rw [integral_sub hi hA]
    have hM : (∫ z,A z ∂incrementLaw a)=(F (r-a)+D*a)+(-D)*actionMean a :=
      (R43_integral_affine a _ _).2
    rw [hM]
    unfold G b
    ring
  rw [(R36_nonlinearCorrection_action a ℓ α μ s ha hμ hN ht r a).deriv]
  change |actionP a*(G a-F (r-a))+actionP a*b*D|≤_
  rw [show actionP a*(G a-F (r-a))+actionP a*b*D=
    actionP a*(G a-(F (r-a)-b*D)) by ring,← he,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hAbs hp.le).trans_eq (by unfold C; ring)

#print axioms R36_nonlinearCorrection_action
#print axioms R36_nonlinear_action_taylor_cancel
end StrongMaximalEndpoint
