import StrongMaximal.ChangedActionR36FarActionBound
import StrongMaximal.ChangedActionR36ReferenceActionMoment

namespace StrongMaximalEndpoint
open MeasureTheory

set_option maxHeartbeats 2300000 in
theorem R36_actual_far_of_small_spatial_errors (a μ ℓ α : ℝ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t)
    (r δ d B L : ℝ) (hδ : 0 < δ) (hδ' : δ≤1) (hd : 0 < d)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hNear : μ-R36_farMeanBudget δ/2≤actionMean a)
    (hSpend : 16*R41_doobMomentPolyConst*(B+L)≤(R36_farMeanBudget δ/2)*d) :
    let v := fun x => (referencePayoff a N t x).toReal
    let F := R36_nonlinearCorrection a ℓ α s N t
    let V := R36_correctedReal a ℓ α s N t
    let K := fun c => ∫ z,V (r-z) ∂incrementLaw c
    deriv v r= -d →
    (∀ x≤r, |deriv (deriv v) x|≤B*Real.exp ((1/8:ℝ)*(r-x))) →
    (∀ x≤r, DifferentiableAt ℝ F x ∧ |deriv F x|≤L*Real.exp ((1/8:ℝ)*(r-x))) →
    ∀ c≥0, δ≤|c-μ| → K c≤K a := by
  intro v F V K hD hV hF c hc hFar
  have hv : Continuous v := R36_reference_toReal_continuous a μ ha hμ hN t
  obtain ⟨hFcont,hFzero⟩ := R36_nonlinearCorrection_cont_left a ℓ α μ s ha hμ hN ht
  have hv₁ (x : ℝ) (hx : x≤r) : HasDerivAt v (deriv v x) x :=
    (R36_reference_actual_derivatives a μ ha hμ hN ht x).1.differentiableAt.hasDerivAt
  have hv₂ (x : ℝ) (hx : x≤r) : ∃ d', HasDerivAt (deriv v) d' x ∧
      |d'|≤B*Real.exp ((1/8:ℝ)*(r-x)) :=
    ⟨_,(R36_reference_actual_derivatives a μ ha hμ hN ht x).2.differentiableAt.hasDerivAt,hV x hx⟩
  let G := fun z => v (r-z)-v r-d*z
  have hG (z : ℝ) (hz : 0≤z) : |G z|≤B*z^2*Real.exp ((1/8:ℝ)*z) := by
    have H := R36_weighted_taylor_first (F:=v) (D:=deriv v) (r:=r) (a:=0) (B:=B) (k:=1/8)
      le_rfl hB (by norm_num) hv₁ hv₂ z hz
    rw [sub_zero,hD] at H
    simpa only [G,mul_zero,zero_mul,Real.exp_zero,mul_one,sub_eq_add_neg,neg_mul,neg_zero,add_zero] using H
  let J := fun z => F (r-z)-F r
  have hJ (z : ℝ) (hz : 0≤z) : |J z|≤L*z^1*Real.exp ((1/8:ℝ)*z) := by
    simpa only [J,pow_one] using R36_weighted_first_difference_from_right F hL (by norm_num : (0:ℝ)≤1/8)
      (fun x hx => (hF x hx).1) (fun x hx => (hF x hx).2) z hz
  let E := 8*R41_doobMomentPolyConst*(B+L)
  have hPert (u : ℝ) (hu : 0≤u) : |K u-(v r+F r+d*actionMean u)|≤E := by
    have mG : Measurable G := ((hv.measurable.comp (by fun_prop : Measurable (fun z : ℝ => r-z))).sub
      measurable_const).sub (by fun_prop)
    have mJ : Measurable J := (hFcont.measurable.comp (by fun_prop : Measurable (fun z : ℝ => r-z))).sub measurable_const
    have H₁ := R36_increment_poly_envelope_uniform u B (1/8) hu hB le_rfl 2 (by norm_num) G mG hG
    have H₂ := R36_increment_poly_envelope_uniform u L (1/8) hu hL le_rfl 1 (by norm_num) J mJ hJ
    have hi : Integrable (fun z => v (r-z)) (incrementLaw u) := by
      have hAff (x : ℝ) (hx : x<0) : v x=(1+(t:ℝ)*actionMean a/N)+(-(1/(N:ℝ)))*x := by
        unfold v
        rw [R36_reference_left_affine a μ ha hμ hN t x hx.le]
        ring
      exact R36_left_affine_increment_integrable hv _ _ hAff r u hu
    have hFi : Integrable (fun z => F (r-z)) (incrementLaw u) :=
      R36_left_affine_increment_integrable hFcont 0 0 (fun x hx => by
        change F x=0+0*x
        have h : F x=0 := hFzero x hx
        rw [h]; ring) r u hu
    let A := fun z : ℝ => v r+d*z
    have hAi : Integrable A (incrementLaw u) := (R43_integral_affine u _ _).1
    have gEq : (∫ z,G z ∂incrementLaw u)=(∫ z,v (r-z) ∂incrementLaw u)-(v r+d*actionMean u) := by
      have eq : G=(fun z => v (r-z))-A := by funext z; unfold G A; simp only [Pi.sub_apply]; ring
      rw [eq]
      exact (integral_sub hi hAi).trans (congrArg (fun x : ℝ => (∫ z,v (r-z) ∂incrementLaw u)-x)
        (R43_integral_affine u _ _).2)
    have fEq : (∫ z,J z ∂incrementLaw u)=(∫ z,F (r-z) ∂incrementLaw u)-F r := by
      unfold J
      rw [integral_sub hFi (integrable_const _),integral_const]
      simp [Measure.real_def]
    have vEq : (fun z => V (r-z))=(fun z => v (r-z))+(fun z => F (r-z)) := by
      funext z
      unfold V F v R36_nonlinearCorrection
      simp only [Pi.add_apply]
      ring
    have qEq : K u-(v r+F r+d*actionMean u)=
        (∫ z,G z ∂incrementLaw u)+(∫ z,J z ∂incrementLaw u) := by
      unfold K
      rw [vEq,gEq,fEq]
      have intEq : integral (incrementLaw u) ((fun z => v (r-z))+(fun z => F (r-z)))=
        (∫ z,v (r-z) ∂incrementLaw u)+(∫ z,F (r-z) ∂incrementLaw u) := integral_add hi hFi
      rw [intEq]
      ring
    rw [qEq]
    exact (abs_add_le _ _).trans ((add_le_add H₁ H₂).trans_eq (by unfold E; ring))
  have ha' := abs_le.mp (hPert a ha)
  have hc' := abs_le.mp (hPert c hc)
  have hgap := (R36_far_mean_uniform hμ hδ hδ' hFar).2
  have hΔ : actionMean c-actionMean a≤ -(R36_farMeanBudget δ/2) := by linarith only [hNear,hgap]
  have HB := mul_le_mul_of_nonneg_right hΔ hd.le
  have hSpend' : 2*E≤(R36_farMeanBudget δ/2)*d := by unfold E; nlinarith only [hSpend]
  nlinarith only [HB,ha'.1,hc'.2,hSpend']

#print axioms R36_actual_far_of_small_spatial_errors
end StrongMaximalEndpoint
