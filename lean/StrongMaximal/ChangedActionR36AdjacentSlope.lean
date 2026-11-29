import StrongMaximal.ChangedActionR36NearFarUnified
import StrongMaximal.ChangedActionR36LayerJetVariation

namespace StrongMaximalEndpoint
open MeasureTheory Set

/-- The exact finite-terminal predecessor and successor slopes differ by
the weighted predecessor curvature scale; no decay of Q/N is assumed. -/
theorem R36_reference_adjacent_slope_variation (a μ : ℝ) (ha : 0≤a) (ha3 : a≤3)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t)
    (r B : ℝ) (hB : 0≤B) :
    let v₀ := fun x => (referencePayoff a N t x).toReal
    let v₁ := fun x => (referencePayoff a N (t+1) x).toReal
    (∀ x≤r, |deriv (deriv v₀) x|≤B*Real.exp ((1/8:ℝ)*(r-x))) →
    |deriv v₁ r-deriv v₀ r|≤8*R41_doobMomentPolyConst*B := by
  intro v₀ v₁ hC
  let H := fun z => deriv v₀ (r-z)-deriv v₀ r
  have hD (x : ℝ) := R36_reference_actual_derivatives a μ ha hμ hN ht x
  have hCont : Continuous (deriv v₀) := continuous_iff_continuousAt.mpr (fun x => (hD x).2.continuousAt)
  have hH : Measurable H := ((hCont.measurable.comp (by fun_prop : Measurable (fun z : ℝ => r-z))).sub measurable_const)
  have hI : Integrable (fun z => deriv v₀ (r-z)) (incrementLaw a) := by
    refine (integrable_const (2:ℝ)).mono' (hCont.comp (by fun_prop : Continuous (fun z : ℝ => r-z))).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact (R36_reference_two_jets_uniform a μ ha hμ hN ht (r-z)).1
  have h := R36_weighted_first_difference_from_right (deriv v₀) hB (show (0:ℝ)≤1/8 by norm_num)
    (fun x _ => (hD x).2.differentiableAt) hC
  have hb (z : ℝ) (hz : 0≤z) : |H z|≤B*z^1*Real.exp ((1/8:ℝ)*z) := by
    simpa only [H,pow_one] using h z hz
  have hi := R36_increment_poly_envelope_uniform a B (1/8) ha hB le_rfl 1 (by norm_num) H hH hb
  have e : (∫ z,H z ∂incrementLaw a)=deriv v₁ r-deriv v₀ r := by
    unfold H
    rw [integral_sub hI (integrable_const _),integral_const]
    have hEq := (R36_reference_adjacent_layer_jets a μ ha hμ hN ht r).1
    change deriv v₁ r=∫ z,deriv v₀ (r-z) ∂incrementLaw a at hEq
    rw [← hEq]
    simp [Measure.real_def]
  rw [e] at hi
  exact hi.trans_eq (by ring)

#print axioms R36_reference_adjacent_slope_variation
end StrongMaximalEndpoint
