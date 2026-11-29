import StrongMaximal.ChangedActionR36LayerPayoffJets
import StrongMaximal.ChangedActionR36FarActionBound
import StrongMaximal.ChangedActionR36ReferenceCubicTaylor

namespace StrongMaximalEndpoint
open MeasureTheory Set

theorem R36_layer_jet_variation (D : ℝ→ℝ) (a r C : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hD : Continuous D) (hI : Integrable (fun z => D (r-z)) (incrementLaw a))
    (hDiff : ∀ x≤r, DifferentiableAt ℝ D x)
    (hBd : ∀ x≤r, |deriv D x|≤C*Real.exp ((1/16:ℝ)*(r-x))) :
    |(∫ z,D (r-z) ∂incrementLaw a)-D (r-a)|≤
      C*(8*R41_doobMomentPolyConst+a*Real.exp (a/16)) := by
  let H := fun z => D (r-z)-D r
  have hH : Measurable H := ((hD.measurable.comp (by fun_prop : Measurable (fun z : ℝ => r-z))).sub measurable_const)
  have h := R36_weighted_first_difference_from_right D hC (by norm_num : (0:ℝ)≤1/16) hDiff hBd
  have hb (z : ℝ) (hz : 0≤z) : |H z|≤C*z^1*Real.exp ((1/16:ℝ)*z) := by
    simpa only [H,pow_one] using h z hz
  have hi := R36_increment_poly_envelope_uniform a C (1/16) ha hC (by norm_num) 1 (by norm_num) H hH hb
  have hEq : (∫ z,H z ∂incrementLaw a)=(∫ z,D (r-z) ∂incrementLaw a)-D r := by
    unfold H
    rw [integral_sub hI (integrable_const _),integral_const]
    simp [Measure.real_def]
  rw [hEq] at hi
  have H := h a ha
  rw [show (1/16:ℝ)*a=a/16 by ring] at H
  have hEq' : (∫ z,D (r-z) ∂incrementLaw a)-D (r-a)=
      ((∫ z,D (r-z) ∂incrementLaw a)-D r)-(D (r-a)-D r) := by ring
  rw [hEq']
  exact (abs_sub _ _).trans ((add_le_add hi H).trans_eq (by ring))

theorem R36_reference_layer_jet_variations (a μ : ℝ) (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ))
    {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    let v₀ := fun x => (referencePayoff a N t x).toReal
    let v₁ := fun x => (referencePayoff a N (t+1) x).toReal
    let C := 8*R41_doobMomentPolyConst+a*Real.exp (a/16)
    (∀ x≤r, |deriv (deriv v₀) x|≤B₁*Real.exp ((1/16:ℝ)*(r-x))) →
    (∀ x≤r, ∃ d, HasDerivAt (deriv (deriv v₀)) d x ∧ |d|≤B₂*Real.exp ((1/16:ℝ)*(r-x))) →
    |deriv v₁ r-deriv v₀ (r-a)|≤B₁*C ∧
    |deriv (deriv v₁) r-deriv (deriv v₀) (r-a)|≤B₂*C := by
  intro v₀ v₁ C h₁ h₂
  have hD (x : ℝ) := R36_reference_actual_derivatives a μ ha hμ hN ht x
  have hC : Continuous (deriv v₀) := continuous_iff_continuousAt.mpr (fun x => (hD x).2.continuousAt)
  have hC' : Continuous (deriv (deriv v₀)) := by
    have E : deriv (deriv v₀)=fun y => R36_exponentialBackward (R41_referenceDensity a t) y-
        (1-1/(N:ℝ))*R41_referenceDensity a t y := funext fun y => (hD y).2.deriv
    rw [E]
    let f := R41_referenceDensity a t
    have hf : Continuous f := R36_density_continuous a ht
    have hI := R43_positive_support_left_integrable (Real.continuous_exp.mul hf) (fun y hy => by
      change Real.exp y*f y=0
      have e : f y=0 := (R41_referenceDensity_bounds ha t y).2.2 hy
      rw [e,mul_zero])
    have h := continuous_iff_continuousAt.mpr (fun y => (R36_backward_hasDerivAt f hf hI y).continuousAt)
    exact h.sub (continuous_const.mul hf)
  have hi₁ : Integrable (fun z => deriv v₀ (r-z)) (incrementLaw a) := by
    refine (integrable_const (2:ℝ)).mono' (hC.comp (by fun_prop : Continuous (fun z : ℝ => r-z))).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact (R36_reference_two_jets_uniform a μ ha hμ hN ht (r-z)).1
  have hi₂ : Integrable (fun z => deriv (deriv v₀) (r-z)) (incrementLaw a) := by
    refine (integrable_const (2:ℝ)).mono' (hC'.comp (by fun_prop : Continuous (fun z : ℝ => r-z))).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact (R36_reference_two_jets_uniform a μ ha hμ hN ht (r-z)).2
  obtain ⟨e₁,e₂⟩ := R36_reference_adjacent_layer_jets a μ ha hμ hN ht r
  change deriv v₁ r= _ at e₁
  change deriv (deriv v₁) r= _ at e₂
  rw [e₁,e₂]
  refine ⟨R36_layer_jet_variation (deriv v₀) a r B₁ ha hB₁ hC hi₁ (fun x _ => (hD x).2.differentiableAt)
    h₁,R36_layer_jet_variation (deriv (deriv v₀)) a r B₂ ha hB₂ hC' hi₂ ?_ ?_⟩
  · intro x hx
    obtain ⟨_,hd,_⟩ := h₂ x hx
    exact hd.differentiableAt
  · intro x hx
    obtain ⟨_,hd,h⟩ := h₂ x hx
    rw [hd.deriv]
    exact h

#print axioms R36_reference_layer_jet_variations
end StrongMaximalEndpoint
