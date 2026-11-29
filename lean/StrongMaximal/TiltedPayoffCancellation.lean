import StrongMaximal.TiltedPayoffConvolution

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The literal R41 profile H(x)=H_{t}(x)/H_{t+1}(0); the common
terminal tilt mass is present in numerator and denominator and cancels. -/
noncomputable def normalizedTiltedPayoff (a θ : ℝ) (N t : ℕ) (x : ℝ) : ℝ :=
  (centeredWeightedPayoff a θ N t x / centeredWeightedPayoff a θ N (t+1) 0).toReal

theorem normalizedTiltedPayoff_mean (a θ : ℝ) {N : ℕ} (hN : 0 < N) (t : ℕ)
    (hθ0 : 0 < θ) (hθ : θ < 1) :
    (∫ z, normalizedTiltedPayoff a θ N t (saddleMean a θ-z) ∂tiltedIncrement a θ) = 1 := by
  let D := centeredWeightedPayoff a θ N (t+1) 0
  let G := fun z => centeredWeightedPayoff a θ N t (saddleMean a θ-z)
  let W := fun z => G z / D
  have hD0 : D ≠ 0 := (centeredPayoff_pos a θ (t+1) hθ 0 (N:=N)).ne'
  have hD1 : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (centeredPayoff_le a θ hN (t+1) hθ0 hθ 0)
  have hgm : Measurable G :=
    (measurable_centeredWeightedPayoff a θ N t hθ).comp (measurable_const.sub measurable_id)
  have hm : Measurable W := by unfold W; simp_rw [div_eq_mul_inv]; exact hgm.mul measurable_const
  have ht : ∀ᵐ z ∂tiltedIncrement a θ, W z < ⊤ := by
    filter_upwards with z
    have hG : G z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (centeredPayoff_le a θ hN t hθ0 hθ _)
    exact lt_top_iff_ne_top.2 (ENNReal.div_ne_top hG hD0)
  have hsum : (∫⁻ z, G z ∂tiltedIncrement a θ) = D := by
    unfold D
    simp only [centeredWeightedPayoff, zero_add]
    rfl
  change (∫ z, (W z).toReal ∂tiltedIncrement a θ) = 1
  rw [integral_toReal hm.aemeasurable ht]
  unfold W
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hgm, hsum, ENNReal.mul_inv_cancel hD0 hD1, ENNReal.toReal_one]

theorem normalizedTiltedPayoff_comp_integrable (a θ : ℝ) {N : ℕ} (hN : 0 < N)
    (t : ℕ) (hθ0 : 0 < θ) (hθ : θ < 1) :
    Integrable (fun z => normalizedTiltedPayoff a θ N t (saddleMean a θ-z)) (tiltedIncrement a θ) := by
  letI := tiltedIncrement_probability a θ hθ
  let D := centeredWeightedPayoff a θ N (t+1) 0
  let G := fun z => centeredWeightedPayoff a θ N t (saddleMean a θ-z)
  let W := fun z => G z / D
  have hD0 : D ≠ 0 := (centeredPayoff_pos a θ (t+1) hθ 0 (N:=N)).ne'
  have hGm : Measurable G := (measurable_centeredWeightedPayoff a θ N t hθ).comp
    (measurable_const.sub measurable_id)
  have hWm : Measurable W := by unfold W; simp_rw [div_eq_mul_inv]; exact hGm.mul measurable_const
  let B := ENNReal.ofReal (1+θ⁻¹)/D
  have hB : B ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hD0
  change Integrable (fun z => (W z).toReal) _
  apply Integrable.of_bound hWm.ennreal_toReal.aestronglyMeasurable B.toReal
  filter_upwards with z
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_mono hB
  unfold W B
  exact ENNReal.div_le_div_right (centeredPayoff_le a θ hN t hθ0 hθ _) _

noncomputable def actualTiltedCenteredMoment (a θ : ℝ) (k : ℕ) : ℝ :=
  ∫ z, (saddleMean a θ-z)^k ∂tiltedIncrement a θ

noncomputable def tiltedPayoffThirdRemainder
    (a θ : ℝ) (N t : ℕ) (A₁ A₂ A₃ : ℝ) (x : ℝ) : ℝ :=
  normalizedTiltedPayoff a θ N t x - normalizedTiltedPayoff a θ N t 0 -
    A₁*x-A₂/2*x^2-A₃/6*x^3

/-- Exact constant cancellation in R41 (9) for the actual normalized
profile, written with the true tilted moments and the true remainder.
The coefficient and remainder bounds are not assumed by this identity. -/
theorem normalizedTiltedPayoff_exact_cancellation (a θ : ℝ) {N : ℕ} (hN : 0 < N)
    (t : ℕ) (hθ0 : 0 < θ) (hθ : θ < 1)
    (A₁ A₂ A₃ x : ℝ)
    (h1 : Integrable (fun z => saddleMean a θ-z) (tiltedIncrement a θ))
    (h2 : Integrable (fun z => (saddleMean a θ-z)^2) (tiltedIncrement a θ))
    (h3 : Integrable (fun z => (saddleMean a θ-z)^3) (tiltedIncrement a θ)) :
    normalizedTiltedPayoff a θ N t x =
      1+A₁*(x-actualTiltedCenteredMoment a θ 1)+
        A₂/2*(x^2-actualTiltedCenteredMoment a θ 2)+
        A₃/6*(x^3-actualTiltedCenteredMoment a θ 3)+
        (tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ x-
          ∫ z, tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ (saddleMean a θ-z)
            ∂tiltedIncrement a θ) := by
  let μ := tiltedIncrement a θ
  let y := saddleMean a θ
  let H := normalizedTiltedPayoff a θ N t
  letI : IsProbabilityMeasure μ := tiltedIncrement_probability a θ hθ
  have hH := normalizedTiltedPayoff_comp_integrable a θ hN t hθ0 hθ
  have hM := normalizedTiltedPayoff_mean a θ hN t hθ0 hθ
  have h0 : Integrable (fun _ : ℝ => H 0) μ := integrable_const _
  have p1 : Integrable (fun z => A₁*(y-z)) μ := h1.const_mul _
  have p2 : Integrable (fun z => A₂/2*(y-z)^2) μ := h2.const_mul _
  have p3 : Integrable (fun z => A₃/6*(y-z)^3) μ := h3.const_mul _
  have d1 : Integrable (fun z => H (y-z)-H 0) μ := hH.sub h0
  have d2 : Integrable (fun z => H (y-z)-H 0-A₁*(y-z)) μ := d1.sub p1
  have d3 : Integrable (fun z => H (y-z)-H 0-A₁*(y-z)-A₂/2*(y-z)^2) μ := d2.sub p2
  have hR : (∫ z, tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ (y-z) ∂μ) =
      1-H 0-A₁*actualTiltedCenteredMoment a θ 1-
        A₂/2*actualTiltedCenteredMoment a θ 2-A₃/6*actualTiltedCenteredMoment a θ 3 := by
    unfold tiltedPayoffThirdRemainder
    change (∫ z, H (y-z)-H 0-A₁*(y-z)-A₂/2*(y-z)^2-A₃/6*(y-z)^3 ∂μ) = _
    rw [integral_sub d3 p3, integral_sub d2 p2, integral_sub d1 p1, integral_sub hH h0,
      integral_const_mul, integral_const_mul, integral_const_mul,
      show (∫ z, H (y-z) ∂μ)=1 from hM, integral_const]
    simp only [probReal_univ, one_smul, actualTiltedCenteredMoment, pow_one]
    rfl
  change H x = _
  rw [hR]
  unfold tiltedPayoffThirdRemainder H
  ring

#print axioms normalizedTiltedPayoff_mean
#print axioms normalizedTiltedPayoff_exact_cancellation
end StrongMaximalEndpoint
