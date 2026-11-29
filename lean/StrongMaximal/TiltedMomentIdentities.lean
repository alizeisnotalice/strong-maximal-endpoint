import StrongMaximal.TiltedMomentFinite

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem tilted_zero_is_expRate (r : ℝ) (hr : 0 < r) :
    tiltedIncrement 0 (1-r) = expMeasure r := by
  rw [tiltedIncrement_mixture 0 (1-r) (by linarith),
    show 1-(1-r)=r by ring]
  simp only [add_zero]
  rw [show (fun z : ℝ => z) = id from rfl, Measure.map_id]
  rw [← add_smul, ← ENNReal.ofReal_add
    (sub_nonneg.mpr (tiltedActionP_le_one 0 (1-r))) (tiltedActionP_nonneg 0 (1-r)),
    sub_add_cancel, ENNReal.ofReal_one, one_smul]

theorem expRate_centered_pow_integrable (r y : ℝ) (hr : 0 < r) (k : ℕ) :
    Integrable (fun z : ℝ => (y-z)^k) (expMeasure r) := by
  rw [← tilted_zero_is_expRate r hr]
  exact tiltedIncrement_centered_pow_integrable 0 (1-r) y k (by linarith)

theorem expRate_raw_moment (r : ℝ) (hr : 0 < r) (k : ℕ) :
    (∫ z : ℝ, z^k ∂expMeasure r) = (k.factorial:ℝ)/r^k := by
  change (∫ z : ℝ, z^k ∂(volume.withDensity (gammaPDF 1 r))) = _
  have hq : Measurable (gammaPDF 1 r) := by
    rw [show gammaPDF 1 r = fun z => if 0 ≤ z then ENNReal.ofReal (r*Real.exp (-r*z)) else 0
      from funext (exp_rate_density hr)]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) measurable_const
  have hqf : ∀ᵐ z ∂(volume:Measure ℝ), gammaPDF 1 r z < ⊤ :=
    Filter.Eventually.of_forall fun z => by rw [exp_rate_density hr]; split_ifs <;> simp
  rw [integral_withDensity_eq_integral_toReal_smul hq hqf]
  have hf : (fun z : ℝ => (gammaPDF 1 r z).toReal • z^k) =
      (Ici (0:ℝ)).indicator (fun z => r*(z^k*Real.exp (-(r*z)))) := by
    funext z
    by_cases hz : 0 ≤ z
    · rw [exp_rate_density hr, ite_eq_left hz, indicator_of_mem hz,
        ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_nonneg _)), smul_eq_mul]
      rw [neg_mul]
      ring
    · rw [exp_rate_density hr, ite_eq_right hz, indicator_of_notMem hz, ENNReal.toReal_zero, zero_smul]
  rw [hf, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (r:=r) (by positivity) hr
  rw [show (k:ℝ)+1-1 = (k:ℝ) by ring] at h
  simp only [Real.rpow_natCast] at h
  rw [show (k:ℝ)+1=((k+1:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast,
    Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial] at h
  rw [h,div_pow,one_pow,pow_succ]
  field_simp [hr.ne']

theorem expRate_shifted_first (r y : ℝ) (hr : 0 < r) :
    (∫ z, y-z ∂expMeasure r) = y-r⁻¹ := by
  letI := isProbabilityMeasure_expMeasure hr
  have h1 : Integrable (fun z : ℝ => z) (expMeasure r) := by
    have h := expRate_centered_pow_integrable r 0 hr 1
    have H : Integrable (fun z : ℝ => -z) (expMeasure r) := by
      simpa only [zero_sub,pow_one] using h
    exact H.neg.congr (Filter.Eventually.of_forall (fun z => by simp))
  rw [integral_sub (integrable_const _) h1, integral_const, probReal_univ, one_smul]
  have h := expRate_raw_moment r hr 1
  norm_num [one_div] at h
  rw [h]

theorem actualTiltedCenteredMoment_one (a θ : ℝ) (hθ : θ < 1) :
    actualTiltedCenteredMoment a θ 1 = 0 := by
  let y := saddleMean a θ
  let r := 1-θ
  let p := tiltedActionP a θ
  have hr : 0 < r := sub_pos.mpr hθ
  have hp := tiltedActionP_nonneg a θ
  have hq := sub_nonneg.mpr (tiltedActionP_le_one a θ)
  have h1 : Integrable (fun z : ℝ => y-z) (expMeasure r) := by
    simpa using expRate_centered_pow_integrable r y hr 1
  have h1' : Integrable (fun z : ℝ => y-z) ((expMeasure r).map (fun z : ℝ => z+a)) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    have h := expRate_centered_pow_integrable r (y-a) hr 1
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [pow_one,Function.comp_apply]
    ring
  unfold actualTiltedCenteredMoment
  simp only [pow_one]
  rw [tiltedIncrement_mixture a θ hθ]
  change (∫ z : ℝ, y-z ∂(ENNReal.ofReal (1-p) • expMeasure r+
    ENNReal.ofReal p • (expMeasure r).map (fun z => z+a)))=0
  rw [integral_add_measure (h1.smul_measure (by simp)) (h1'.smul_measure (by simp)),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal hp,
    integral_map (by fun_prop) (by fun_prop)]
  change (1-p) • (∫ z, y-z ∂expMeasure r)+p • (∫ z, y-(z+a) ∂expMeasure r)=0
  have he : (fun z : ℝ => y-(z+a)) = fun z => (y-a)-z := by funext z; ring
  rw [he, expRate_shifted_first r y hr, expRate_shifted_first r (y-a) hr]
  simp only [smul_eq_mul]
  unfold y r p saddleMean
  ring

#print axioms expRate_raw_moment
#print axioms actualTiltedCenteredMoment_one

theorem actualTiltedCenteredMoment_split (a θ : ℝ) (hθ : θ < 1) (k : ℕ) :
    let y := saddleMean a θ
    let r := 1-θ
    let p := tiltedActionP a θ
    actualTiltedCenteredMoment a θ k =
      (1-p)*(∫ z, (y-z)^k ∂expMeasure r)+p*(∫ z, (y-a-z)^k ∂expMeasure r) := by
  let y := saddleMean a θ
  let r := 1-θ
  let p := tiltedActionP a θ
  have hr : 0 < r := sub_pos.mpr hθ
  have hp := tiltedActionP_nonneg a θ
  have hq := sub_nonneg.mpr (tiltedActionP_le_one a θ)
  have h₁ : Integrable (fun z : ℝ => (y-z)^k) (expMeasure r) := expRate_centered_pow_integrable r y hr k
  have he : (fun z : ℝ => (y-(z+a))^k) = fun z => (y-a-z)^k := by
    funext z; congr 1; ring
  have hm : Measurable (fun z : ℝ => (y-z)^k) := by fun_prop
  have h₂ : Integrable (fun z : ℝ => (y-z)^k) ((expMeasure r).map (fun z : ℝ => z+a)) := by
    rw [integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
    change Integrable (fun z : ℝ => (y-(z+a))^k) _
    rw [he]
    exact expRate_centered_pow_integrable r (y-a) hr k
  unfold actualTiltedCenteredMoment
  rw [tiltedIncrement_mixture a θ hθ]
  change (∫ z, (y-z)^k ∂(ENNReal.ofReal (1-p) • expMeasure r+
      ENNReal.ofReal p • (expMeasure r).map (fun z => z+a))) = _
  rw [integral_add_measure (h₁.smul_measure (by simp)) (h₂.smul_measure (by simp)),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal hp,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  change (1-p) • (∫ z, (y-z)^k ∂expMeasure r)+p • (∫ z, (y-(z+a))^k ∂expMeasure r)=_
  rw [he]
  rfl

private theorem expRate_pow_integrable (r : ℝ) (hr : 0 < r) (k : ℕ) :
    Integrable (fun z : ℝ => z^k) (expMeasure r) := by
  have H := expRate_centered_pow_integrable r 0 hr k
  have H' : Integrable (fun z : ℝ => (-1:ℝ)^k*z^k) (expMeasure r) := by
    refine H.congr (Filter.Eventually.of_forall fun z => ?_)
    change (0-z)^k=(-1:ℝ)^k*z^k
    rw [zero_sub,← mul_pow,neg_one_mul]
  have H'' := H'.const_mul (((-1:ℝ)^k)⁻¹)
  refine H''.congr (Filter.Eventually.of_forall fun z => ?_)
  change (((-1:ℝ)^k)⁻¹)*((-1:ℝ)^k*z^k)=z^k
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)),one_mul]

theorem expRate_shifted_second (r y : ℝ) (hr : 0 < r) :
    (∫ z, (y-z)^2 ∂expMeasure r) = y^2-2*y/r+2/r^2 := by
  letI := isProbabilityMeasure_expMeasure hr
  have h1 : Integrable (fun z : ℝ => z) (expMeasure r) := by
    simpa using expRate_pow_integrable r hr 1
  have h2 := expRate_pow_integrable r hr 2
  have hC : Integrable (fun _ : ℝ => y^2) (expMeasure r) := integrable_const _
  have hL : Integrable (fun z : ℝ => 2*y*z) (expMeasure r) := h1.const_mul _
  have hCL : Integrable (fun z : ℝ => y^2-2*y*z) (expMeasure r) := hC.sub hL
  calc
    _ = ∫ z : ℝ, y^2-2*y*z+z^2 ∂expMeasure r := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by ring)
    _ = _ := by
      rw [integral_add hCL h2,integral_sub hC hL,integral_const_mul,integral_const,
        probReal_univ,one_smul,expRate_raw_moment r hr 2]
      have h := expRate_raw_moment r hr 1
      norm_num at h ⊢
      rw [h]
      ring

theorem expRate_shifted_third (r y : ℝ) (hr : 0 < r) :
    (∫ z, (y-z)^3 ∂expMeasure r) = y^3-3*y^2/r+6*y/r^2-6/r^3 := by
  letI := isProbabilityMeasure_expMeasure hr
  have h1 : Integrable (fun z : ℝ => z) (expMeasure r) := by
    simpa using expRate_pow_integrable r hr 1
  have h2 := expRate_pow_integrable r hr 2
  have h3 := expRate_pow_integrable r hr 3
  have hC : Integrable (fun _ : ℝ => y^3) (expMeasure r) := integrable_const _
  have hL : Integrable (fun z : ℝ => 3*y^2*z) (expMeasure r) := h1.const_mul _
  have hQ : Integrable (fun z : ℝ => 3*y*z^2) (expMeasure r) := h2.const_mul _
  have hCL : Integrable (fun z : ℝ => y^3-3*y^2*z) (expMeasure r) := hC.sub hL
  have hCLQ : Integrable (fun z : ℝ => y^3-3*y^2*z+3*y*z^2) (expMeasure r) := hCL.add hQ
  calc
    _ = ∫ z : ℝ, y^3-3*y^2*z+3*y*z^2-z^3 ∂expMeasure r := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by ring)
    _ = _ := by
      rw [integral_sub hCLQ h3,integral_add hCL hQ,integral_sub hC hL,integral_const_mul,
        integral_const_mul,integral_const,probReal_univ,one_smul,expRate_raw_moment r hr 2,
        expRate_raw_moment r hr 3]
      have h := expRate_raw_moment r hr 1
      norm_num at h ⊢
      rw [h]
      ring

theorem actualTiltedCenteredMoment_two (a θ : ℝ) (hθ : θ < 1) :
    actualTiltedCenteredMoment a θ 2 = tiltedVariance a θ := by
  let r := 1-θ
  let y := saddleMean a θ
  let p := tiltedActionP a θ
  have hr : 0 < r := sub_pos.mpr hθ
  rw [actualTiltedCenteredMoment_split a θ hθ 2]
  change (1-p)*(∫ z, (y-z)^2 ∂expMeasure r)+p*(∫ z, (y-a-z)^2 ∂expMeasure r) = _
  rw [expRate_shifted_second r y hr,expRate_shifted_second r (y-a) hr]
  unfold y saddleMean tiltedVariance r p
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem actualTiltedCenteredMoment_three (a θ : ℝ) (hθ : θ < 1) :
    actualTiltedCenteredMoment a θ 3 = -tiltedThird a θ := by
  let r := 1-θ
  let y := saddleMean a θ
  let p := tiltedActionP a θ
  have hr : 0 < r := sub_pos.mpr hθ
  rw [actualTiltedCenteredMoment_split a θ hθ 3]
  change (1-p)*(∫ z, (y-z)^3 ∂expMeasure r)+p*(∫ z, (y-a-z)^3 ∂expMeasure r) = _
  rw [expRate_shifted_third r y hr,expRate_shifted_third r (y-a) hr]
  unfold y saddleMean tiltedThird r p
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

#print axioms actualTiltedCenteredMoment_two
#print axioms actualTiltedCenteredMoment_three

/-- The exact R41 equation (9), with computed centered moments of the
true tilted action law, not formal proxies. -/
theorem normalizedTiltedPayoff_R41_eq9 (a θ : ℝ) {N : ℕ} (hN : 0 < N)
    (t : ℕ) (hθ0 : 0 < θ) (hθ : θ < 1) (A₁ A₂ A₃ x : ℝ) :
    normalizedTiltedPayoff a θ N t x =
      1+A₁*x+A₂/2*(x^2-tiltedVariance a θ)+A₃/6*(x^3+tiltedThird a θ)+
      (tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ x-
        ∫ z, tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ (saddleMean a θ-z) ∂tiltedIncrement a θ) := by
  have h := normalizedTiltedPayoff_cancellation_unconditional_moments a θ hN t hθ0 hθ A₁ A₂ A₃ x
  rwa [actualTiltedCenteredMoment_one a θ hθ, actualTiltedCenteredMoment_two a θ hθ,
    actualTiltedCenteredMoment_three a θ hθ, sub_zero, sub_neg_eq_add] at h

#print axioms normalizedTiltedPayoff_R41_eq9
end StrongMaximalEndpoint
