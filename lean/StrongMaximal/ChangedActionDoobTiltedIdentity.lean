import StrongMaximal.ChangedActionBellmanReduction

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R41_doob_eq_tilted_at_saddle (a c θ : ℝ) (N t : ℕ) (hθ : θ<1) :
    let y := saddleMean a θ
    let x := ((t+1:ℕ):ℝ)*y
    let H := fun z => centeredWeightedPayoff a θ N t (y-z)
    let J := ∫⁻ z, H z ∂tiltedIncrement c θ
    R41_payoffDoob a c N t x = (tiltedIncrement c θ).withDensity (fun z => H z/J) := by
  intro y x H J
  let B := actionMGF c θ*actionMGF a θ^t*weightExp (-θ*x)
  have hB0 : B≠0 := mul_ne_zero (mul_ne_zero (actionMGF_pos c θ hθ).ne'
    (pow_ne_zero _ (actionMGF_pos a θ hθ).ne')) (weightExp_pos _).ne'
  have hBt : B≠⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (actionMGF_ne_top c θ hθ) (ENNReal.pow_ne_top (actionMGF_ne_top a θ hθ)))
    (weightExp_ne_top _)
  have hH : Measurable H :=
    (measurable_centeredWeightedPayoff a θ N t hθ).comp (measurable_const.sub measurable_id)
  apply Measure.ext_of_lintegral
  intro F hF
  have e (z : ℝ) : x-z-(t:ℝ)*saddleMean a θ=y-z := by
    dsimp [x,y]
    push_cast
    ring
  have hnum := mixedAction_payoff_likelihood a c θ N t hθ x hF
  simp_rw [e] at hnum
  change (∫⁻ z, referencePayoff a N t (x-z)*F z ∂incrementLaw c) =
    B*(∫⁻ z, H z*F z ∂tiltedIncrement c θ) at hnum
  have hden := mixedAction_payoff_likelihood a c θ N t hθ x (F:=fun _ => 1) measurable_const
  simp_rw [e,mul_one] at hden
  change (∫⁻ z, referencePayoff a N t (x-z) ∂incrementLaw c)=B*J at hden
  rw [R41_payoffDoob_test a c N t x hF,hnum,hden,ENNReal.mul_div_mul_left _ _ hB0 hBt,
    lintegral_withDensity_eq_lintegral_mul _ (by simp_rw [div_eq_mul_inv]; exact hH.mul measurable_const) hF]
  simp only [div_eq_mul_inv]
  have hh : Measurable (fun z => H z*F z) := hH.mul hF
  rw [← lintegral_mul_const J⁻¹ hh]
  exact lintegral_congr (fun z => by change H z*F z*J⁻¹ = (H z*J⁻¹)*F z; ac_rfl)

theorem R41_doob_normalized_real (a c θ : ℝ) {N : ℕ} (hN : 0<N) (t : ℕ)
    (h0 : 0<θ) (h1 : θ<1) (F : ℝ→ℝ) :
    let y := saddleMean a θ
    let x := ((t+1:ℕ):ℝ)*y
    let H := fun z => normalizedTiltedPayoff a θ N t (y-z)
    (∫ z, F z ∂R41_payoffDoob a c N t x) =
      (∫ z, H z*F z ∂tiltedIncrement c θ)/(∫ z, H z ∂tiltedIncrement c θ) := by
  intro y x H
  let G := fun z => centeredWeightedPayoff a θ N t (y-z)
  let J := ∫⁻ z, G z ∂tiltedIncrement c θ
  let D := centeredWeightedPayoff a θ N (t+1) 0
  have hG : Measurable G :=
    (measurable_centeredWeightedPayoff a θ N t h1).comp (measurable_const.sub measurable_id)
  have hD0 : D≠0 := (centeredPayoff_pos a θ (t+1) h1 0 (N:=N)).ne'
  have hDt : D≠⊤ := R41_closed_tilt_payoff_finite a θ hN (t+1) h1
  have hJ0 : J≠0 := by
    apply ne_of_gt
    apply (lintegral_pos_iff_support hG).2
    letI := tiltedIncrement_probability c θ h1
    have hG' (z : ℝ) : G z≠0 := (centeredPayoff_pos a θ t h1 (y-z) (N:=N)).ne'
    rw [show Function.support G=univ by ext z; simp [Function.mem_support,hG' z],measure_univ]
    exact zero_lt_one
  have hGt (z : ℝ) : G z ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (centeredPayoff_le a θ hN t h0 h1 _)
  have hH : Measurable (fun z => G z/J) := by simp_rw [div_eq_mul_inv]; exact hG.mul measurable_const
  have hfin : ∀ᵐ z ∂tiltedIncrement c θ, G z/J < ⊤ :=
    Eventually.of_forall fun z => lt_top_iff_ne_top.2 (ENNReal.div_ne_top (hGt z) hJ0)
  rw [R41_doob_eq_tilted_at_saddle a c θ N t h1]
  change (∫ z, F z ∂(tiltedIncrement c θ).withDensity (fun z => G z/J)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hH hfin]
  have e (z : ℝ) : (G z/J).toReal • F z = (G z).toReal*F z/J.toReal := by
    rw [ENNReal.toReal_div,smul_eq_mul]
    ring
  simp_rw [e]
  rw [integral_div]
  have hH' (z : ℝ) : H z = (G z).toReal/D.toReal := ENNReal.toReal_div _ _
  have hGD : (∫ z, (G z).toReal ∂tiltedIncrement c θ)=J.toReal :=
    integral_toReal hG.aemeasurable (Eventually.of_forall fun z => lt_top_iff_ne_top.2 (hGt z))
  simp_rw [hH',show ∀ z, (G z).toReal/D.toReal*F z=(G z).toReal*F z/D.toReal by intro; ring]
  rw [integral_div,integral_div,hGD]
  have hD : D.toReal≠0 := (ENNReal.toReal_pos hD0 hDt).ne'
  rw [div_div_div_cancel_right₀ hD]

#print axioms R41_doob_normalized_real
end StrongMaximalEndpoint
