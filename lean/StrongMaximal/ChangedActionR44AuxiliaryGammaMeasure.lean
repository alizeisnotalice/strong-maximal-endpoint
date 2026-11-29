import StrongMaximal.ChangedActionPoissonAuxChar
import StrongMaximal.ChangedActionLeftChernoff

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

set_option maxHeartbeats 2900000 in
/-- The actual auxiliary density is the common tilted base density
convolved with a fixed extra Gamma(2) law and a deterministic shift. -/
theorem R44_auxiliary_common_gamma_law (a θ b : ℝ) (k t : ℕ) (hθ : θ<1) :
    let γ := gammaMeasure (2:ℝ) 1
    let ν := centeredTiltedSum a θ (k+1)
    let D := b+((k+1:ℕ):ℝ)*saddleMean a θ-(t:ℝ)*saddleMean a θ
    (R41_rateOneAux a θ (k+2) (k+1)).map (R41_auxAffine a θ t b)=
      (γ.prod ν).map (fun z : ℝ×ℝ => z.2-(-( (1-θ)⁻¹*z.1+D))) := by
  intro γ ν D
  let W := fun z : ℝ => (1-θ)⁻¹*z+D
  let γ' := γ.map W
  haveI : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  haveI : IsProbabilityMeasure ν := R41_centeredTiltedSum_probability a θ _ hθ
  haveI : IsProbabilityMeasure γ' :=
    (Measure.isProbabilityMeasure_map_iff (show Measurable W by unfold W; fun_prop).aemeasurable).2 inferInstance
  let Q := (R41_rateOneAux a θ (k+2) (k+1)).map (R41_auxAffine a θ t b)
  haveI : IsProbabilityMeasure Q := by
    let ζ := R41_rateOneAux a θ (k+2) (k+1)
    haveI : IsProbabilityMeasure (gammaMeasure (((k+2:ℕ):ℝ)+1) 1) :=
      isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
    haveI : IsProbabilityMeasure ζ := by unfold ζ R41_rateOneAux; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff
      (show Measurable (R41_auxAffine a θ t b) by unfold R41_auxAffine; fun_prop).aemeasurable).2 inferInstance
  have hEq : (γ.prod ν).map (fun z : ℝ×ℝ => z.2-(-W z.1))=γ'∗ν := by
    have hw : Measurable W := by unfold W; fun_prop
    have H := Measure.map_prod_map γ ν hw (measurable_id : Measurable (id:ℝ→ℝ))
    rw [Measure.map_id] at H
    change _=(γ'.prod ν).map (fun z : ℝ×ℝ => z.1+z.2)
    rw [H,Measure.map_map (by fun_prop) (hw.prodMap measurable_id)]
    congr 1
    funext z
    change z.2-(-W z.1)=W z.1+z.2
    ring
  change Q=(γ.prod ν).map (fun z : ℝ×ℝ => z.2-(-W z.1))
  rw [hEq]
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_conv]
  have H := R41_aux_extra_gamma_char a θ u b hθ k t
  have H' : charFun Q u=(R41_trueCenteredFactor a θ u)^(k+1)*(R41_expPole u θ)^2*
    Complex.exp ((u:ℂ)*(D:ℂ)*Complex.I) := by
    simpa only [Q,D,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul] using H
  have hv : charFun ν u=(R41_trueCenteredFactor a θ u)^(k+1) :=
    R41_charFun_centeredSum_eq_power a θ u hθ (k+1)
  have hg : charFun γ' u=(R41_expPole u θ)^2*Complex.exp ((u:ℂ)*(D:ℂ)*Complex.I) := by
    unfold γ' W γ
    rw [R41_charFun_affine,R41_charFun_scaled_gammaTwo θ u hθ]
  rw [H',hg,hv]
  ring


#print axioms R44_auxiliary_common_gamma_law
end StrongMaximalEndpoint
