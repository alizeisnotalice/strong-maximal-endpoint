import StrongMaximal.ChangedActionPoissonAuxLaw
import StrongMaximal.ChangedActionTiltOuterPole

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory Complex
open scoped MeasureTheory

noncomputable def R41_auxAffine (a θ : ℝ) (t : ℕ) (b : ℝ) (x : ℝ) : ℝ :=
  (1-θ)⁻¹*x + (b-(t:ℝ)*saddleMean a θ)

theorem R41_charFun_affine (μ : Measure ℝ) (s b u : ℝ) :
    charFun (μ.map (fun x => s*x+b)) u =
      charFun μ (s*u)*Complex.exp ((u:ℂ)*(b:ℂ)*Complex.I) := by
  rw [charFun_apply_real,charFun_apply_real,
    integral_map (by fun_prop : Measurable (fun x : ℝ => s*x+b)).aemeasurable (by fun_prop),
    ← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem R41_charFun_scaled_gammaTwo (θ u : ℝ) (hθ : θ < 1) :
    charFun (gammaMeasure 2 1) ((1-θ)⁻¹*u) = (R41_expPole u θ)^2 := by
  have e : expMeasure 1 ∗ expMeasure 1 = gammaMeasure 2 1 := by
    simpa only [show expMeasure 1 = gammaMeasure (1:ℝ) 1 by rfl, Nat.cast_zero, zero_add,
      show (0+1:ℕ)=1 by decide, Nat.cast_one, one_add_one_eq_two] using gamma_int_conv_exp 0
  have hpr : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hr : 0 < 1-θ := sub_pos.mpr hθ
  have hChar := R41_charFun_affine (expMeasure 1) (1-θ)⁻¹ 0 u
  simp only [add_zero,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one] at hChar
  rw [expRateOne_map_to_rate hr,exp_rate_charFun hr] at hChar
  have h : charFun (expMeasure 1) ((1-θ)⁻¹*u) = R41_expPole u θ := by
    rw [← hChar]
    simp only [Complex.ofReal_sub,Complex.ofReal_one,R41_expPole,R41_outerDen]
  rw [← e,charFun_conv,h,pow_two]

set_option maxHeartbeats 500000 in
theorem R41_aux_extra_gamma_char (a θ u b : ℝ) (hθ : θ < 1) (k t : ℕ) :
    charFun ((R41_rateOneAux a θ (k+2) (k+1)).map (R41_auxAffine a θ t b)) u =
      (R41_trueCenteredFactor a θ u)^(k+1)*(R41_expPole u θ)^2 *
        Complex.exp ((u:ℂ)*((b+((k+1:ℕ):ℝ)*saddleMean a θ-(t:ℝ)*saddleMean a θ):ℂ)*Complex.I) := by
  let μ := tiltedRateOneSum a θ (k+1)
  let β := gammaMeasure (2:ℝ) 1
  letI : IsProbabilityMeasure β := isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  letI : IsProbabilityMeasure μ := by
    unfold μ tiltedRateOneSum
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable (fun z : Fin (k+1) → ℝ => ∑ i, z i)).aemeasurable).2 inferInstance
  let v := (1-θ)⁻¹*u
  let y := saddleMean a θ
  let B : ℝ := -(((k+1:ℕ):ℝ)*y)
  let C : ℝ := b-(t:ℝ)*y
  let D : ℝ := b+((k+1:ℕ):ℝ)*y-(t:ℝ)*y
  let E (x : ℝ) := Complex.exp ((u:ℂ)*(x:ℂ)*Complex.I)
  have hm : centeredTiltedSum a θ (k+1) = μ.map (fun x => (1-θ)⁻¹*x+B) := by
    simpa only [μ,B,y,sub_eq_add_neg] using R41_centeredTiltedSum_rateOne_map a θ (k+1) hθ
  have e : charFun μ v * E B = (R41_trueCenteredFactor a θ u)^(k+1) :=
    (R41_charFun_affine μ (1-θ)⁻¹ B u).symm.trans
      ((congrArg (fun m => charFun m u) hm.symm).trans (R41_charFun_centeredSum_eq_power a θ u hθ (k+1)))
  have hsum : B+D=C := by unfold B D C; ring
  have hexp : E B * E D = E C := by
    unfold E
    rw [← Complex.exp_add,← hsum]
    congr 1
    push_cast
    ring
  calc
    charFun ((R41_rateOneAux a θ (k+2) (k+1)).map (R41_auxAffine a θ t b)) u =
        charFun (μ ∗ β) v * E C := by
      rw [R41_rateOneAux_extraGamma]
      exact R41_charFun_affine (μ ∗ β) (1-θ)⁻¹ C u
    _ = charFun μ v * charFun β v * E C := by rw [charFun_conv]
    _ = charFun μ v * (R41_expPole u θ)^2 * E C := by
      rw [show charFun β v = _ from R41_charFun_scaled_gammaTwo θ u hθ]
    _ = (charFun μ v * E B)*(R41_expPole u θ)^2 * E D := by rw [← hexp]; ring
    _ = _ := by rw [e]; unfold E D y; push_cast; rfl

#print axioms R41_charFun_affine
#print axioms R41_aux_extra_gamma_char
end StrongMaximalEndpoint
