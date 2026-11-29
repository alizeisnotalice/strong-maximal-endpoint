import StrongMaximal.ChangedActionLeftMGF

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal

theorem R41_tiltedIncrement_zero (a : ℝ) :
    tiltedIncrement a 0 = incrementLaw a := by
  unfold tiltedIncrement actionMGF
  simp only [zero_mul,weightExp,Real.exp_zero,ENNReal.ofReal_one,lintegral_one,
    measure_univ,inv_one,one_smul]
  exact withDensity_one

theorem R41_centeredTiltedSum_probability (a θ : ℝ) (t : ℕ) (hθ : θ < 1) :
    IsProbabilityMeasure (centeredTiltedSum a θ t) := by
  letI : IsProbabilityMeasure (tiltedIncrement a θ) := tiltedIncrement_probability a θ hθ
  unfold centeredTiltedSum
  exact (Measure.isProbabilityMeasure_map_iff (show Measurable
    (fun z : Fin t → ℝ => (∑ i, z i)-(t:ℝ)*saddleMean a θ) by fun_prop).aemeasurable).2 inferInstance

theorem R41_centeredTiltedSum_zero (a θ : ℝ) (hθ : θ < 1) :
    centeredTiltedSum a θ 0 = Measure.dirac 0 := by
  letI : IsProbabilityMeasure (tiltedIncrement a θ) := tiltedIncrement_probability a θ hθ
  unfold centeredTiltedSum
  simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_zero,zero_mul,sub_zero]
  rw [Measure.map_const,measure_univ,one_smul]

theorem R41_centeredSum_left_mgf (a q : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 3) (hq : 0 ≤ q)
    (t : ℕ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-q*z)) ∂centeredTiltedSum a 0 t) ≤
      ENNReal.ofReal (Real.exp ((t:ℝ)*(6*q^2))) := by
  induction t with
  | zero =>
    rw [R41_centeredTiltedSum_zero a 0 (by norm_num)]
    rw [lintegral_dirac' _ (by fun_prop)]
    simp
  | succ t ih =>
    let m := saddleMean a 0
    let μ := incrementLaw a
    let ν := centeredTiltedSum a 0 t
    letI : IsProbabilityMeasure ν := R41_centeredTiltedSum_probability a 0 t (by norm_num)
    let F := fun z : ℝ => ENNReal.ofReal (Real.exp (-q*z))
    let G := fun z : ℝ×ℝ => F (z.1+z.2-m)
    have hF : Measurable F := by unfold F; fun_prop
    have hG : Measurable G := hF.comp (by fun_prop)
    rw [centeredTiltedSum_succ_law a 0 (by norm_num) t,R41_tiltedIncrement_zero]
    change (∫⁻ z, F z ∂(μ.prod ν).map (fun z => z.1+z.2-m)) ≤ _
    rw [lintegral_map hF (by fun_prop : Measurable (fun z : ℝ×ℝ => z.1+z.2-m))]
    change (∫⁻ z, G z ∂μ.prod ν) ≤ _
    rw [lintegral_prod _ hG.aemeasurable]
    have hProd (x y : ℝ) : G (x,y) = ENNReal.ofReal (Real.exp (-q*(x-m)))*F y := by
      unfold G F
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      congr 2
      ring
    have e : (∫⁻ x, ∫⁻ y, G (x,y) ∂ν ∂μ) =
        (∫⁻ x, ENNReal.ofReal (Real.exp (-q*(x-m))) ∂μ)*(∫⁻ y, F y ∂ν) := by
      simp_rw [hProd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_mul_const _ (by fun_prop)]
    rw [e]
    have hM := R41_increment_center_left_mgf a q ha0 ha hq
    refine (mul_le_mul' hM ih).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    push_cast
    ring

theorem R41_centeredSum_left_tail (a x : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 3) (hx : 0 ≤ x)
    {t : ℕ} (ht : 0 < t) :
    centeredTiltedSum a 0 t (Iic (-x)) ≤
      ENNReal.ofReal (Real.exp (-x^2/(24*(t:ℝ)))) := by
  let T := (t:ℝ)
  let q := x/(12*T)
  have hT : 0 < T := by unfold T; exact_mod_cast ht
  have hq : 0 ≤ q := by unfold q; positivity
  let F := fun z : ℝ => ENNReal.ofReal (Real.exp (-q*z))
  let μ := centeredTiltedSum a 0 t
  let ε := ENNReal.ofReal (Real.exp (q*x))
  have hF : Measurable F := by unfold F; fun_prop
  have hε : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hSub : Iic (-x) ⊆ {z | ε ≤ F z} := by
    intro z hz
    have hz' : z ≤ -x := hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hz' hq]))
  change μ (Iic (-x)) ≤ _
  calc
    _ ≤ μ {z | ε ≤ F z} := measure_mono hSub
    _ ≤ (∫⁻ z, F z ∂μ)/ε := meas_ge_le_lintegral_div hF.aemeasurable hε ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (T*(6*q^2)))/ε :=
      ENNReal.div_le_div_right (R41_centeredSum_left_mgf a q ha0 ha hq t) ε
    _ = _ := by
      unfold ε
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _),← Real.exp_sub]
      congr 2
      unfold q
      field_simp
      <;> ring

#print axioms R41_centeredSum_left_mgf
#print axioms R41_centeredSum_left_tail
end StrongMaximalEndpoint
