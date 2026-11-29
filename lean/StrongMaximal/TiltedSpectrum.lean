import StrongMaximal.PayoffTilt
import IncrementCharacteristic
import Mathlib.MeasureTheory.Integral.Pi

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem exp_rate_density {r : ℝ} (hr : 0 < r) (z : ℝ) :
    gammaPDF 1 r z =
      if 0 ≤ z then ENNReal.ofReal (r*Real.exp (-r*z)) else 0 := by
  split_ifs with hz
  · rw [gammaPDF_of_nonneg hz, Real.rpow_one, Real.Gamma_one, div_one,
      show (1:ℝ)-1 = 0 by norm_num, Real.rpow_zero, mul_one, neg_mul]
  · exact gammaPDF_of_neg (lt_of_not_ge hz)

private theorem measurable_exp_rate_density (r : ℝ) (hr : 0 < r) :
    Measurable (gammaPDF 1 r) := by
  rw [show gammaPDF 1 r = (fun z : ℝ => if 0 ≤ z then ENNReal.ofReal (r*Real.exp (-r*z)) else 0) from
    funext (exp_rate_density hr)]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) measurable_const

/-- Rate-one law weighted by e^{θz} is exactly (1−θ)⁻¹ times
the rate-(1−θ) exponential law, as a statement about arbitrary observables. -/
theorem expOne_tilt_lintegral {θ : ℝ} (hθ : θ < 1) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ z, weightExp (θ*z)*g z ∂expMeasure 1) =
      ENNReal.ofReal ((1-θ)⁻¹)*(∫⁻ z, g z ∂expMeasure (1-θ)) := by
  let r := 1-θ
  have hr : 0 < r := sub_pos.mpr hθ
  change (∫⁻ z, weightExp (θ*z)*g z ∂volume.withDensity (gammaPDF 1 1)) =
    ENNReal.ofReal r⁻¹*(∫⁻ z, g z ∂volume.withDensity (gammaPDF 1 r))
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_exp_one_density (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_exp_rate_density r hr) hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  change gammaPDF 1 1 z*(weightExp (θ*z)*g z) =
    ENNReal.ofReal r⁻¹*(gammaPDF 1 r z*g z)
  rw [exp_one_density, exp_rate_density hr]
  split_ifs with hz
  · unfold weightExp
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hr).le,
      ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    congr 2
    unfold r
    ring
  · simp

theorem tiltedActionP_nonneg (a θ : ℝ) : 0 ≤ tiltedActionP a θ := by
  unfold tiltedActionP
  apply div_nonneg (mul_nonneg (actionP_pos a).le (Real.exp_nonneg _))
  have h : 0 ≤ 1-actionP a := sub_nonneg.mpr (actionP_le_one a)
  linarith [mul_nonneg (actionP_pos a).le (Real.exp_nonneg (a*θ))]

theorem tiltedActionP_le_one (a θ : ℝ) : tiltedActionP a θ ≤ 1 := by
  unfold tiltedActionP
  have h : 0 ≤ 1-actionP a := sub_nonneg.mpr (actionP_le_one a)
  have hn := mul_pos (actionP_pos a) (Real.exp_pos (a*θ))
  have hd : 0 < 1+actionP a*(Real.exp (a*θ)-1) := by linarith
  exact (div_le_iff₀ hd).2 (by linarith)

set_option maxHeartbeats 400000 in
/-- Actual tilted measure is a shifted Bernoulli mixture of rate 1−θ
exponentials with the exact posterior Bernoulli weight p_θ. -/
theorem tiltedIncrement_mixture (a θ : ℝ) (hθ : θ < 1) :
    tiltedIncrement a θ =
      ENNReal.ofReal (1-tiltedActionP a θ) • expMeasure (1-θ) +
      ENNReal.ofReal (tiltedActionP a θ) • (expMeasure (1-θ)).map (fun z => z+a) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [tiltedIncrement_lintegral hg, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, smul_eq_mul, smul_eq_mul, lintegral_map hg (by fun_prop)]
  let p := actionP a
  let r := 1-θ
  let B := (1-p)+p*Real.exp (a*θ)
  have hr : 0 < r := sub_pos.mpr hθ
  have hp : 0 ≤ p := (actionP_pos a).le
  have hq : 0 ≤ 1-p := sub_nonneg.mpr (actionP_le_one a)
  have hB : 0 < B := add_pos_of_nonneg_of_pos hq (mul_pos (actionP_pos a) (Real.exp_pos _))
  unfold incrementLaw
  change (actionMGF a θ)⁻¹*(∫⁻ z, weightExp (θ*z)*g z
    ∂(ENNReal.ofReal (1-p) • expMeasure 1 + ENNReal.ofReal p • (expMeasure 1).map (fun z => z+a))) = _
  have hwg : Measurable (fun z : ℝ => weightExp (θ*z)*g z) :=
    (by fun_prop : Measurable (fun z : ℝ => weightExp (θ*z))).mul hg
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul, lintegral_map hwg (by fun_prop), expOne_tilt_lintegral hθ hg]
  have hshift : (∫⁻ z, weightExp (θ*(z+a))*g (z+a) ∂expMeasure 1) =
      weightExp (θ*a)* (ENNReal.ofReal r⁻¹*(∫⁻ z, g (z+a) ∂expMeasure r)) := by
    simp_rw [mul_add, ← weightExp_mul, mul_comm (weightExp (θ * _)) (weightExp (θ*a)), mul_assoc]
    have hs : Measurable (fun z : ℝ => g (z+a)) := hg.comp (by fun_prop)
    rw [lintegral_const_mul _ (by fun_prop), expOne_tilt_lintegral hθ hs]
  rw [hshift, mul_add]
  have hmg : actionMGF a θ = ENNReal.ofReal (r⁻¹*B) := by
    unfold actionMGF weightExp
    rw [incrementLaw_mgf a hθ, mul_comm θ a]
    rfl
  have hmg0 : 0 ≤ r⁻¹ * B := mul_nonneg (inv_pos.mpr hr).le hB.le
  have hθp : tiltedActionP a θ = p*Real.exp (a*θ)/B := by
    unfold tiltedActionP B p
    congr 1
    ring
  have hcoef1 : (actionMGF a θ)⁻¹ * ENNReal.ofReal (1-p)*ENNReal.ofReal r⁻¹ =
      ENNReal.ofReal (1-tiltedActionP a θ) := by
    rw [hmg, ← ENNReal.ofReal_inv_of_pos (mul_pos (inv_pos.mpr hr) hB),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hmg0),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hmg0) hq), hθp]
    congr 1
    field_simp [hr.ne',hB.ne']
    unfold B
    ring
  have hcoef2 : (actionMGF a θ)⁻¹*ENNReal.ofReal p*weightExp (θ*a)*ENNReal.ofReal r⁻¹ =
      ENNReal.ofReal (tiltedActionP a θ) := by
    unfold weightExp
    rw [hmg, ← ENNReal.ofReal_inv_of_pos (mul_pos (inv_pos.mpr hr) hB),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hmg0),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hmg0) hp),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (inv_nonneg.mpr hmg0) hp) (Real.exp_nonneg _)), hθp,
      mul_comm θ a]
    congr 1
    field_simp [hr.ne',hB.ne']
  rw [← hcoef1, ← hcoef2]
  ac_rfl

#print axioms expOne_tilt_lintegral
#print axioms tiltedIncrement_mixture

theorem exp_rate_charFun {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    charFun (expMeasure r) ξ = (r:ℂ)/(r-(ξ:ℂ)*Complex.I) := by
  rw [charFun_apply_real]
  change (∫ x : ℝ, Complex.exp ((ξ : ℂ)*(x : ℂ)*Complex.I)
    ∂(volume.withDensity (gammaPDF 1 r))) = _
  have hfin : ∀ᵐ x : ℝ ∂(volume:Measure ℝ), gammaPDF 1 r x < ⊤ :=
    Filter.Eventually.of_forall fun x => by
      rw [exp_rate_density hr]
      split_ifs <;> simp
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_exp_rate_density r hr) hfin]
  have hfun : (fun x : ℝ => (gammaPDF 1 r x).toReal •
      Complex.exp ((ξ : ℂ)*(x : ℂ)*Complex.I)) =
      (Ici (0 : ℝ)).indicator
        (fun x : ℝ => (r:ℂ)*Complex.exp (((ξ:ℂ)*Complex.I-r)*x)) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [exp_rate_density hr, if_pos hx,
        ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_nonneg _)),
        indicator_of_mem hx, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [exp_rate_density hr, if_neg hx, ENNReal.toReal_zero, zero_smul, indicator_of_notMem hx]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul]
  have ha : ((ξ:ℂ)*Complex.I-r).re < 0 := by simpa [Complex.mul_re] using hr
  rw [integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show (ξ:ℂ)*Complex.I-r = -((r:ℂ)-(ξ:ℂ)*Complex.I) by ring, div_neg]
  rw [neg_div, neg_neg, ← mul_div_assoc, mul_one]

private theorem tiltFourier_integrable (ξ : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun x : ℝ => Complex.exp ((ξ:ℂ)*(x:ℂ)*Complex.I)) ν := by
  apply Integrable.of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem tiltedIncrement_charFun (a θ ξ : ℝ) (hθ : θ < 1) :
    let p := tiltedActionP a θ
    let r := 1-θ
    charFun (tiltedIncrement a θ) ξ =
      ((r:ℂ)/(r-(ξ:ℂ)*Complex.I)) *
        (((1-p:ℝ):ℂ)+(p:ℂ)*Complex.exp ((ξ:ℂ)*(a:ℂ)*Complex.I)) := by
  let p := tiltedActionP a θ
  let r := 1-θ
  have hr : 0 < r := sub_pos.mpr hθ
  have hp : 0 ≤ p := tiltedActionP_nonneg a θ
  have hq : 0 ≤ 1-p := sub_nonneg.mpr (tiltedActionP_le_one a θ)
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure ((expMeasure r).map (fun x : ℝ => x+a)) :=
    (Measure.isProbabilityMeasure_map_iff (show Measurable (fun x : ℝ => x+a) by fun_prop).aemeasurable).2 inferInstance
  rw [tiltedIncrement_mixture a θ hθ, charFun_apply_real]
  change (∫ x : ℝ, Complex.exp ((ξ:ℂ)*(x:ℂ)*Complex.I)
    ∂(ENNReal.ofReal (1-p) • expMeasure r +
      ENNReal.ofReal p • (expMeasure r).map (fun x : ℝ => x+a))) = _
  rw [integral_add_measure
    ((tiltFourier_integrable ξ (expMeasure r)).smul_measure (by simp))
    ((tiltFourier_integrable ξ ((expMeasure r).map (fun x : ℝ => x+a))).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hq, ENNReal.toReal_ofReal hp,
    ← charFun_apply_real, ← charFun_apply_real, charFun_map_add_const, exp_rate_charFun hr]
  simp only [Complex.real_smul, RCLike.inner_apply, Complex.ofReal_mul, starRingEnd_apply, star_trivial]
  unfold p r
  ring

theorem tiltedIncrement_charFun_norm_le_rate (a θ ξ : ℝ) (hθ : θ < 1) :
    ‖charFun (tiltedIncrement a θ) ξ‖ ≤ (1-θ)/Real.sqrt ((1-θ)^2+ξ^2) := by
  let p := tiltedActionP a θ
  let r := 1-θ
  have hr : 0 < r := sub_pos.mpr hθ
  have hn : ‖(r:ℂ)-(ξ:ℂ)*Complex.I‖ = Real.sqrt (r^2+ξ^2) := by
    rw [Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hb : ‖((1-p:ℝ):ℂ)+(p:ℂ)*Complex.exp ((ξ:ℂ)*(a:ℂ)*Complex.I)‖ ≤ 1 := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_of_nonneg (tiltedActionP_nonneg a θ),
      Complex.norm_of_nonneg (sub_nonneg.mpr (tiltedActionP_le_one a θ))]
    simp [p, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [tiltedIncrement_charFun a θ ξ hθ]
  rw [norm_mul, norm_div]
  change ‖(r:ℂ)‖ / ‖(r:ℂ)-(ξ:ℂ)*Complex.I‖ * _ ≤ _
  rw [Complex.norm_of_nonneg hr.le, hn]
  exact (mul_le_mul_of_nonneg_left hb (div_nonneg hr.le (Real.sqrt_nonneg _))).trans_eq (mul_one _)

/-- Concrete uniform full-axis spectral envelope, valid on the entire
nonnegative tilt regime, hence on the manuscript's smaller tilt band. -/
theorem tiltedIncrement_charFun_norm_le (a θ ξ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    ‖charFun (tiltedIncrement a θ) ξ‖ ≤ 1/Real.sqrt (1+ξ^2) := by
  refine (tiltedIncrement_charFun_norm_le_rate a θ ξ hθ).trans ?_
  let r := 1-θ
  have hr : 0 < r := sub_pos.mpr hθ
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hr2 : r^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ 1+r by positivity)]
  have hD : 0 < Real.sqrt (r^2+ξ^2) := Real.sqrt_pos.2 (by positivity)
  have hD' : 0 < Real.sqrt (1+ξ^2) := Real.sqrt_pos.2 (by positivity)
  change r/Real.sqrt (r^2+ξ^2) ≤ 1/Real.sqrt (1+ξ^2)
  apply (div_le_div_iff₀ hD hD').2
  rw [one_mul]
  have hs : r^2*(1+ξ^2) ≤ r^2+ξ^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr2) (sq_nonneg ξ)]
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le] at hh
  exact hh

#print axioms exp_rate_charFun
#print axioms tiltedIncrement_charFun
#print axioms tiltedIncrement_charFun_norm_le_rate
#print axioms tiltedIncrement_charFun_norm_le

/-- The exact physical centered law whose density is g_t in R41. -/
noncomputable def centeredTiltedSum (a θ : ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => tiltedIncrement a θ)).map
    (fun z : Fin n → ℝ => (∑ i, z i)-(n:ℝ)*saddleMean a θ)

theorem centeredTiltedSum_charFun (a θ ξ : ℝ) (hθ : θ < 1) (n : ℕ) :
    charFun (centeredTiltedSum a θ n) ξ =
      (charFun (tiltedIncrement a θ) ξ)^n *
        Complex.exp ((ξ:ℂ)*(-(n:ℝ)*saddleMean a θ:ℝ)*Complex.I) := by
  letI : ∀ i : Fin n, IsProbabilityMeasure (tiltedIncrement a θ) :=
    fun _ => tiltedIncrement_probability a θ hθ
  let m := Measure.pi (fun _ : Fin n => tiltedIncrement a θ)
  let S := fun z : Fin n → ℝ => ∑ i, z i
  have hm : Measurable S := by dsimp [S]; fun_prop
  have hS : charFun (m.map S) ξ = (charFun (tiltedIncrement a θ) ξ)^n := by
    simp only [charFun_apply_real]
    rw [integral_map hm.aemeasurable
        (show Measurable (fun x : ℝ => Complex.exp ((ξ:ℂ)*(x:ℂ)*Complex.I)) by fun_prop).aestronglyMeasurable]
    have hp : (∏ _i : Fin n, ∫ x : ℝ, Complex.exp ((ξ:ℂ)*(x:ℂ)*Complex.I) ∂tiltedIncrement a θ) =
        (∫ x : ℝ, Complex.exp ((ξ:ℂ)*(x:ℂ)*Complex.I) ∂tiltedIncrement a θ)^n := by simp
    rw [← hp, ← integral_fintype_prod_eq_prod]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      unfold S
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  unfold centeredTiltedSum
  change charFun (m.map (fun z => S z-(n:ℝ)*saddleMean a θ)) ξ = _
  rw [show (fun z => S z-(n:ℝ)*saddleMean a θ) =
      (fun x : ℝ => x+(-(n:ℝ)*saddleMean a θ)) ∘ S by ext z; simp; ring,
    ← Measure.map_map (by fun_prop) hm, charFun_map_add_const, hS]
  simp [RCLike.inner_apply, Complex.ofReal_mul]

theorem centeredTiltedSum_charFun_norm_le (a θ ξ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (n : ℕ) :
    ‖charFun (centeredTiltedSum a θ n) ξ‖ ≤ (1/Real.sqrt (1+ξ^2))^n := by
  rw [centeredTiltedSum_charFun a θ ξ hθ n, norm_mul, norm_pow,
    show ‖Complex.exp ((ξ:ℂ)*(-(n:ℝ)*saddleMean a θ:ℝ)*Complex.I)‖=1 by
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im], mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (tiltedIncrement_charFun_norm_le a θ ξ hθ0 hθ) _

theorem centeredTiltedSum_small_frequency (a θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (n : ℕ) {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    ‖charFun (centeredTiltedSum a θ n) ξ‖ ≤ Real.exp (-(n:ℝ)*ξ^2/4) := by
  have hs : ξ^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
  have hp : 0 < 1+ξ^2 := by positivity
  have hl : ξ^2/2 ≤ Real.log (1+ξ^2) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (sq_nonneg ξ))
    apply (le_div_iff₀ (by positivity : 0 < ξ^2+2)).2
    nlinarith only [mul_nonneg (sq_nonneg ξ) (sub_nonneg.mpr hs)]
  have heq : 1/Real.sqrt (1+ξ^2) = Real.exp (-Real.log (1+ξ^2)/2) := by
    rw [neg_div, Real.exp_neg]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]
    congr 1
    ring
  refine (centeredTiltedSum_charFun_norm_le a θ ξ hθ0 hθ n).trans ?_
  rw [heq, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)])

#print axioms centeredTiltedSum_charFun
#print axioms centeredTiltedSum_charFun_norm_le
#print axioms centeredTiltedSum_small_frequency

/-- Uniform concrete polynomial decay of every derivative's Fourier
integrand on the outer frequencies; j is the spatial derivative order. -/
theorem centeredTiltedSum_weighted_outer (a θ ξ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (n j : ℕ) (hξ : 0 < |ξ|) :
    |ξ|^j * ‖charFun (centeredTiltedSum a θ n) ξ‖ ≤ |ξ|^j / |ξ|^n := by
  have he : |ξ| ≤ Real.sqrt (1+ξ^2) := by
    have hh : Real.sqrt (ξ^2) ≤ Real.sqrt (1+ξ^2) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_sq_eq_abs] at hh
  have h1 : 1/Real.sqrt (1+ξ^2) ≤ 1/|ξ| := one_div_le_one_div_of_le hξ he
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1/Real.sqrt (1+ξ^2)) h1 n
  have h3 := (centeredTiltedSum_charFun_norm_le a θ ξ hθ0 hθ n).trans h2
  rw [div_pow, one_pow] at h3
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by rw [← mul_div_assoc, mul_one])

#print axioms centeredTiltedSum_weighted_outer
end StrongMaximalEndpoint
