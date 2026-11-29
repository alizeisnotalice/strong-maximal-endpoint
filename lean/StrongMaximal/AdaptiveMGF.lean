import StrongMaximal.AdaptiveDensityBound
import StrongMaximal.UpperBudgetScalar

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem expOne_mgf {θ : ℝ} (hθ : θ < 1) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂expMeasure 1) =
      ENNReal.ofReal ((1-θ)⁻¹) := by
  let c := 1-θ
  have hc : 0 < c := sub_pos.mpr hθ
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (θ*z))) := by fun_prop
  change (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂volume.withDensity (gammaPDF 1 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_exp_one_density hm]
  have hpt (z : ℝ) :
      gammaPDF 1 1 z * ENNReal.ofReal (Real.exp (θ*z)) =
        ENNReal.ofReal c⁻¹ * gammaPDF 1 c z := by
    by_cases hz : 0 ≤ z
    · rw [exp_one_density, ite_eq_left hz, gammaPDF_of_nonneg hz,
        Real.rpow_one, Real.Gamma_one, div_one,
        show (1:ℝ)-1 = 0 by norm_num, Real.rpow_zero, mul_one,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le,
        ← Real.exp_add]
      congr 1
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      congr 1
      dsimp [c]
      ring
    · rw [exp_one_density, ite_eq_right hz, zero_mul,
        gammaPDF_of_neg (lt_of_not_ge hz), mul_zero]
  change (∫⁻ z : ℝ, gammaPDF 1 1 z * ENNReal.ofReal (Real.exp (θ*z))) = _
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gammaPDF_eq_one zero_lt_one hc, mul_one]

/-- Moment generating function of the actual shifted Bernoulli mixture,
with a genuine real argument rather than only the scale 1/n. -/
theorem incrementLaw_mgf (a : ℝ) {θ : ℝ} (hθ : θ < 1) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂incrementLaw a) =
      ENNReal.ofReal ((1-θ)⁻¹ * ((1-(1+Real.exp a)⁻¹) + (1+Real.exp a)⁻¹*Real.exp (θ*a))) := by
  let p := (1+Real.exp a)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ 1-p := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a]))
  have ht : 0 ≤ (1-θ)⁻¹ := (inv_pos.mpr (sub_pos.mpr hθ)).le
  have he : 0 ≤ Real.exp (θ*a) := (Real.exp_pos _).le
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (θ*z))) := by fun_prop
  rw [incrementLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul, lintegral_map hm (by fun_prop), expOne_mgf hθ]
  have hshift :
      (∫⁻ z, ENNReal.ofReal (Real.exp (θ*(z+a))) ∂expMeasure 1) =
        ENNReal.ofReal (Real.exp (θ*a)) * ENNReal.ofReal ((1-θ)⁻¹) := by
    simp_rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_comm _ (ENNReal.ofReal (Real.exp (θ*a)))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, expOne_mgf hθ]
  rw [hshift]
  change ENNReal.ofReal (1-p) * ENNReal.ofReal ((1-θ)⁻¹) +
    ENNReal.ofReal p * (ENNReal.ofReal (Real.exp (θ*a)) * ENNReal.ofReal ((1-θ)⁻¹)) = _
  rw [← ENNReal.ofReal_mul he, ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hq,
    ← ENNReal.ofReal_add (mul_nonneg hq ht) (mul_nonneg hp (mul_nonneg he ht))]
  congr 1
  ring

theorem mean_action_le_mu {μ : ℝ} (hμ : μ = 1+Real.exp (-μ)) (a : ℝ) :
    1 + a*(1+Real.exp a)⁻¹ ≤ μ := by
  have he : Real.exp (a-μ) = Real.exp a * (μ-1) := by
    rw [sub_eq_add_neg, Real.exp_add]
    have hh : Real.exp (-μ) = μ-1 := by linarith
    rw [hh]
  have hA : a ≤ (μ-1)*(1+Real.exp a) := by nlinarith [Real.add_one_le_exp (a-μ),he]
  rw [← div_eq_mul_inv]
  linarith [(div_le_iff₀ (show 0 < 1+Real.exp a by positivity)).2 hA]

#print axioms incrementLaw_mgf
#print axioms mean_action_le_mu

theorem exp_le_quadratic_exp {z : ℝ} (hz : 0 ≤ z) :
    Real.exp z ≤ 1+z+z^2*Real.exp z := by
  by_cases h : z ≤ 1
  · have hq := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg hz]))).2
    have he : 1 ≤ Real.exp z := by simpa using Real.exp_le_exp.mpr hz
    nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr he)]
  · have hq : 1 ≤ z^2 := one_le_pow₀ (le_of_not_ge h)
    have he := mul_le_mul_of_nonneg_right hq (Real.exp_pos z).le
    nlinarith

theorem a_sq_exp_tail_bound {a : ℝ} (ha : 0 ≤ a) :
    a^2 * Real.exp (-a/2) ≤ 16 := by
  have hlin := Real.add_one_le_exp (a/4)
  have h : a/4 ≤ Real.exp (a/4) := by linarith
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ a/4) h 2
  have he := mul_le_mul_of_nonneg_right hq (Real.exp_pos (-a/2)).le
  rw [← Real.exp_nat_mul, ← Real.exp_add, show (2:ℕ)* (a/4) + -a/2 = 0 by norm_num; ring,
    Real.exp_zero] at he
  nlinarith

theorem expGeom_mgf_bound {θ : ℝ} (_ht : 0 ≤ θ) (ht1 : θ ≤ 1/2) :
    (1-θ)⁻¹ ≤ Real.exp (θ+2*θ^2) := by
  have hc : 0 < 1-θ := by linarith
  have hle2 : (1-θ)⁻¹ ≤ (2:ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hc]
    linarith
  have hdiff : (1-θ)⁻¹-1 = θ+θ^2*(1-θ)⁻¹ := by
    field_simp [hc.ne']
    <;> ring
  apply (Real.log_le_iff_le_exp (inv_pos.mpr hc)).mp
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [hdiff] at hl
  exact hl.trans (by nlinarith [mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr hle2)])

set_option maxHeartbeats 500000 in
/-- Uniform small-positive-parameter MGF upper bound for the actual law.
The explicit constant 18 is sufficient for the manuscript's Chernoff
large-deviation argument and is independent of the chosen action. -/
theorem incrementLaw_mgf_le {a θ μ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1/2)
    (hμ : μ = 1+Real.exp (-μ)) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂incrementLaw a) ≤
      ENNReal.ofReal (Real.exp (μ*θ+18*θ^2)) := by
  let p := (1+Real.exp a)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a])
  have hpe : p ≤ Real.exp (-a) := by
    dsimp [p]
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (show 0 < 1+Real.exp a by positivity) (Real.exp_pos a)).2 (by linarith)
  have hθa : θ*a ≤ a/2 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hθ1)]
  have htail : p*a^2*Real.exp (θ*a) ≤ 16 := by
    calc
      _ ≤ Real.exp (-a)*a^2*Real.exp (a/2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpe (sq_nonneg a))
          (Real.exp_le_exp.mpr hθa) (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (sq_nonneg a))
      _ = a^2*(Real.exp (-a)*Real.exp (a/2)) := by ring
      _ = a^2*Real.exp (-a/2) := by
        rw [← Real.exp_add, show -a+a/2 = -a/2 by ring]
      _ ≤ _ := a_sq_exp_tail_bound ha
  have hNum : (1-p)+p*Real.exp (θ*a) ≤ Real.exp (a*p*θ+16*θ^2) := by
    have hh := mul_le_mul_of_nonneg_left (exp_le_quadratic_exp (mul_nonneg hθ ha)) hp
    have hb : p*(θ*a)^2*Real.exp (θ*a) ≤ (16:ℝ)*θ^2 := by
      have h := mul_le_mul_of_nonneg_right htail (sq_nonneg θ)
      nlinarith
    exact (show (1-p)+p*Real.exp (θ*a) ≤ 1+(a*p*θ+16*θ^2) by nlinarith).trans
      (by rw [add_comm (1:ℝ)]; exact Real.add_one_le_exp _)
  have hθlt : θ < 1 := by linarith
  rw [incrementLaw_mgf a hθlt]
  apply ENNReal.ofReal_le_ofReal
  change (1-θ)⁻¹*((1-p)+p*Real.exp (θ*a)) ≤ _
  have hNum0 : 0 ≤ (1-p)+p*Real.exp (θ*a) := add_nonneg (sub_nonneg.mpr hp1)
    (mul_nonneg hp (Real.exp_pos _).le)
  calc
    _ ≤ Real.exp (θ+2*θ^2) * Real.exp (a*p*θ+16*θ^2) :=
      mul_le_mul (expGeom_mgf_bound hθ hθ1) hNum hNum0 (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hμmax : 1+a*p ≤ μ := mean_action_le_mu hμ a
      nlinarith [mul_le_mul_of_nonneg_right hμmax hθ]

#print axioms incrementLaw_mgf_le

end StrongMaximalEndpoint

