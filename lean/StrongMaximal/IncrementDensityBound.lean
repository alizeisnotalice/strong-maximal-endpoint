import StrongMaximal.UpperBudgetPointwise

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem exp_one_density (z : ℝ) :
    gammaPDF 1 1 z = if 0 ≤ z then ENNReal.ofReal (Real.exp (-z)) else 0 := by
  have h := (intGammaDensity_eq 0 z).symm
  simpa only [Nat.cast_zero, zero_add, intGammaDensity, pow_zero, one_mul,
    Nat.factorial_zero, Nat.cast_one, div_one] using h

theorem measurable_exp_one_density : Measurable (gammaPDF 1 1) :=
  ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)

/-- Exact translation of a Lebesgue density. -/
theorem map_add_withDensity (f : ℝ → ℝ≥0∞) (hf : Measurable f) (a : ℝ) :
    (volume.withDensity f).map (fun z => z+a) =
      volume.withDensity (fun z => f (z-a)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hfm : Measurable (fun z => f (z-a)) := hf.comp (measurable_id.sub_const a)
  have hgm : Measurable (fun z => g (z+a)) := hg.comp (measurable_id.add_const a)
  rw [lintegral_map hg (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hf hgm,
    lintegral_withDensity_eq_lintegral_mul _ hfm hg]
  change (∫⁻ z : ℝ, f z * g (z+a)) = (∫⁻ z : ℝ, f (z-a) * g z)
  rw [← lintegral_add_right_eq_self (fun z => f (z-a) * g z) a]
  apply lintegral_congr
  intro z
  simp

/-- Every single action, including both endpoint actions, has actual
conditional increment law dominated by twice the rate-one exponential
measure. -/
theorem incrementLaw_le_two_exp {a : ℝ} (ha : 0 ≤ a) :
    incrementLaw a ≤ (2 : ℝ≥0∞) • expMeasure 1 := by
  let f := gammaPDF 1 1
  let p := (1 + Real.exp a)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a])
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hpeq : p * Real.exp a ≤ 1 := by
    dsimp [p]
    rw [inv_mul_eq_div, div_le_one (by positivity : 0 < 1+Real.exp a)]
    linarith
  change ENNReal.ofReal (1-p) • volume.withDensity f +
    ENNReal.ofReal p • (volume.withDensity f).map (fun z => z+a) ≤ _ 
  rw [map_add_withDensity f measurable_exp_one_density]
  have hfm : Measurable (fun z => f (z-a)) :=
    measurable_exp_one_density.comp (measurable_id.sub_const a)
  have hLdens : Measurable (ENNReal.ofReal (1-p) • f) :=
    measurable_const.smul measurable_exp_one_density
  rw [← withDensity_smul (ENNReal.ofReal (1-p)) measurable_exp_one_density,
    ← withDensity_smul _ hfm, ← withDensity_add_left hLdens]
  change volume.withDensity ((ENNReal.ofReal (1-p)) • f +
      ENNReal.ofReal p • fun z => f (z-a)) ≤
    (2 : ℝ≥0∞) • volume.withDensity f
  rw [← withDensity_smul _ measurable_exp_one_density]
  apply withDensity_mono
  apply ae_of_all
  intro z
  change ENNReal.ofReal (1-p) * f z + ENNReal.ofReal p * f (z-a) ≤ 2 * f z
  dsimp only [f]
  rw [exp_one_density, exp_one_density]
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz]
    have hL : ENNReal.ofReal (1-p) * ENNReal.ofReal (Real.exp (-z)) ≤
        ENNReal.ofReal (Real.exp (-z)) := by
      have hcoef : ENNReal.ofReal (1-p) ≤ (1 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (mul_le_mul' hcoef le_rfl).trans_eq (one_mul _)
    have hR : ENNReal.ofReal p * (if 0 ≤ z-a then ENNReal.ofReal (Real.exp (-(z-a))) else 0) ≤
        ENNReal.ofReal (Real.exp (-z)) := by
      by_cases hza : 0 ≤ z-a
      · rw [ite_eq_left hza, ← ENNReal.ofReal_mul hp, show -(z-a) = a + -z by ring,
          Real.exp_add, ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (by
          simpa using mul_le_mul_of_nonneg_right hpeq (Real.exp_pos (-z)).le)
      · simp [hza]
    rw [two_mul]
    exact add_le_add hL hR
  · have hza : ¬0 ≤ z-a := by linarith
    simp [hz,hza]

theorem quantileLog_law_le_two_exp {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    unitRankUniform.map (quantileLog r) ≤ (2 : ℝ≥0∞) • expMeasure 1 := by
  obtain ⟨a,ha,he⟩ := quantile_logLaw hr hr1
  rw [he]
  exact incrementLaw_le_two_exp ha

#print axioms map_add_withDensity
#print axioms incrementLaw_le_two_exp
#print axioms quantileLog_law_le_two_exp
end StrongMaximalEndpoint

