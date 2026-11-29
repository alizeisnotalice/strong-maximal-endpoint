import FixedGammaBernoulli
import StrongMaximal.IncrementDensityBound

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

noncomputable def positiveGammaDensity (k : ℕ) (x : ℝ) : ℝ :=
  max x 0 ^ k * Real.exp (-x) / (k.factorial : ℝ)

theorem continuous_positiveGammaDensity (k : ℕ) : Continuous (positiveGammaDensity k) := by
  unfold positiveGammaDensity
  fun_prop

theorem positiveGammaDensity_nonneg (k : ℕ) (x : ℝ) :
    0 ≤ positiveGammaDensity k x := by unfold positiveGammaDensity; positivity

theorem positiveGammaDensity_le_one (k : ℕ) (hk : 0 < k) (x : ℝ) :
    positiveGammaDensity k x ≤ 1 := by
  by_cases hx : 0 ≤ x
  · unfold positiveGammaDensity
    rw [max_eq_left hx, mul_comm (x^k), mul_div_assoc]
    have hb := Real.pow_div_factorial_le_exp x hx k
    calc
      Real.exp (-x) * (x ^ k / ↑k.factorial) ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · simp [positiveGammaDensity, max_eq_right (le_of_not_ge hx), zero_pow hk.ne']

theorem gammaPDF_eq_real_continuous {k : ℕ} (hk : 0 < k) (x : ℝ) :
    gammaPDF ((k : ℝ)+1) 1 x = ENNReal.ofReal (positiveGammaDensity k x) := by
  rw [← intGammaDensity_eq]
  by_cases hx : 0 ≤ x
  · simp [intGammaDensity, hx, positiveGammaDensity, max_eq_left hx]
  · simp [intGammaDensity, hx, positiveGammaDensity, max_eq_right (le_of_not_ge hx), zero_pow hk.ne']

noncomputable def gammaConvolvedDensity (k : ℕ) (ν : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, positiveGammaDensity k (x-y) ∂ν

theorem gammaConvolvedDensity_nonneg (k : ℕ) (ν : Measure ℝ) (x : ℝ) :
    0 ≤ gammaConvolvedDensity k ν x :=
  integral_nonneg (fun y => positiveGammaDensity_nonneg k (x-y))

theorem continuous_gammaConvolvedDensity (k : ℕ) (hk : 0 < k)
    (ν : Measure ℝ) [IsFiniteMeasure ν] : Continuous (gammaConvolvedDensity k ν) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold gammaConvolvedDensity
  apply continuousAt_of_dominated (bound := fun _ : ℝ => (1 : ℝ))
  · exact Eventually.of_forall fun v =>
      ((continuous_positiveGammaDensity k).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (positiveGammaDensity_nonneg k _)]
      exact positiveGammaDensity_le_one k hk _
  · exact integrable_const _
  · exact Eventually.of_forall fun y =>
      ((continuous_positiveGammaDensity k).comp (continuous_id.sub continuous_const)).continuousAt

theorem sum_gamma_withDensity (k : ℕ) (hk : 0 < k)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ((gammaMeasure ((k:ℝ)+1) 1).prod ν).map (fun z : ℝ × ℝ => z.1+z.2) =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (gammaConvolvedDensity k ν x)) := by
  let q : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (positiveGammaDensity k x)
  have hq : Measurable q := (continuous_positiveGammaDensity k).measurable.ennreal_ofReal
  have hdd : Measurable (fun x => ENNReal.ofReal (gammaConvolvedDensity k ν x)) :=
    (continuous_gammaConvolvedDensity k hk ν).measurable.ennreal_ofReal
  have hprob : IsProbabilityMeasure (gammaMeasure ((k:ℝ)+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have hgamma : gammaMeasure ((k:ℝ)+1) 1 = (volume : Measure ℝ).withDensity q := by
    unfold gammaMeasure
    congr 1
    funext x
    exact gammaPDF_eq_real_continuous hk x
  have hexp (x : ℝ) : ENNReal.ofReal (gammaConvolvedDensity k ν x) = ∫⁻ b, q (x-b) ∂ν := by
    have hc : Continuous (fun b : ℝ => positiveGammaDensity k (x-b)) :=
      (continuous_positiveGammaDensity k).comp (continuous_const.sub continuous_id)
    have hi : Integrable (fun b : ℝ => positiveGammaDensity k (x-b)) ν := by
      refine Integrable.of_bound hc.aestronglyMeasurable 1 <| Eventually.of_forall fun b => ?_
      rw [Real.norm_of_nonneg (positiveGammaDensity_nonneg k _)]
      exact positiveGammaDensity_le_one k hk _
    exact ofReal_integral_eq_lintegral_ofReal hi <| Eventually.of_forall fun b =>
      positiveGammaDensity_nonneg k _
  apply Measure.ext_of_lintegral
  intro g hg
  have hh : Measurable (fun z : ℝ × ℝ => z.1+z.2) := measurable_fst.add measurable_snd
  have hgadd : Measurable (fun z : ℝ × ℝ => g (z.1+z.2)) := hg.comp hh
  rw [lintegral_map hg hh, lintegral_prod_symm' _ hgadd]
  simp only
  rw [lintegral_withDensity_eq_lintegral_mul _ hdd hg]
  have htrans (b : ℝ) : (∫⁻ x : ℝ, g (x+b) ∂(gammaMeasure ((k:ℝ)+1) 1)) =
      ∫⁻ x : ℝ, q x * g (x+b) := by
    have hg_b : Measurable (fun x => g (x+b)) := hg.comp (measurable_id.add_const b)
    rw [hgamma, lintegral_withDensity_eq_lintegral_mul _ hq hg_b]
    rfl
  simp_rw [htrans]
  have hshift (b : ℝ) :
      (∫⁻ x : ℝ, q x * g (x+b)) = ∫⁻ x : ℝ, q (x-b) * g x := by
    rw [← lintegral_add_right_eq_self (fun z => q (z-b)*g z) b]
    simp only [add_sub_cancel_right]
  simp_rw [hshift, hexp]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro x
    have hmeas : Measurable (fun b : ℝ => q (x-b)) := hq.comp (measurable_const.sub measurable_id)
    rw [lintegral_mul_const _ hmeas]
    rfl
  · have hmeas : Measurable (fun z : ℝ × ℝ => q (z.2-z.1) * g z.2) :=
      (hq.comp (measurable_snd.sub measurable_fst)).mul (hg.comp measurable_snd)
    exact hmeas.aemeasurable

instance fixedBernoulliSumLaw_probability {n : ℕ} (a : Fin n → ℝ) :
    IsProbabilityMeasure (fixedBernoulliSumLaw a) := by
  unfold fixedBernoulliSumLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun z : Fin n → ℝ => ∑ i, z i) by fun_prop).aemeasurable).2 inferInstance

theorem fixedSum_actual_density (k : ℕ) (hk : 0 < k) (a : Fin (k+1) → ℝ) :
    fixedIncrementSumLaw a =
    (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal
      (gammaConvolvedDensity k (fixedBernoulliSumLaw a) x)) :=
  (fixedSum_gamma_bernoulli k a).trans (sum_gamma_withDensity k hk _)

theorem integrable_fixedSum_actual_density (k : ℕ) (hk : 0 < k) (a : Fin (k+1) → ℝ) :
    Integrable (gammaConvolvedDensity k (fixedBernoulliSumLaw a)) := by
  refine ⟨(continuous_gammaConvolvedDensity k hk _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (gammaConvolvedDensity_nonneg k _ _)]
  have h := congrArg (fun m : Measure ℝ => m univ) (fixedSum_actual_density k hk a)
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h]
  exact ENNReal.one_lt_top

#print axioms fixedSum_actual_density
#print axioms integrable_fixedSum_actual_density
#print axioms sum_gamma_withDensity
#print axioms gammaPDF_eq_real_continuous
#print axioms continuous_gammaConvolvedDensity
end StrongMaximalEndpoint
