import AffineDensity
import FourierCDFBound

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal FourierTransform

theorem density_charFun {g : ℝ → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) (v : ℝ) :
    𝓕 (fun x : ℝ => (g x : ℂ)) v =
    charFun ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (g x)))
      (-2 * Real.pi * v) := by
  rw [Real.fourier_real_eq_integral_exp_smul, charFun_apply_real]
  have hq : Measurable (fun x => ENNReal.ofReal (g x)) := hg.ennreal_ofReal
  have hfin : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), ENNReal.ofReal (g x) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hq hfin]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hn x), Complex.real_smul, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring

noncomputable def actualStandardizedDensity {k : ℕ} (a : Fin (k+1) → ℝ) (c s x : ℝ) : ℝ :=
  s*gammaConvolvedDensity k (fixedBernoulliSumLaw a) (s*x+c)

theorem actualStandardizedDensity_continuous {k : ℕ} (hk : 0 < k)
    (a : Fin (k+1) → ℝ) (c s : ℝ) :
    Continuous (actualStandardizedDensity a c s) :=
  continuous_const.mul ((continuous_gammaConvolvedDensity k hk _).comp (by fun_prop))

theorem actualStandardizedDensity_nonneg {k : ℕ} (a : Fin (k+1) → ℝ) (c : ℝ) {s : ℝ}
    (hs : 0 < s) (x : ℝ) : 0 ≤ actualStandardizedDensity a c s x :=
  mul_nonneg hs.le (gammaConvolvedDensity_nonneg k _ _)

instance centeredScaledFixedLaw_probability {n : ℕ} (a : Fin n → ℝ) (c s : ℝ) :
    IsProbabilityMeasure (centeredScaledFixedLaw a c s) := by
  unfold centeredScaledFixedLaw
  have hi : IsProbabilityMeasure ((fixedIncrementSumLaw a).map (fun x : ℝ => x-c)) :=
    (Measure.isProbabilityMeasure_map_iff (show Measurable (fun x : ℝ => x-c) by fun_prop).aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (show Measurable (fun x : ℝ => s⁻¹*x) by fun_prop).aemeasurable).2 hi

theorem actualStandardizedDensity_integrable {k : ℕ} (hk : 0 < k)
    (a : Fin (k+1) → ℝ) (c : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (actualStandardizedDensity a c s) := by
  refine ⟨(actualStandardizedDensity_continuous hk a c s).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (actualStandardizedDensity_nonneg a c hs _)]
  have h := congrArg (fun m : Measure ℝ => m univ) (centeredScaled_actual_density k hk a c hs)
  change centeredScaledFixedLaw a c s univ =
    ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (actualStandardizedDensity a c s x))) univ at h
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h]
  exact ENNReal.one_lt_top

theorem actualStandardizedDensity_cdf {k : ℕ} (hk : 0 < k)
    (a : Fin (k+1) → ℝ) (c : ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    (centeredScaledFixedLaw a c s (Iic z)).toReal = ∫ x in Iic z, actualStandardizedDensity a c s x := by
  rw [centeredScaled_actual_density k hk a c hs, withDensity_apply _ measurableSet_Iic]
  have hi := (actualStandardizedDensity_integrable hk a c hs).integrableOn (s := Iic z)
  have ha : 0 ≤ᵐ[volume.restrict (Iic z)] actualStandardizedDensity a c s :=
    Eventually.of_forall (actualStandardizedDensity_nonneg a c hs)
  change (∫⁻ x in Iic z, ENNReal.ofReal (actualStandardizedDensity a c s x)).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi ha, ENNReal.toReal_ofReal]
  exact integral_nonneg (actualStandardizedDensity_nonneg a c hs)

theorem actualStandardizedDensity_fourier {k : ℕ} (hk : 0 < k)
    (a : Fin (k+1) → ℝ) (c : ℝ) {s : ℝ} (hs : 0 < s) (v : ℝ) :
    𝓕 (fun x : ℝ => (actualStandardizedDensity a c s x : ℂ)) v =
    charFun (centeredScaledFixedLaw a c s) (-2 * Real.pi * v) := by
  rw [centeredScaled_actual_density k hk a c hs]
  exact density_charFun (actualStandardizedDensity_continuous hk a c s).measurable
    (actualStandardizedDensity_nonneg a c hs) v

#print axioms actualStandardizedDensity_cdf
#print axioms actualStandardizedDensity_fourier
end StrongMaximalEndpoint
