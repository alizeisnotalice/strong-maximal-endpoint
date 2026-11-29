import FixedContinuousDensity
import FixedFourierCentralDecay

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem map_scale_withDensity (q : ℝ → ℝ≥0∞) (hq : Measurable q) {s : ℝ} (hs : 0 < s) :
    ((volume : Measure ℝ).withDensity q).map (fun x : ℝ => s⁻¹*x) =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal s*q (s*x)) := by
  have hscale : Measurable (fun x : ℝ => s⁻¹*x) := measurable_const.mul measurable_id
  have hq' : Measurable (fun x : ℝ => ENNReal.ofReal s*q (s*x)) :=
    measurable_const.mul (hq.comp (measurable_const.mul measurable_id))
  have hmul : (volume : Measure ℝ).map (fun x : ℝ => s⁻¹*x) = ENNReal.ofReal s • volume := by
    rw [Real.map_volume_mul_left (inv_ne_zero hs.ne'), inv_inv, abs_of_pos hs]
  apply Measure.ext_of_lintegral
  intro g hg
  have hgScale : Measurable (fun x : ℝ => g (s⁻¹*x)) := hg.comp hscale
  rw [lintegral_map hg hscale,
      lintegral_withDensity_eq_lintegral_mul _ hq hgScale,
      lintegral_withDensity_eq_lintegral_mul _ hq' hg]
  let H : ℝ → ℝ≥0∞ := fun z => q (s*z)*g z
  have hH : Measurable H := (hq.comp (measurable_const.mul measurable_id)).mul hg
  have hcomp (x : ℝ) : q x * g (s⁻¹*x) = H (s⁻¹*x) := by
    dsimp [H]
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  change (∫⁻ x : ℝ, q x * g (s⁻¹*x)) =
    ∫⁻ x : ℝ, (ENNReal.ofReal s*q (s*x))*g x
  simp_rw [hcomp]
  rw [← lintegral_map hH hscale, hmul, lintegral_smul_measure, smul_eq_mul]
  simp_rw [mul_assoc]
  exact (lintegral_const_mul _ hH).symm

theorem centeredScaled_actual_density (k : ℕ) (hk : 0 < k)
    (a : Fin (k+1) → ℝ) (c : ℝ) {s : ℝ} (hs : 0 < s) :
    centeredScaledFixedLaw a c s =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal
        (s*gammaConvolvedDensity k (fixedBernoulliSumLaw a) (s*x+c))) := by
  let q : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (gammaConvolvedDensity k (fixedBernoulliSumLaw a) x)
  have hq : Measurable q := (continuous_gammaConvolvedDensity k hk _).measurable.ennreal_ofReal
  unfold centeredScaledFixedLaw
  rw [fixedSum_actual_density k hk a, show (fun x : ℝ => x-c) = (fun x : ℝ => x+(-c)) by
    funext x; ring, map_add_withDensity q hq (-c)]
  have hq' : Measurable (fun x => q (x-(-c))) := hq.comp (measurable_id.sub_const _)
  rw [map_scale_withDensity _ hq' hs]
  congr 1
  funext x
  rw [sub_neg_eq_add, ENNReal.ofReal_mul hs.le]

#print axioms centeredScaled_actual_density
end StrongMaximalEndpoint
