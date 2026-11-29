import StrongMaximal.ChangedActionPoissonPairConvolution

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

/-- Passage from the nonnegative pushforward identity to all real terminal test
functions; this step imposes no boundedness restriction on the test. -/
theorem R36_actual_weighted_density_real (a : ℝ) (n : ℕ)
    {F : ℝ → ℝ} (hF : Measurable F) :
    (∫ z, F (R36_total z)*((z 0-z (Fin.succ 0))^2/2) ∂R36_iid a (n+3)) =
      ∫ r : ℝ, R36_actualPairFullDensity a n r * F r := by
  let M := R36_iid a (n+3)
  let S : (Fin (n+3) → ℝ) → ℝ := R36_total
  let W : (Fin (n+3) → ℝ) → ℝ := fun z => (z 0-z (Fin.succ 0))^2/2
  let D := R36_actualPairFullDensity a n
  let X := fun z => ENNReal.ofReal (W z)
  let Y := fun r => ENNReal.ofReal (D r)
  have hS : Measurable S := by unfold S R36_total; fun_prop
  have hW : Measurable W := by unfold W; fun_prop
  have hD : Measurable D := by
    unfold D R36_actualPairFullDensity
    have h1 := R36_mixedDensity_measurable (n+4) (n+3) a (actionP a)
    have h2 := R36_mixedDensity_measurable (n+2) (n+1) a (actionP a)
    fun_prop
  have hX : Measurable X := hW.ennreal_ofReal
  have hY : Measurable Y := hD.ennreal_ofReal
  have hpos (r : ℝ) : 0 ≤ D r := by
    have hp := (actionP_pos a).le
    have hq := sub_nonneg.mpr (actionP_le_one a)
    have h1 := R36_mixedDensity_nonneg (n+4) (n+3) a (actionP a) r hp hq
    have h2 := R36_mixedDensity_nonneg (n+2) (n+1) a (actionP a) (r-a) hp hq
    unfold D R36_actualPairFullDensity
    positivity
  have hpush : (M.withDensity X).map S = volume.withDensity Y := by
    apply Measure.ext_of_lintegral
    intro G hG
    have hGS : Measurable (fun z => G (S z)) := hG.comp hS
    rw [lintegral_map hG hS, lintegral_withDensity_eq_lintegral_mul _ hX hGS,
      lintegral_withDensity_eq_lintegral_mul _ hY hG]
    calc
      _ = ∫⁻ z, G (S z)*X z ∂M := lintegral_congr (fun z => mul_comm _ _)
      _ = _ := R36_actual_weighted_density a n hG
  have hXlt : ∀ᵐ z ∂M, X z < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hYlt : ∀ᵐ r ∂(volume : Measure ℝ), Y r < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he (z) : (X z).toReal = W z := ENNReal.toReal_ofReal (by unfold W; positivity)
  have hf (r) : (Y r).toReal = D r := ENNReal.toReal_ofReal (hpos r)
  calc
    _ = ∫ z, F (S z) ∂M.withDensity X := by
      rw [integral_withDensity_eq_integral_toReal_smul hX hXlt]
      apply integral_congr_ae
      filter_upwards with z
      change F (S z)*W z = (X z).toReal*F (S z)
      rw [he,mul_comm]
    _ = ∫ r, F r ∂(M.withDensity X).map S :=
      (integral_map hS.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
      rw [hpush, integral_withDensity_eq_integral_toReal_smul hY hYlt]
      apply integral_congr_ae
      filter_upwards with r
      change (Y r).toReal * F r = D r*F r
      rw [hf]

/-- R36's A−B term is precisely the integral of the two explicit branches,
for the bounded terminal weights of the Poisson recurrence. -/
theorem R36_actual_AB (a : ℝ) (n : ℕ)
    {F : ℝ → ℝ} (ha : 0 ≤ a) (hF : Measurable F) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hB : ∀ x, |F x| ≤ L) (hT : ∀ x > R, F x = 0) :
    (∫ z, F (R36_total z)*(z 0*z 0) ∂R36_iid a (n+3)) -
      (∫ z, F (R36_total z)*(z 0*z (Fin.succ 0)) ∂R36_iid a (n+3)) =
      ∫ r : ℝ, R36_actualPairFullDensity a n r * F r := by
  rw [← R36_weighted_pair_difference a F 0 (Fin.succ 0)
    (fun i j => (R36_weighted_coordinate_integrable ha hF hL hR hB hT i j).2)]
  exact R36_actual_weighted_density_real a n hF

#print axioms R36_actual_weighted_density_real
#print axioms R36_actual_AB
end StrongMaximalEndpoint
