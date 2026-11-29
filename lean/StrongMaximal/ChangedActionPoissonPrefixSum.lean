import StrongMaximal.ChangedActionPoissonPairReal
import StrongMaximal.ChangedActionPoissonHarmonic

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem R36_total_integral_density (a : ℝ) (n : ℕ)
    {F : ℝ → ℝ} (hF : Measurable F) (ha : 0 ≤ a) :
    (∫ z, F (R36_total z) ∂R36_iid a (n+3)) =
      ∫ r : ℝ, R41_referenceDensity a (n+3) r*F r := by
  let M := R36_iid a (n+3)
  let S : (Fin (n+3) → ℝ) → ℝ := R36_total
  let f := R41_referenceDensity a (n+3)
  have hS : Measurable S := by unfold S R36_total; fun_prop
  have hd (r : ℝ) : f r = R36_mixedDensity (n+2) (n+3) a (actionP a) r :=
    R36_referenceDensity_eq_finite a (show 0 < n+2 by omega) r
  have hm : M.map S = volume.withDensity (fun r => ENNReal.ofReal (f r)) := by
    change (R36_iid a ((n+2)+1)).map R36_total = _
    rw [R36_tail_sum_gamma, R36_gamma_binomial_as_density a (show 0<n+2 by omega)]
    simp_rw [hd]
  have hf : Measurable f := R41_referenceDensity_measurable a (n+3)
  calc
    _ = ∫ r, F r ∂M.map S := (integral_map hS.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
      rw [hm, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with r
      change (ENNReal.ofReal (f r)).toReal*F r = f r*F r
      rw [ENNReal.toReal_ofReal (R41_referenceDensity_bounds ha (n+3) r).1]

/-- Summing the terminally weighted prefix moments gives exactly the
full-time quadratic term and the harmonic correction in R36. -/
theorem R36_actual_weighted_prefix_sum (a ℓ β : ℝ) (n : ℕ)
    {F : ℝ → ℝ} (ha : 0 ≤ a) (hF : Measurable F) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hB : ∀ x, |F x| ≤ L) (hT : ∀ x > R, F x = 0)
    (s : ℕ → Finset (Fin (n+3))) (hs : ∀ i < n+3, (s i).card = i+1) :
    (∑ i ∈ Finset.range (n+3), β*(∫ z,
      F (R36_total z)*((∑ u ∈ s i, z u)/((i:ℝ)+1)-ℓ)^2 ∂R36_iid a (n+3))) =
      β*(((n+3:ℕ):ℝ)*(∫ r : ℝ, R41_referenceDensity a (n+3) r*
        (F r*(r/((n+3:ℕ):ℝ)-ℓ)^2)) +
      (∫ r : ℝ, R36_actualPairFullDensity a n r*F r)*(R36_harmonic (n+3)-1)) := by
  let M := R36_iid a (n+3)
  let U := ∫ z, F (R36_total z)*(R36_total z/((n+3:ℕ):ℝ)-ℓ)^2 ∂M
  let V := ∫ r : ℝ, R36_actualPairFullDensity a n r*F r
  have : IsProbabilityMeasure M := by unfold M R36_iid; infer_instance
  have h0 : Integrable (fun z => F (R36_total z)) M :=
    Integrable.of_bound ((hF.comp (by unfold R36_total; fun_prop)).aestronglyMeasurable)
      L (Filter.Eventually.of_forall fun z => hB _)
  have hw (i : ℕ) (hi : i < n+3) :
      (∫ z, F (R36_total z)*((∑ u ∈ s i, z u)/((i:ℝ)+1)-ℓ)^2 ∂M) =
        U+(1/((i:ℝ)+1)-1/((n+3:ℕ):ℝ))*V := by
    have hi' : (s i).Nonempty := Finset.card_pos.mp (by rw [hs i hi]; omega)
    have hij : (0 : Fin (n+3)) ≠ Fin.succ 0 := by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
    have hq := R36_weighted_partial_centered a F ℓ (s i) hi' hij h0
      (fun u => (R36_weighted_coordinate_integrable ha hF hL hR hB hT u 0).1)
      (fun u v => (R36_weighted_coordinate_integrable ha hF hL hR hB hT u v).2)
    dsimp only at hq
    rw [hs i hi, Nat.cast_succ, R36_actual_AB a n ha hF hL hR hB hT] at hq
    exact hq
  have hU : U = ∫ r : ℝ, R41_referenceDensity a (n+3) r*
        (F r*(r/((n+3:ℕ):ℝ)-ℓ)^2) :=
    R36_total_integral_density a n (F:=fun r => F r*(r/((n+3:ℕ):ℝ)-ℓ)^2) (by fun_prop) ha
  calc
    _ = ∑ i ∈ Finset.range (n+3), β*(U+(1/((i:ℝ)+1)-1/((n+3:ℕ):ℝ))*V) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hw i (Finset.mem_range.mp hi)]
    _ = β*(((n+3:ℕ):ℝ)*U+V*(R36_harmonic (n+3)-1)) := by
      simp_rw [mul_comm _ V]
      simpa only [one_pow, mul_one] using
        R36_poisson_harmonic_sum (n:=n+3) (by omega) β U 1 V
    _ = _ := by rw [hU]

#print axioms R36_total_integral_density
#print axioms R36_actual_weighted_prefix_sum
end StrongMaximalEndpoint
