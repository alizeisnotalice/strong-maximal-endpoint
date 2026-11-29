import FixedTailBounds

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter

private theorem fixed_unscaled_tail_power {n : ℕ} (a : Fin (n+1) → ℝ) {t : ℝ} (ht : 1 < t) :
    ‖charFun (fixedIncrementSumLaw a) t‖ ≤ (1/Real.sqrt 2)^n/t := by
  have hpos : 0 < t := zero_lt_one.trans ht
  have hta : t ≤ Real.sqrt (1+t^2) := by
    rw [Real.le_sqrt (le_of_lt hpos) (by positivity)]
    nlinarith
  have htb : Real.sqrt 2 ≤ Real.sqrt (1+t^2) := Real.sqrt_le_sqrt (by nlinarith)
  have ha := one_div_le_one_div_of_le hpos hta
  have hb := one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num)) htb
  refine (fixedIncrementSum_charFun_norm_le a t).trans ?_
  rw [pow_succ]
  calc
    _ ≤ (1/Real.sqrt 2)^n * (1/t) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hb n) ha (by positivity) (by positivity)
    _ = _ := by ring

theorem actual_weighted_far_positive {n : ℕ} (a : Fin (n+1) → ℝ)
    (c : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (actualWeightedChar a c s) (Ioi s) ∧
    (∫ u in Ioi s, actualWeightedChar a c s u) ≤ (1/Real.sqrt 2)^n := by
  let C := (1/Real.sqrt 2)^n
  let G : ℝ → ℝ := fun u => (C*s)*u^(-2:ℝ)
  have hG : IntegrableOn G (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hs).const_mul _
  have hpt : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioi s)), actualWeightedChar a c s u ≤ G u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hus : s < u := hu
    have hu0 : 0 < u := hs.trans hus
    have htu : 1 < u/s := (lt_div_iff₀ hs).2 (by simpa using hus)
    have hpow := fixed_unscaled_tail_power a htu
    unfold actualWeightedChar
    rw [centeredScaledFixedLaw_charFun_norm, abs_of_pos hu0]
    calc
      _ ≤ (C/(u/s))/u := div_le_div_of_nonneg_right hpow hu0.le
      _ = G u := by
        unfold G
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
        change C/(u/s)/u = (C*s)*(u^2)⁻¹
        field_simp [hu0.ne', hs.ne']
  have hf : IntegrableOn (actualWeightedChar a c s) (Ioi s) := by
    refine hG.mono' (measurable_actualWeightedChar a c s).aestronglyMeasurable ?_
    filter_upwards [hpt] with u hu
    rwa [Real.norm_of_nonneg (actualWeightedChar_nonneg a c s u)]
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∫ u in Ioi s,G u := integral_mono_ae hf hG hpt
    _ = _ := by
      unfold G
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ)< -1) hs]
      norm_num [C, Real.rpow_neg_one, hs.le]
      field_simp [hs.ne']

#print axioms actual_weighted_far_positive
end StrongMaximalEndpoint
