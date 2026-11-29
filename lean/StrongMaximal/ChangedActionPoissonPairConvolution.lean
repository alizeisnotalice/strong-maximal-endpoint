import StrongMaximal.ChangedActionPoissonGammaConvolution

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

theorem R36_bernoulli_convolution (a θ : ℝ) (m n : ℕ) :
    tiltedBernoulliSumRateOne a θ m ∗ tiltedBernoulliSumRateOne a θ n =
      tiltedBernoulliSumRateOne a θ (m+n) := by
  induction m with
  | zero =>
    have h : tiltedBernoulliSumRateOne a θ 0 = Measure.dirac 0 := by
      unfold tiltedBernoulliSumRateOne
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [Measure.map_const, measure_univ, one_smul]
    rw [h, Measure.dirac_zero_conv, Nat.zero_add]
  | succ m ih =>
    rw [R36_bernoulli_sum_succ a θ m]
    change (tiltedBernoulliRateOne a θ ∗ tiltedBernoulliSumRateOne a θ m) ∗
      tiltedBernoulliSumRateOne a θ n = _
    rw [Measure.conv_assoc, ih, show m+1+n=m+n+1 by omega,
      R36_bernoulli_sum_succ a θ (m+n)]
    rfl

theorem R36_incrementLaw_eq_rateOne (a : ℝ) :
    incrementLaw a = tiltedIncrementRateOne a 0 := by
  have ht := tiltedIncrement_mixture a 0 (by norm_num)
  have h := tiltedIncrement_eq_mapRateOne a 0 (by norm_num)
  simp [tiltedActionP] at ht
  simp at h
  exact ht.symm.trans h

theorem R36_tail_sum_gamma (a : ℝ) (n : ℕ) :
    (R36_iid a (n+1)).map R36_total =
      gammaMeasure ((n:ℝ)+1) 1 ∗ tiltedBernoulliSumRateOne a 0 (n+1) := by
  unfold R36_iid
  rw [R36_incrementLaw_eq_rateOne]
  exact tiltedRateOne_sum_gamma_bernoulli n a 0

theorem R36_conv_shuffle (A B C D : Measure ℝ)
    [SFinite B] [SFinite C] [SFinite D] :
    (A ∗ B) ∗ (C ∗ D) = (A ∗ C) ∗ (B ∗ D) := by
  rw [Measure.conv_assoc A B, ← Measure.conv_assoc B C, Measure.conv_comm B C,
    Measure.conv_assoc C B, ← Measure.conv_assoc A C]

theorem R36_intGamma_as_measure (j : ℕ) :
    (volume : Measure ℝ).withDensity (intGammaDensity j) =
      gammaMeasure ((j:ℝ)+1) 1 := by
  unfold gammaMeasure
  congr 1
  funext x
  exact intGammaDensity_eq j x

theorem R36_shifted_intGamma_as_measure (j : ℕ) (b : ℝ) :
    (volume : Measure ℝ).withDensity (fun r => intGammaDensity j (r-b)) =
      gammaMeasure ((j:ℝ)+1) 1 ∗ Measure.dirac b := by
  have : IsProbabilityMeasure (gammaMeasure ((j:ℝ)+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  rw [Measure.conv_dirac, ← R36_intGamma_as_measure,
    map_add_withDensity _ (R36_measurable_intGammaDensity _) b]

theorem R36_mixedDensity_measurable (j n : ℕ) (a p : ℝ) :
    Measurable (R36_mixedDensity j n a p) := by
  unfold R36_mixedDensity
  exact Finset.measurable_sum _ (fun k _ => measurable_const.mul
    ((continuous_positiveGammaDensity j).measurable.comp (by fun_prop)))

theorem R36_gamma_binomial_as_density (a : ℝ) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    gammaMeasure ((j:ℝ)+1) 1 ∗ tiltedBernoulliSumRateOne a 0 n =
      volume.withDensity (fun r => ENNReal.ofReal (R36_mixedDensity j n a (actionP a) r)) := by
  change ((gammaMeasure ((j:ℝ)+1) 1).prod _).map _ = _
  rw [sum_gamma_withDensity j hj]
  congr 1
  funext r
  rw [R36_gammaConvolved_eq_finite a 0 hj n]
  simp [tiltedActionP]

theorem R36_pair_gamma_BIN2_density (a p r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ 1-p) :
    ENNReal.ofReal (R36_mixedDensity 3 2 a p r) =
      ENNReal.ofReal (1-p)^2*intGammaDensity 3 r +
      (2*ENNReal.ofReal (1-p)*ENNReal.ofReal p)*intGammaDensity 3 (r-a) +
      ENNReal.ofReal p^2*intGammaDensity 3 (r-2*a) := by
  have hd (s : ℝ) : intGammaDensity 3 s = ENNReal.ofReal (positiveGammaDensity 3 s) := by
    rw [intGammaDensity_eq, gammaPDF_eq_real_continuous (by decide : 0 < (3:ℕ))]
  simp_rw [hd]
  have hspec : R36_mixedDensity 3 2 a p r =
      (1-p)^2*positiveGammaDensity 3 r +
      (2*(1-p)*p)*positiveGammaDensity 3 (r-a) +
      p^2*positiveGammaDensity 3 (r-2*a) := by
    unfold R36_mixedDensity R36_binWeight
    norm_num [Finset.sum_range_succ, Nat.choose]
    rw [show r-a*2 = r-2*a by ring]
    ring
  have h1 := mul_nonneg (sq_nonneg (1-p)) (positiveGammaDensity_nonneg 3 r)
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hq) hp)
    (positiveGammaDensity_nonneg 3 (r-a))
  have h3 := mul_nonneg (sq_nonneg p) (positiveGammaDensity_nonneg 3 (r-2*a))
  rw [hspec, ENNReal.ofReal_add (add_nonneg h1 h2) h3, ENNReal.ofReal_add h1 h2]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (1-p)^2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(1-p)*p),
    ENNReal.ofReal_mul (by positivity : 0 ≤ p^2),
    ENNReal.ofReal_pow hq, ENNReal.ofReal_pow hp,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(1-p)),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
  norm_num

theorem R36_pairWeighted_as_conv (a : ℝ) :
    (volume : Measure ℝ).withDensity (R36_pairWeightedPDF a (actionP a)) =
      (gammaMeasure 4 1 ∗ tiltedBernoulliSumRateOne a 0 2) +
      (2*ENNReal.ofReal (1-actionP a)*ENNReal.ofReal (actionP a)*ENNReal.ofReal (a^2/2)) •
        (gammaMeasure 2 1 ∗ Measure.dirac a) := by
  let p := actionP a
  let c := 2*ENNReal.ofReal (1-p)*ENNReal.ofReal p*ENNReal.ofReal (a^2/2)
  have hp : 0 ≤ p := by unfold p actionP; positivity
  have hq : 0 ≤ 1-p := sub_nonneg.mpr (inv_le_one_of_one_le₀
    (show 1 ≤ 1+Real.exp a by linarith [Real.exp_pos a]))
  have h1 := R36_gamma_binomial_as_density a (by decide : 0 < (3:ℕ)) 2
  have h2 := R36_shifted_intGamma_as_measure 1 a
  norm_num at h1 h2
  rw [h1, ← h2]
  have hm : Measurable (fun r => intGammaDensity 1 (r-a)) :=
    (R36_measurable_intGammaDensity 1).comp (by fun_prop)
  have hD : Measurable (fun r => ENNReal.ofReal (R36_mixedDensity 3 2 a p r)) :=
    (R36_mixedDensity_measurable 3 2 a p).ennreal_ofReal
  change _ = _ + c • _
  rw [← withDensity_smul c hm, ← withDensity_add_left hD]
  congr 1
  funext r
  change R36_pairWeightedPDF a p r =
    ENNReal.ofReal (R36_mixedDensity 3 2 a p r)+c*intGammaDensity 1 (r-a)
  rw [R36_pair_gamma_BIN2_density a p r hp hq]
  rfl

noncomputable def R36_pairWeight (a : ℝ) : ℝ≥0∞ :=
  2*ENNReal.ofReal (1-actionP a)*ENNReal.ofReal (actionP a)*ENNReal.ofReal (a^2/2)

set_option maxHeartbeats 800000 in
theorem R36_pair_conv_tail (a : ℝ) (n : ℕ) :
    (volume : Measure ℝ).withDensity (R36_pairWeightedPDF a (actionP a)) ∗
      ((R36_iid a (n+1)).map R36_total) =
    (gammaMeasure (((n+4:ℕ):ℝ)+1) 1 ∗ tiltedBernoulliSumRateOne a 0 (n+3)) +
      R36_pairWeight a •
        ((gammaMeasure (((n+2:ℕ):ℝ)+1) 1 ∗ tiltedBernoulliSumRateOne a 0 (n+1)) ∗
          Measure.dirac a) := by
  let B := tiltedBernoulliSumRateOne a 0
  let G := fun j : ℕ => gammaMeasure ((j:ℝ)+1) 1
  let c := R36_pairWeight a
  let _ (j : ℕ) : IsProbabilityMeasure (G j) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have hc : c ≠ ⊤ := by unfold c R36_pairWeight; finiteness
  have : IsFiniteMeasure (c • (G 1 ∗ Measure.dirac a)) := by
    constructor
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact hc.lt_top
  have hG3 : gammaMeasure 4 1 = G 3 := by norm_num [G]
  have hG1 : gammaMeasure 2 1 = G 1 := by norm_num [G]
  rw [R36_pairWeighted_as_conv, R36_tail_sum_gamma, hG3, hG1]
  change ((G 3 ∗ B 2) + c • (G 1 ∗ Measure.dirac a)) ∗ (G n ∗ B (n+1)) = _
  rw [Measure.add_conv, Measure.conv_smul_left]
  have h1 : (G 3 ∗ B 2) ∗ (G n ∗ B (n+1)) = G (n+4) ∗ B (n+3) := by
    rw [R36_conv_shuffle]
    have hG : G 3 ∗ G n = G (n+4) := by
      unfold G
      rw [R36_gamma_int_conv, show 3+n+1=n+4 by omega]
    unfold B
    rw [hG, R36_bernoulli_convolution, show 2+(n+1)=n+3 by omega]
  have h2 : (G 1 ∗ Measure.dirac a) ∗ (G n ∗ B (n+1)) =
      (G (n+2) ∗ B (n+1)) ∗ Measure.dirac a := by
    rw [R36_conv_shuffle, Measure.conv_comm (Measure.dirac a), ← Measure.conv_assoc]
    have hG : G 1 ∗ G n = G (n+2) := by
      unfold G
      rw [R36_gamma_int_conv, show 1+n+1=n+2 by omega]
    rw [hG]
  rw [h1, h2]

theorem R36_pairWeight_eq (a : ℝ) :
    R36_pairWeight a = ENNReal.ofReal (a^2*actionP a*(1-actionP a)) := by
  have hp : 0 ≤ actionP a := by unfold actionP; positivity
  have hq : 0 ≤ 1-actionP a := sub_nonneg.mpr (inv_le_one_of_one_le₀
    (show 1 ≤ 1+Real.exp a by linarith [Real.exp_pos a]))
  unfold R36_pairWeight
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(1-actionP a)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(1-actionP a)*actionP a)]
  congr 1
  ring

theorem R36_pairWeighted_finite (a : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).withDensity (R36_pairWeightedPDF a (actionP a))) := by
  rw [R36_pairWeighted_as_conv]
  change IsFiniteMeasure (_ + R36_pairWeight a • _)
  have : IsProbabilityMeasure (gammaMeasure 4 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have : IsFiniteMeasure (R36_pairWeight a • (gammaMeasure 2 1 ∗ Measure.dirac a)) := by
    constructor
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one, R36_pairWeight_eq]
    exact ENNReal.ofReal_lt_top
  infer_instance

theorem R36_iid_pair_as_conv (a : ℝ) (n : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F (R36_total z)*ENNReal.ofReal ((z 0-z (Fin.succ 0))^2/2) ∂R36_iid a (n+2)) =
      ∫⁻ r, F r ∂((volume.withDensity (R36_pairWeightedPDF a (actionP a))) ∗
        ((R36_iid a n).map R36_total)) := by
  let T := (R36_iid a n).map R36_total
  let f := R36_pairWeightedPDF a (actionP a)
  let V := (volume : Measure ℝ).withDensity f
  have hS : Measurable (R36_total : (Fin n → ℝ) → ℝ) := by unfold R36_total; fun_prop
  have : IsProbabilityMeasure (R36_iid a n) := by unfold R36_iid; infer_instance
  have : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  have : IsFiniteMeasure V := R36_pairWeighted_finite a
  rw [R36_iid_first_pair_weighted a n hF]
  change (∫⁻ z, ∫⁻ r : ℝ, F (R36_total z+r)*f r ∂volume ∂R36_iid a n) =
    ∫⁻ r, F r ∂(V ∗ T)
  rw [Measure.conv_comm V T, Measure.lintegral_conv hF]
  have hu : Measurable (fun u => ∫⁻ r, F (u+r) ∂V) :=
    Measurable.lintegral_prod_right (hF.comp (measurable_fst.add measurable_snd))
  unfold T
  rw [lintegral_map hu hS]
  have h1 := R36_measurable_intGammaDensity 1
  have h3 := R36_measurable_intGammaDensity 3
  have hf : Measurable f := by unfold f R36_pairWeightedPDF; fun_prop
  apply lintegral_congr
  intro z
  rw [show V=volume.withDensity f from rfl,
    lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop)]
  exact lintegral_congr (fun r => mul_comm _ _)

theorem R36_mixedDensity_nonneg (j n : ℕ) (a p r : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ 1-p) :
    0 ≤ R36_mixedDensity j n a p r := by
  unfold R36_mixedDensity
  apply Finset.sum_nonneg
  intro k _
  have := positiveGammaDensity_nonneg j (r-a*k)
  unfold R36_binWeight
  positivity

noncomputable def R36_actualPairFullDensity (a : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
    R36_mixedDensity (n+4) (n+3) a (actionP a) r +
      a^2*actionP a*(1-actionP a)*R36_mixedDensity (n+2) (n+1) a (actionP a) (r-a)

theorem R36_pair_conv_tail_as_density (a : ℝ) (n : ℕ) :
    (volume : Measure ℝ).withDensity (R36_pairWeightedPDF a (actionP a)) ∗
      ((R36_iid a (n+1)).map R36_total) =
      volume.withDensity (fun r => ENNReal.ofReal (R36_actualPairFullDensity a n r)) := by
  let p := actionP a
  let c := a^2*p*(1-p)
  let f := R36_mixedDensity (n+4) (n+3) a p
  let g := R36_mixedDensity (n+2) (n+1) a p
  have hp : 0 ≤ p := by unfold p actionP; positivity
  have hq : 0 ≤ 1-p := sub_nonneg.mpr (inv_le_one_of_one_le₀
    (show 1 ≤ 1+Real.exp a by linarith [Real.exp_pos a]))
  have hc : 0 ≤ c := by unfold c; positivity
  have hf : Measurable (fun r => ENNReal.ofReal (f r)) :=
    (R36_mixedDensity_measurable _ _ _ _).ennreal_ofReal
  have hg : Measurable (fun r => ENNReal.ofReal (g r)) :=
    (R36_mixedDensity_measurable _ _ _ _).ennreal_ofReal
  have hg' : Measurable (fun r => ENNReal.ofReal (g (r-a))) := hg.comp (by fun_prop)
  have hfi : IsFiniteMeasure (volume.withDensity (fun r => ENNReal.ofReal (g r))) := by
    change IsFiniteMeasure (volume.withDensity (fun r => ENNReal.ofReal
      (R36_mixedDensity (n+2) (n+1) a (actionP a) r)))
    rw [← R36_gamma_binomial_as_density a (show 0 < n+2 by omega)]
    have : IsProbabilityMeasure (gammaMeasure (((n+2:ℕ):ℝ)+1) 1) :=
      isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
    infer_instance
  rw [R36_pair_conv_tail, R36_gamma_binomial_as_density a (show 0<n+4 by omega),
    R36_gamma_binomial_as_density a (show 0<n+2 by omega), R36_pairWeight_eq]
  change volume.withDensity (fun r => ENNReal.ofReal (f r)) +
    ENNReal.ofReal c • (volume.withDensity (fun r => ENNReal.ofReal (g r)) ∗ Measure.dirac a) = _
  rw [Measure.conv_dirac, map_add_withDensity _ hg, ← withDensity_smul _ hg',
    ← withDensity_add_left hf]
  congr 1
  funext r
  have hfr : 0 ≤ f r := R36_mixedDensity_nonneg _ _ _ _ _ hp hq
  have hgr : 0 ≤ g (r-a) := R36_mixedDensity_nonneg _ _ _ _ _ hp hq
  change ENNReal.ofReal (f r) + ENNReal.ofReal c*ENNReal.ofReal (g (r-a)) =
    ENNReal.ofReal (f r+c*g (r-a))
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add hfr (mul_nonneg hc hgr)]

/-- R36's two branches, now for the original reference iid law and every
nonnegative terminal test (time t=n+3). -/
theorem R36_actual_weighted_density (a : ℝ) (n : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F (R36_total z)*ENNReal.ofReal ((z 0-z (Fin.succ 0))^2/2) ∂R36_iid a (n+3)) =
      ∫⁻ r : ℝ, ENNReal.ofReal (R36_actualPairFullDensity a n r)*F r := by
  change (∫⁻ z, _ ∂R36_iid a ((n+1)+2)) = _
  rw [R36_iid_pair_as_conv a (n+1) hF, R36_pair_conv_tail_as_density]
  have h : Measurable (fun r => ENNReal.ofReal (R36_actualPairFullDensity a n r)) := by
    unfold R36_actualPairFullDensity
    have h1 := R36_mixedDensity_measurable (n+4) (n+3) a (actionP a)
    have h2 := R36_mixedDensity_measurable (n+2) (n+1) a (actionP a)
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ h hF]
  rfl

#print axioms R36_actual_weighted_density
#print axioms R36_pair_conv_tail_as_density
#print axioms R36_iid_pair_as_conv
#print axioms R36_pair_conv_tail
#print axioms R36_pairWeighted_as_conv
#print axioms R36_bernoulli_convolution
#print axioms R36_incrementLaw_eq_rateOne
#print axioms R36_tail_sum_gamma
#print axioms R36_conv_shuffle
#print axioms R36_shifted_intGamma_as_measure
end StrongMaximalEndpoint
