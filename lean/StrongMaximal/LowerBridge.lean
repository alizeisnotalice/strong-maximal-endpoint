import StrongMaximal.GammaRatio

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal MeasureTheory Topology

instance incrementLaw_probability (a : ℝ) : IsProbabilityMeasure (incrementLaw a) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← incrementLaw_independent_sum]
  exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun z : ℝ × ℝ => z.1 + z.2) by fun_prop).aemeasurable).2 inferInstance

theorem fixedExpectation_success_profile {n : ℕ} (a : Fin n → ℝ) {h : ℝ → ℝ}
    (hm : Monotone h) (hs : 1 < fixedExpectation a h) :
    ∃ t, 0 ≤ t ∧ 1 < h t := by
  by_contra! hc
  have hall (t : ℝ) : h t ≤ 1 := by
    by_cases ht : 0 ≤ t
    · exact hc t ht
    · exact (hm (le_of_not_ge ht)).trans (hc 0 le_rfl)
  have hle : fixedExpectation a h ≤ 1 := by
    calc
      _ ≤ ∫⁻ _z : Fin n → ℝ, (1 : ℝ≥0∞) ∂Measure.pi (fun i => incrementLaw (a i)) :=
        lintegral_mono fun _ => by simpa using ENNReal.ofReal_le_ofReal (hall _)
      _ = _ := by simp
  exact (not_lt_of_ge hle) hs

/-- The deterministic-action constant Qₙ in the manuscript: bounded,
nonnegative, nondecreasing terminal profiles with strict expectation success. -/
noncomputable def fixedQ (n : ℕ) : ℝ≥0∞ :=
  ⨆ (a : Fin n → ℝ) (_ : ∀ i, 0 ≤ a i)
    (h : ℝ → ℝ) (_ : Monotone h) (_ : ∀ t ≥ 0, 0 ≤ h t)
    (_ : ∃ H : ℝ, ∀ t ≥ 0, h t ≤ H) (_ : 1 < fixedExpectation a h),
      1 / expBudget (profileModular n h)

theorem fixed_profile_le_endpoint (k : ℕ) (a : Fin (k+1) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ℝ → ℝ) (hm : Monotone h) (hpos : ∀ t ≥ 0, 0 ≤ h t) {H : ℝ}
    (hH : ∀ t ≥ 0, h t ≤ H) (hs : 1 < fixedExpectation a h) :
    1 / expBudget (profileModular (k+1) h) ≤ endpointConst (k+1) := by
  let g := profileModular (k+1) h
  let c := ENNReal.ofReal (Phi (k+1) H)
  have hgm : Measurable g := profileModular_measurable _ hm.measurable
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hcap (t : ℝ) (ht : 0 ≤ t) : g t ≤ c := by
    unfold g c profileModular
    rw [abs_of_nonneg (hpos t ht)]
    exact ENNReal.ofReal_le_ofReal ((Phi_strictMonoOn (k+1)).monotoneOn
      (hpos t ht) ((hpos t ht).trans (hH t ht)) (hH t ht))
  obtain ⟨s, hs0, hs1⟩ := fixedExpectation_success_profile a hm hs
  have hgp : 0 < expBudget g := expBudget_positive hgm hs0 fun t ht => by
    unfold g profileModular
    rw [abs_of_nonneg (hpos t (hs0.trans ht))]
    exact ENNReal.ofReal_pos.mpr (Phi_pos _ ((lt_trans zero_lt_one hs1).trans_le (hm ht)))
  have hgf : expBudget g ≠ ∞ :=
    ne_of_lt ((expBudget_le_cap hc hcap).trans_lt (lt_top_iff_ne_top.mpr hc))
  have hlim := ENNReal.Tendsto.div
    (tendsto_gammaWeightIntegral k (fun _ => 1) measurable_const 1 (by simp) (by simp))
    (Or.inr (ne_of_gt hgp)) (tendsto_gammaWeightIntegral k g hgm c hc hcap) (Or.inl hgf)
  rw [expBudget_one] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  have hb0 : 0 < b := by linarith
  let v := volume (receiverCube (k+1))
  let d := ENNReal.ofReal (b^k * Real.exp (-b) / (k.factorial : ℝ))
  have hv0 : v ≠ 0 := by dsimp [v]; rw [cube_volume]; positivity
  have hvf : v ≠ ∞ := by dsimp [v]; rw [cube_volume]; exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hd0 : d ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hdf : d ≠ ∞ := ENNReal.ofReal_ne_top
  have hbfin : gammaWeightIntegral k b g ≠ ∞ := ne_of_lt
    ((gammaWeight_le_cap (k := k) hb hc hcap).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hc (gammaWeight_one_finite k))))
  have hbpos : 0 < gammaWeightIntegral k b g := hgp.trans_le (expBudget_le_gammaWeight hb0 g)
  have hadm : Admissible (k+1) (receiverInput h b) := by
    refine ⟨measurable_receiverInput hm.measurable b, ?_, ?_⟩
    · rw [modular_eq_weightIntegral k hb0 h hm.measurable]
      exact ENNReal.mul_pos hv0 (ne_of_gt (ENNReal.mul_pos hd0 (ne_of_gt hbpos)))
    · rw [modular_eq_weightIntegral k hb0 h hm.measurable]
      exact ENNReal.mul_ne_top hvf (ENNReal.mul_ne_top hdf hbfin)
  have he := receiver_model_ratio_le_endpoint a ha h hm hpos b hadm hs
  rw [cube_tail_measure_eq k hb0, modular_eq_weightIntegral k hb0 h hm.measurable] at he
  rw [ENNReal.mul_div_mul_left _ _ hv0 hvf, ENNReal.mul_div_mul_left _ _ hd0 hdf] at he
  exact he

/-- The lower half of the released bridge, against the literal uncentered
axis-parallel rectangular maximal operator and least endpoint constant. -/
theorem fixedQ_le_endpoint (k : ℕ) : fixedQ (k+1) ≤ endpointConst (k+1) := by
  unfold fixedQ
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun h => iSup_le fun hm =>
    iSup_le fun hp => iSup_le fun hb => iSup_le fun hs => ?_
  obtain ⟨H, hH⟩ := hb
  exact fixed_profile_le_endpoint k a ha h hm hp hH hs

#print axioms fixedExpectation_success_profile
#print axioms fixed_profile_le_endpoint
#print axioms fixedQ_le_endpoint

end StrongMaximalEndpoint

