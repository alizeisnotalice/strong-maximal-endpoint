import StrongMaximal.BellmanFeedback

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def rankFromLog (x s : ℝ) : ℝ := x * Real.exp (-s)

theorem expBudget_eq_expMeasure (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    expBudget g = ∫⁻ t, g t ∂expMeasure 1 := by
  have hpdf : gammaPDF 1 1 = intGammaDensity 0 := by
    funext x
    simpa using (intGammaDensity_eq 0 x).symm
  unfold expMeasure gammaMeasure
  have hmg : Measurable (gammaPDF 1 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  rw [lintegral_withDensity_eq_lintegral_mul _ hmg hg, hpdf, expBudget,
    ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  by_cases ht : 0 ≤ t
  · rw [Set.indicator_of_mem (show t ∈ Ici (0:ℝ) from ht)]
    simp [intGammaDensity, ht]
  · rw [Set.indicator_of_notMem (show t ∉ Ici (0:ℝ) from ht)]
    simp [intGammaDensity, ht]

theorem rankFromLog_add_quantileLog {x s r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    rankFromLog x (s + quantileLog r t) = rankFromLog x s * rankQuantile r t := by
  unfold rankFromLog quantileLog
  rw [neg_add_rev, neg_neg, Real.exp_add, Real.exp_log (quantile_positive_on_seed hr ht)]
  ring

/-- The exact substitution y = x exp(-t) in the upper comparison budget,
as a pushforward identity. Positive singleton endpoints have no contribution. -/
theorem expBudget_rank_substitution {x : ℝ} (hx : 0 < x)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    expBudget (fun t => g (rankFromLog x t)) =
      (∫⁻ y in Icc 0 x, g y) / ENNReal.ofReal x := by
  have hmap : unitRankUniform.map (quantileLog 1) = incrementLaw 0 := by
    simpa using (quantile_logLaw_exp (a := 0) le_rfl)
  have hmap0 : unitRankUniform.map (quantileLog 0) = expMeasure 1 :=
    quantile_logLaw_zero.trans (hmap.trans incrementLaw_zero)
  have hg' : Measurable (fun t => g (rankFromLog x t)) := by
    apply hg.comp
    unfold rankFromLog
    fun_prop
  rw [expBudget_eq_expMeasure _ hg', ← hmap0, lintegral_map hg' (measurable_quantileLog _)]
  have heq : (∫⁻ t, g (rankFromLog x (quantileLog 0 t)) ∂unitRankUniform) =
      ∫⁻ t, g (x * rankQuantile 0 t) ∂unitRankUniform := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    congr 1
    simpa [rankFromLog] using
      (rankFromLog_add_quantileLog (x := x) (s := 0) le_rfl ht.1)
  rw [heq, scaledRank_expectation_eq le_rfl zero_le_one hx g hg]
  simp

noncomputable def rankFeedback_to_log (x : ℝ) (a : RankFeedback) : RankFeedback where
  action s := a.action (rankFromLog x s)
  measurable_action := by
    apply a.measurable_action.comp
    unfold rankFromLog
    fun_prop
  allowed s := a.allowed (rankFromLog x s)

noncomputable def logFeedbackValue (g : ℝ → ℝ≥0∞) : List RankFeedback → ℝ → ℝ≥0∞
  | [] => g
  | a :: L => fun s => ∫⁻ t, logFeedbackValue g L (s + quantileLog (a.action s) t) ∂unitRankUniform

/-- A measurable feedback action on current rank gives, under the exact
logarithmic chart, an equally admissible action on the accumulated
logarithmic increments. The complete payoff is identical. -/
theorem rankFeedbackValue_eq_logFeedbackValue (x : ℝ) (g : ℝ → ℝ≥0∞)
    (L : List RankFeedback) (s : ℝ) :
    rankFeedbackValue g L (rankFromLog x s) =
      logFeedbackValue (fun z => g (rankFromLog x z)) (L.map (rankFeedback_to_log x)) s := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    let r := a.action (rankFromLog x s)
    change (∫⁻ t, rankFeedbackValue g L ((rankFromLog x s) * rankQuantile r t) ∂unitRankUniform) =
      ∫⁻ t, logFeedbackValue (fun z => g (rankFromLog x z)) (L.map (rankFeedback_to_log x))
        (s + quantileLog r t) ∂unitRankUniform
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    rw [← rankFromLog_add_quantileLog (a.allowed _).1 ht.1, ih]

/-- Strict excess in the actual Bellman iterate creates a measurable
feedback policy with strict success for the prescribed log-rank profile. -/
theorem rankHorizon_strict_supplies_logFeedback (n : ℕ) {x : ℝ} (hx : 0 < x)
    {g : ℝ → ℝ≥0∞} (hg : Antitone g) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hcap : ∀ v, g v ≤ c) (hs : 1 < rankHorizon g n x) :
    ∃ L : List RankFeedback, L.length = n ∧
      1 < logFeedbackValue (fun s => g (rankFromLog x s)) L 0 := by
  rw [rankHorizon_eq_feedback_sup hg hc hcap n hx] at hs
  obtain ⟨P,hP⟩ := lt_iSup_iff.mp hs
  obtain ⟨hP',hP''⟩ := lt_iSup_iff.mp hP
  refine ⟨P.map (rankFeedback_to_log x), by simpa using hP', ?_⟩
  rw [← rankFeedbackValue_eq_logFeedbackValue]
  simpa [rankFromLog] using hP''

#print axioms expBudget_rank_substitution
#print axioms rankFeedbackValue_eq_logFeedbackValue
#print axioms rankHorizon_strict_supplies_logFeedback

/-- Predictable policies that use the accumulated log rank. This is a
subclass of arbitrary past-dependent policies allowed by the paper. -/
noncomputable def logMarkovR (n : ℕ) : ℝ≥0∞ :=
  ⨆ (h : ℝ → ℝ) (_ : Monotone h) (_ : ∀ t ≥ 0, 0 ≤ h t)
    (_ : ∃ H : ℝ, ∀ t ≥ 0, h t ≤ H)
    (L : List RankFeedback) (_ : L.length = n)
    (_ : 1 < logFeedbackValue (fun s => ENNReal.ofReal (h s)) L 0),
      1 / expBudget (profileModular n h)

/-- The upper comparison at a single rank, with exactly the rearranged
modular truncated to [0,x] appearing in the paper. No operator-to-rank
domination is assumed beyond the explicit Bellman success hypothesis. -/
theorem rank_bellman_modular_le_logMarkovR (n : ℕ) {x : ℝ} (hx : 0 < x)
    {g : ℝ → ℝ} (hg : Antitone g) (hp : ∀ v, 0 ≤ g v)
    {H : ℝ} (hH : ∀ v, g v ≤ H)
    (hs : 1 < rankHorizon (fun v => ENNReal.ofReal (g v)) n x) :
    ENNReal.ofReal x / (∫⁻ y in Icc 0 x, profileModular n g y) ≤ logMarkovR n := by
  have hA : Antitone (fun v => ENNReal.ofReal (g v)) :=
    fun _ _ h => ENNReal.ofReal_le_ofReal (hg h)
  obtain ⟨L,hL,hstrict⟩ := rankHorizon_strict_supplies_logFeedback n hx hA
    (c := ENNReal.ofReal H) ENNReal.ofReal_ne_top (fun v => ENNReal.ofReal_le_ofReal (hH v)) hs
  let h : ℝ → ℝ := fun s => g (rankFromLog x s)
  have hmono : Monotone h := by
    intro a b hab
    apply hg
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hab)) hx.le
  have hp' : ∀ t ≥ 0, 0 ≤ h t := fun _ _ => hp _
  have hH' : ∃ H' : ℝ, ∀ t ≥ 0, h t ≤ H' := ⟨H,fun _ _ => hH _⟩
  have hsub := expBudget_rank_substitution hx (profileModular n g)
    (profileModular_measurable n hg.measurable)
  change expBudget (profileModular n h) =
    (∫⁻ y in Icc 0 x, profileModular n g y) / ENNReal.ofReal x at hsub
  have hR : 1 / expBudget (profileModular n h) ≤ logMarkovR n := by
    unfold logMarkovR
    exact le_iSup_of_le h (le_iSup_of_le hmono (le_iSup_of_le hp' (le_iSup_of_le hH'
      (le_iSup_of_le L (le_iSup_of_le hL
        (le_iSup (fun _ : 1 < logFeedbackValue (fun s => ENNReal.ofReal (h s)) L 0 =>
          1 / expBudget (profileModular n h)) hstrict))))))
  rw [hsub, one_div, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hx)))] at hR
  exact hR

#print axioms rank_bellman_modular_le_logMarkovR

end StrongMaximalEndpoint

