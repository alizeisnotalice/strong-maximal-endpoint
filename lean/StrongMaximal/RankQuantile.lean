import StrongMaximal.LowerBridge

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def unitRankUniform : Measure ℝ := volume.restrict (Ioo 0 1)

instance unitRankUniform_probability : IsProbabilityMeasure unitRankUniform := by
  constructor
  rw [unitRankUniform, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- Literal quantile Q_r used in the paper for an independent uniform seed. -/
noncomputable def rankQuantile (r t : ℝ) : ℝ :=
  max ((1+r)*t/2) ((1+r)*t-r)

noncomputable def quantileLog (r t : ℝ) : ℝ := -Real.log (rankQuantile r t)

theorem measurable_quantileLog (r : ℝ) : Measurable (quantileLog r) := by
  unfold quantileLog rankQuantile
  fun_prop

theorem rankQuantile_le_iff {r t u : ℝ} (hr : 0 ≤ r) :
    rankQuantile r t ≤ u ↔ t ≤ (u+min u r)/(1+r) := by
  have hden : 0 < 1+r := by linarith
  rw [rankQuantile, max_le_iff, le_div_iff₀ hden]
  by_cases h : u ≤ r
  · rw [min_eq_left h]
    constructor
    · intro hp
      nlinarith [hp.1]
    · intro hp
      constructor <;> nlinarith
  · rw [min_eq_right (le_of_not_ge h)]
    constructor
    · intro hp
      nlinarith [hp.2]
    · intro hp
      constructor <;> nlinarith [le_of_not_ge h]

theorem quantile_tail {r s : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (unitRankUniform.map (quantileLog r)) (Ici s) =
      ENNReal.ofReal ((Real.exp (-(max 0 s)) + min (Real.exp (-(max 0 s))) r) / (1+r)) := by
  rw [Measure.map_apply (measurable_quantileLog r) measurableSet_Ici, unitRankUniform,
    Measure.restrict_apply (measurableSet_Ici.preimage (measurable_quantileLog r))]
  let u := Real.exp (-(max 0 s))
  let v := (u+min u r)/(1+r)
  have hu : 0 ≤ u := (Real.exp_pos _).le
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))
  have hv : 0 ≤ v := div_nonneg (add_nonneg hu (le_min hu hr)) (by linarith)
  have hv1 : v ≤ 1 := (div_le_one (by linarith : 0 < 1+r)).mpr
    (add_le_add hu1 (min_le_right _ _))
  have hsets : (quantileLog r ⁻¹' Ici s ∩ Ioo 0 1) = Iic v ∩ Ioo 0 1 := by
    apply Set.ext
    intro t
    change (s ≤ quantileLog r t ∧ t ∈ Ioo 0 1) ↔ (t ≤ v ∧ t ∈ Ioo 0 1)
    refine and_congr_left fun ht => ?_
    have hq0 : 0 < rankQuantile r t := by
      apply lt_of_lt_of_le _ (le_max_left _ _)
      exact div_pos (mul_pos (by linarith) ht.1) (by norm_num)
    have hq1 : rankQuantile r t ≤ 1 := by
      rw [rankQuantile_le_iff hr, min_eq_right hr1, div_self (by linarith : 1+r ≠ 0)]
      exact ht.2.le
    have hlog0 : 0 ≤ quantileLog r t := neg_nonneg.mpr (Real.log_nonpos hq0.le hq1)
    constructor
    · intro hs
      apply (rankQuantile_le_iff hr).mp
      apply (Real.log_le_iff_le_exp hq0).mp
      have := max_le hlog0 hs
      unfold quantileLog at this
      linarith
    · intro hs
      have hh := (Real.log_le_iff_le_exp hq0).mpr ((rankQuantile_le_iff hr).mpr hs)
      change Real.log (rankQuantile r t) ≤ -(max 0 s) at hh
      unfold quantileLog
      linarith [le_max_right (0 : ℝ) s]
  rw [hsets]
  change volume (Iic v ∩ Ioo 0 1) = ENNReal.ofReal v
  have hvol : (Iic v ∩ Ioo 0 1 : Set ℝ) =ᵐ[volume] Ioc 0 v := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) (1 : ℝ)] with t ht
    change (t ≤ v ∧ 0 < t ∧ t < 1) ↔ (0 < t ∧ t ≤ v)
    constructor
    · intro h
      exact ⟨h.2.1,h.1⟩
    · intro h
      exact ⟨h.2,h.1, lt_of_le_of_ne (h.2.trans hv1) ht⟩
  rw [measure_congr hvol, Real.volume_Ioc, sub_zero]

theorem incrementLaw_full_tail {a s : ℝ} (ha : 0 ≤ a) :
    incrementLaw a (Ici s) = ENNReal.ofReal ((1 - (1 + Real.exp a)⁻¹) * Real.exp (-(max 0 s)) +
      (1 + Real.exp a)⁻¹ * Real.exp (-(max 0 (max 0 s-a)))) := by
  by_cases hs : 0 ≤ s
  · rw [max_eq_right hs]
    exact incrementLaw_Ici a s hs
  · have hm : max 0 s = 0 := max_eq_left (le_of_not_ge hs)
    have hp : (fun e : ℝ => e + a) ⁻¹' Ici s = Ici (s-a) := by
      apply Set.ext
      intro e
      change (s ≤ e+a) ↔ (s-a ≤ e)
      constructor <;> intro h <;> linarith
    rw [incrementLaw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (by fun_prop) measurableSet_Ici, hp, exp_one_Ici, exp_one_Ici, hm,
      max_eq_left (show s-a ≤ 0 by linarith [le_of_not_ge hs]),
      max_eq_left (show 0-a ≤ 0 by linarith), neg_zero, Real.exp_zero, mul_one, mul_one,
      ENNReal.ofReal_one, mul_one, mul_one,
      ← ENNReal.ofReal_add _ (by positivity)]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a]))

theorem quantile_logLaw_exp {a : ℝ} (ha : 0 ≤ a) :
    unitRankUniform.map (quantileLog (Real.exp (-a))) = incrementLaw a := by
  have : IsProbabilityMeasure (unitRankUniform.map (quantileLog (Real.exp (-a)))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quantileLog _).aemeasurable).2 inferInstance
  apply Measure.ext_of_Ici
  intro s
  rw [quantile_tail (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)),
    logRank_tail_formula, incrementLaw_full_tail ha]

/-- At the additional boundary action r=0, the quantile has exactly the
same full logarithmic law as at r=1. -/
theorem quantile_logLaw_zero :
    unitRankUniform.map (quantileLog 0) = unitRankUniform.map (quantileLog 1) := by
  have : IsProbabilityMeasure (unitRankUniform.map (quantileLog 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quantileLog _).aemeasurable).2 inferInstance
  apply Measure.ext_of_Ici
  intro s
  rw [quantile_tail le_rfl zero_le_one, quantile_tail zero_le_one le_rfl,
    min_eq_right (Real.exp_pos _).le,
    min_eq_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))]
  congr 1
  ring

/-- Any allowed rank action, including 0, admits the fixed a-law. -/
theorem quantile_logLaw {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ a ≥ 0, unitRankUniform.map (quantileLog r) = incrementLaw a := by
  rcases eq_or_lt_of_le hr with h | h
  · subst r
    refine ⟨0, le_rfl, quantile_logLaw_zero.trans ?_⟩
    simpa using (quantile_logLaw_exp (a := 0) le_rfl)
  · refine ⟨-Real.log r, neg_nonneg.mpr (Real.log_nonpos hr hr1), ?_⟩
    have he : Real.exp (- -Real.log r) = r := by rw [neg_neg, Real.exp_log h]
    simpa only [he] using (quantile_logLaw_exp (neg_nonneg.mpr (Real.log_nonpos hr hr1)))

#print axioms quantile_logLaw_exp
#print axioms quantile_logLaw_zero
#print axioms quantile_logLaw

noncomputable def quantileExpectation {n : ℕ} (r : Fin n → ℝ) (h : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (h (∑ i, quantileLog (r i) (t i)))
    ∂Measure.pi (fun _ : Fin n => unitRankUniform)

theorem quantileExpectation_eq_fixed {n : ℕ} (r a : Fin n → ℝ) {h : ℝ → ℝ}
    (hh : Measurable h)
    (hlaw : ∀ i, unitRankUniform.map (quantileLog (r i)) = incrementLaw (a i)) :
    quantileExpectation r h = fixedExpectation a h := by
  have (i : Fin n) : IsProbabilityMeasure (unitRankUniform.map (quantileLog (r i))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quantileLog _).aemeasurable).2 inferInstance
  have hjoint :
      (Measure.pi (fun _ : Fin n => unitRankUniform)).map (fun t i => quantileLog (r i) (t i)) =
        Measure.pi (fun i => incrementLaw (a i)) := by
    rw [Measure.pi_map_pi (fun i => (measurable_quantileLog (r i)).aemeasurable)]
    congr 1
    funext i
    exact hlaw i
  unfold fixedExpectation quantileExpectation
  have hF : Measurable (fun (t : Fin n → ℝ) i => quantileLog (r i) (t i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_quantileLog (r i)).comp (measurable_pi_apply i)
  rw [← hjoint, lintegral_map (by fun_prop) hF]

/-- The paper's Qₙ with precisely its original action parameter r∈[0,1]
and its explicit inverse-CDF sampling from independent uniforms. -/
noncomputable def rankQ (n : ℕ) : ℝ≥0∞ :=
  ⨆ (r : Fin n → ℝ) (_ : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (h : ℝ → ℝ) (_ : Monotone h) (_ : ∀ t ≥ 0, 0 ≤ h t)
    (_ : ∃ H : ℝ, ∀ t ≥ 0, h t ≤ H) (_ : 1 < quantileExpectation r h),
      1 / expBudget (profileModular n h)

theorem rankQ_eq_fixedQ (n : ℕ) : rankQ n = fixedQ n := by
  classical
  apply le_antisymm
  · unfold rankQ
    refine iSup_le fun r => iSup_le fun hr => iSup_le fun h => iSup_le fun hm =>
      iSup_le fun hp => iSup_le fun hb => iSup_le fun hs => ?_
    choose a ha hlaw using fun i => quantile_logLaw (hr i).1 (hr i).2
    have hsucc : 1 < fixedExpectation a h :=
      quantileExpectation_eq_fixed r a hm.measurable hlaw ▸ hs
    unfold fixedQ
    exact le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le h (le_iSup_of_le hm
      (le_iSup_of_le hp (le_iSup_of_le hb (le_iSup (fun _ : 1 < fixedExpectation a h =>
        1 / expBudget (profileModular n h)) hsucc))))))
  · unfold fixedQ
    refine iSup_le fun a => iSup_le fun ha => iSup_le fun h => iSup_le fun hm =>
      iSup_le fun hp => iSup_le fun hb => iSup_le fun hs => ?_
    let r := fun i => Real.exp (-a i)
    have hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := fun i =>
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha i))⟩
    have hlaw (i : Fin n) :=
      quantile_logLaw_exp (ha i)
    have hsucc : 1 < quantileExpectation r h :=
      (quantileExpectation_eq_fixed r a hm.measurable hlaw).symm ▸ hs
    unfold rankQ
    exact le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le h (le_iSup_of_le hm
      (le_iSup_of_le hp (le_iSup_of_le hb (le_iSup (fun _ : 1 < quantileExpectation r h =>
        1 / expBudget (profileModular n h)) hsucc))))))

/-- Literal lower half of the manuscript's bridge for every positive
dimension, including both boundary values of r. -/
theorem rankQ_le_endpoint (n : ℕ) (hn : 0 < n) : rankQ n ≤ endpointConst n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (rankQ_eq_fixedQ _).le.trans (fixedQ_le_endpoint k)

#print axioms quantileExpectation_eq_fixed
#print axioms rankQ_eq_fixedQ
#print axioms rankQ_le_endpoint

end StrongMaximalEndpoint

