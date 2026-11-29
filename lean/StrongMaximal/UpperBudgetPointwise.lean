import StrongMaximal.UpperSupersolution

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Budget is at least the modular value at any nonnegative threshold
multiplied by the exact exponential remaining mass. -/
theorem profileModular_mul_exp_le_budget (n : ℕ) (h : ℝ → ℝ) (hm : Monotone h)
    (hp : ∀ t ≥ 0, 0 ≤ h t) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (Phi n (h u)) * ENNReal.ofReal (Real.exp (-u)) ≤
      expBudget (profileModular n h) := by
  have hmeas := profileModular_measurable n hm.measurable
  rw [expBudget_eq_expMeasure _ hmeas]
  calc
    _ = ∫⁻ _t in Ici u, ENNReal.ofReal (Phi n (h u)) ∂expMeasure 1 := by
      rw [setLIntegral_const, exp_one_Ici, max_eq_right hu]
    _ ≤ ∫⁻ t in Ici u, profileModular n h t ∂expMeasure 1 := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := expMeasure 1) measurableSet_Ici] with t ht
      unfold profileModular
      rw [abs_of_nonneg (hp t (hu.trans ht))]
      exact ENNReal.ofReal_le_ofReal ((Phi_strictMonoOn n).monotoneOn
        (hp u hu) (hp t (hu.trans ht)) (hm ht))
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

theorem pointwise_Phi_of_expBudget (n : ℕ) (h : ℝ → ℝ) (hm : Monotone h)
    (hp : ∀ t ≥ 0, 0 ≤ h t) {s u : ℝ} (hu : 0 ≤ u)
    (hb : expBudget (profileModular n h) ≤ ENNReal.ofReal (Real.exp (-s))) :
    Phi n (h u) ≤ Real.exp (u-s) := by
  have he := (profileModular_mul_exp_le_budget n h hm hp hu).trans hb
  have hP : 0 ≤ Phi n (h u) := Phi_nonneg n (hp u hu)
  rw [← ENNReal.ofReal_mul hP, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at he
  have hd := (le_div_iff₀ (Real.exp_pos (-u))).2 he
  rwa [← Real.exp_sub, show -s - -u = u-s by ring] at hd

theorem le_Phi_of_nonneg (n : ℕ) {v : ℝ} (hv : 0 ≤ v) : v ≤ Phi n v := by
  unfold Phi
  exact le_mul_of_one_le_right hv (one_le_pow₀ (by linarith [logPos_nonneg v]))

theorem upperPayoff_left_of_expBudget (n : ℕ) (h : ℝ → ℝ) (hm : Monotone h)
    (hp : ∀ t ≥ 0, 0 ≤ h t) {s u : ℝ} (hu : 0 ≤ u) (hus : u < s)
    (hb : expBudget (profileModular n h) ≤ ENNReal.ofReal (Real.exp (-s))) :
    ENNReal.ofReal (h u) ≤ upperPayoffModel n (s-u) := by
  rw [upperPayoffModel, ite_eq_left (sub_pos.mpr hus), neg_sub]
  exact ENNReal.ofReal_le_ofReal ((le_Phi_of_nonneg n (hp u hu)).trans
    (pointwise_Phi_of_expBudget n h hm hp hu hb))

/-- Exact logarithmic input constraint for the near right window before
the quadratic Taylor estimate. -/
theorem profile_log_constraint (n : ℕ) {h : ℝ → ℝ} (hm : Monotone h)
    (hp : ∀ t ≥ 0, 0 ≤ h t) {s u : ℝ} (hu : 0 ≤ u) (hhu : 1 ≤ h u)
    (hb : expBudget (profileModular n h) ≤ ENNReal.ofReal (Real.exp (-s))) :
    Real.log (h u) + ((n-1 : ℕ) : ℝ) * Real.log (1+Real.log (h u)) ≤ u-s := by
  have hg := pointwise_Phi_of_expBudget n h hm hp hu hb
  have hlog : Real.log (Phi n (h u)) ≤ Real.log (Real.exp (u-s)) :=
    Real.strictMonoOn_log.monotoneOn (Phi_pos _ (zero_lt_one.trans_le hhu))
    (Real.exp_pos _) hg
  have h0 : 0 < h u := zero_lt_one.trans_le hhu
  have h1 : 0 < 1+Real.log (h u) := by linarith [Real.log_nonneg hhu]
  rw [Real.log_exp, Phi, logPos_eq_log hhu,
    Real.log_mul h0.ne' (pow_pos h1 _).ne', Real.log_pow] at hlog
  exact hlog

#print axioms pointwise_Phi_of_expBudget
#print axioms upperPayoff_left_of_expBudget
#print axioms profile_log_constraint

end StrongMaximalEndpoint

