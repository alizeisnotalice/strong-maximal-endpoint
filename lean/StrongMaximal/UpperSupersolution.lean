import StrongMaximal.EndpointBridge

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

/-- One step of the exact residual-state transition K_c of the supplement,
parameterized by original r∈[0,1]. -/
noncomputable def residualKernel (r : ℝ) (g : ℝ → ℝ≥0∞) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, g (v - quantileLog r t) ∂unitRankUniform

def rankActionSupersolution (W : ℕ → ℝ → ℝ≥0∞) : Prop :=
  ∀ k v r, 0 ≤ r → r ≤ 1 → residualKernel r (W k) v ≤ W (k+1) v

theorem residualKernel_mono (r v : ℝ) {g h : ℝ → ℝ≥0∞} (hle : g ≤ h) :
    residualKernel r g v ≤ residualKernel r h v :=
  lintegral_mono fun _ => hle _

theorem rankActionSupersolution_min {A B : ℕ → ℝ → ℝ≥0∞}
    (hA : rankActionSupersolution A) (hB : rankActionSupersolution B) :
    rankActionSupersolution (fun k v => min (A k v) (B k v)) := by
  intro k v r hr hr1
  refine le_min ?_ ?_
  · exact (residualKernel_mono r v (fun y => min_le_left (A k y) (B k y))).trans
      (hA k v r hr hr1)
  · exact (residualKernel_mono r v (fun y => min_le_right (A k y) (B k y))).trans
      (hB k v r hr hr1)

noncomputable def gluedSupersolution (D : ℕ → Set ℝ) (O I : ℕ → ℝ → ℝ≥0∞)
    (k : ℕ) (v : ℝ) : ℝ≥0∞ := by
  classical
  exact if v ∈ D k then min (O k v) (I k v) else O k v

/-- Exact gluing criterion of the comparison proof. Only states where
the inner branch strictly wins require control of its predecessors.
This checks the pasting logic but does not assume its analytic estimates
hold for any particular proposed branches. -/
theorem glued_rankActionSupersolution {D : ℕ → Set ℝ} {O I : ℕ → ℝ → ℝ≥0∞}
    (hO : rankActionSupersolution O)
    (hI : ∀ k v r, 0 ≤ r → r ≤ 1 → v ∈ D (k+1) → I (k+1) v < O (k+1) v →
      residualKernel r (I k) v ≤ I (k+1) v)
    (hprev : ∀ k v r, 0 ≤ r → r ≤ 1 → v ∈ D (k+1) → I (k+1) v < O (k+1) v →
      ∀ᵐ t : ℝ ∂unitRankUniform, v - quantileLog r t ∈ D k) :
    rankActionSupersolution (gluedSupersolution D O I) := by
  classical
  have hW (k : ℕ) (v : ℝ) : gluedSupersolution D O I k v ≤ O k v := by
    unfold gluedSupersolution
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  intro k v r hr hr1
  by_cases hD : v ∈ D (k+1)
  · rw [gluedSupersolution, ite_eq_left hD]
    refine le_min ((residualKernel_mono r v (hW k)).trans (hO k v r hr hr1)) ?_
    by_cases hbranch : I (k+1) v < O (k+1) v
    · refine (lintegral_mono_ae ?_).trans (hI k v r hr hr1 hD hbranch)
      filter_upwards [hprev k v r hr hr1 hD hbranch] with t ht
      exact (show gluedSupersolution D O I k (v-quantileLog r t) ≤ I k (v-quantileLog r t)
        by rw [gluedSupersolution, ite_eq_left ht]; exact min_le_right _ _)
    · exact ((residualKernel_mono r v (hW k)).trans (hO k v r hr hr1)).trans
        (le_of_not_gt hbranch)
  · rw [gluedSupersolution, ite_eq_right hD]
    exact (residualKernel_mono r v (hW k)).trans (hO k v r hr hr1)

/-- Conditional on the exact one-step all-action inequalities and initial
majorization, every literal history-dependent policy is bounded by the
supersolution. This is the finite Bellman induction of the supplement. -/
theorem historyFeedbackValue_le_supersolution {φ : ℝ → ℝ≥0∞} {W : ℕ → ℝ → ℝ≥0∞}
    (h0 : φ ≤ W 0) (hstep : rankActionSupersolution W)
    (L : List PredictableRankAction) (k : ℕ) (h : RankHistory) (s : ℝ) :
    historyFeedbackValue (fun inc => φ (s-inc)) L k h ≤
      W L.length (s-historyLogSum k h) := by
  induction L generalizing k h with
  | nil => exact h0 _
  | cons a L ih =>
    change (∫⁻ t, historyFeedbackValue (fun inc => φ (s-inc)) L (k+1)
      (Function.update h k (t, quantileLog (a.action k h) t)) ∂unitRankUniform) ≤ _
    let v := s-historyLogSum k h
    let r := a.action k h
    calc
      _ ≤ residualKernel r (W L.length) v := by
        unfold residualKernel
        apply lintegral_mono
        intro t
        have ht := ih (k+1) (Function.update h k (t,quantileLog r t))
        rw [historyLogSum_new, sub_add_eq_sub_sub] at ht
        exact ht
      _ ≤ _ := hstep L.length v r (a.allowed k h).1 (a.allowed k h).2

noncomputable def upperPayoffModel (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < r then Real.exp (-r) else 1-r/n)

noncomputable def adaptiveU (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (L : List PredictableRankAction) (_ : L.length = n),
    historyFeedbackValue (fun inc => upperPayoffModel n (s-inc))
      L 0 (fun _ => (0,0))

/-- Exact transfer to the paper's U_n(s) once the analytic supersolution
estimates are supplied. -/
theorem adaptiveU_le_supersolution (n : ℕ) (s : ℝ) {W : ℕ → ℝ → ℝ≥0∞}
    (h0 : upperPayoffModel n ≤ W 0) (hstep : rankActionSupersolution W) :
    adaptiveU n s ≤ W n s := by
  unfold adaptiveU
  refine iSup_le fun L => iSup_le fun hL => ?_
  have h := historyFeedbackValue_le_supersolution h0 hstep L 0 (fun _ => (0,0)) s
  simpa [hL,historyLogSum] using h

#print axioms glued_rankActionSupersolution
#print axioms historyFeedbackValue_le_supersolution
#print axioms adaptiveU_le_supersolution

/-- Quantitative rejection of all profiles below the displayed budget
threshold turns into the literal upper bound for the actual endpoint
constant. This isolates the paper's remaining quantitative input. -/
theorem endpointConst_le_exp_of_budget_rejection (n : ℕ) (hn : 0 < n) (s : ℝ)
    (hreject : ∀ (h : ℝ → ℝ), Monotone h → (∀ t ≥ 0, 0 ≤ h t) →
      (∃ H : ℝ, ∀ t ≥ 0, h t ≤ H) →
      ∀ L : List PredictableRankAction, L.length = n →
        expBudget (profileModular n h) ≤ ENNReal.ofReal (Real.exp (-s)) →
        historyFeedbackValue (fun t => ENNReal.ofReal (h t)) L 0 (fun _ => (0,0)) ≤ 1) :
    endpointConst n ≤ ENNReal.ofReal (Real.exp s) := by
  refine ((strong_maximal_endpoint_bridge n hn).2).trans ?_
  unfold historyR
  refine iSup_le fun h => iSup_le fun hm => iSup_le fun hp => iSup_le fun hb =>
    iSup_le fun L => iSup_le fun hL => iSup_le fun hs => ?_
  have ht : ENNReal.ofReal (Real.exp (-s)) ≤ expBudget (profileModular n h) :=
    le_of_lt (lt_of_not_ge (fun hbud => (not_lt_of_ge (hreject h hm hp hb L hL hbud)) hs))
  rw [one_div]
  refine (ENNReal.inv_le_inv.mpr ht).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]

/-- Exact operator bound given a verified global supersolution and the
quantitative budget-to-payoff comparison. The latter is intentionally
an explicit premise; no rate or asymptotic estimate is claimed here. -/
theorem endpointConst_le_exp_of_supersolution (n : ℕ) (hn : 0 < n) (s : ℝ)
    {W : ℕ → ℝ → ℝ≥0∞} (h0 : upperPayoffModel n ≤ W 0)
    (hstep : rankActionSupersolution W) {err : ℝ≥0∞} (hmargin : W n s + err ≤ 1)
    (hbudget : ∀ (h : ℝ → ℝ), Monotone h → (∀ t ≥ 0, 0 ≤ h t) →
      (∃ H : ℝ, ∀ t ≥ 0, h t ≤ H) →
      ∀ L : List PredictableRankAction, L.length = n →
        expBudget (profileModular n h) ≤ ENNReal.ofReal (Real.exp (-s)) →
        historyFeedbackValue (fun t => ENNReal.ofReal (h t)) L 0 (fun _ => (0,0)) ≤ adaptiveU n s + err) :
    endpointConst n ≤ ENNReal.ofReal (Real.exp s) := by
  apply endpointConst_le_exp_of_budget_rejection n hn s
  intro h hm hp hb L hL hsmall
  exact (hbudget h hm hp hb L hL hsmall).trans
    ((add_le_add_left (adaptiveU_le_supersolution n s h0 hstep) err).trans hmargin)

#print axioms endpointConst_le_exp_of_supersolution

end StrongMaximalEndpoint

