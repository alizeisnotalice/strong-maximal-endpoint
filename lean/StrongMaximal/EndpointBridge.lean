import StrongMaximal.FullOperatorBridge

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

/-- At step k, the first k entries contain the past uniform draws and
their increments; unused entries remain zero. -/
abbrev RankHistory := ℕ → ℝ × ℝ

structure PredictableRankAction where
  action : ℕ → RankHistory → ℝ
  measurable_action : ∀ k, Measurable (action k)
  allowed : ∀ k h, action k h ∈ Icc (0:ℝ) 1

noncomputable def historyLogSum (k : ℕ) (h : RankHistory) : ℝ :=
  ∑ j ∈ Finset.range k, (h j).2

theorem measurable_historyLogSum (k : ℕ) : Measurable (historyLogSum k) := by
  unfold historyLogSum
  exact Finset.measurable_sum _ fun j _ => measurable_snd.comp (measurable_pi_apply j)

theorem historyLogSum_new (k : ℕ) (h : RankHistory) (t z : ℝ) :
    historyLogSum (k+1) (Function.update h k (t,z)) = historyLogSum k h + z := by
  unfold historyLogSum
  rw [Finset.sum_range_succ, Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hj))]

/-- Exactly the class of policies using prior uniforms, no future draws.
Allowing the logged increments as well changes no information: those
are deterministic measurable functions of earlier uniforms and actions. -/
noncomputable def historyFeedbackValue (g : ℝ → ℝ≥0∞) :
    List PredictableRankAction → ℕ → RankHistory → ℝ≥0∞
  | [], k, h => g (historyLogSum k h)
  | a::L, k, h => ∫⁻ t, historyFeedbackValue g L (k+1)
      (Function.update h k (t, quantileLog (a.action k h) t)) ∂unitRankUniform

noncomputable def logFeedback_as_predictable (a : RankFeedback) : PredictableRankAction where
  action k h := a.action (historyLogSum k h)
  measurable_action k := a.measurable_action.comp (measurable_historyLogSum k)
  allowed _k _h := a.allowed _

/-- Markov log feedback is a literal subfamily of adaptive history policies,
with the identical controlled increment process and expectation. -/
theorem historyFeedbackValue_of_logFeedback (g : ℝ → ℝ≥0∞) (L : List RankFeedback)
    (k : ℕ) (h : RankHistory) :
    historyFeedbackValue g (L.map logFeedback_as_predictable) k h =
      logFeedbackValue g L (historyLogSum k h) := by
  induction L generalizing k h with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, historyFeedbackValue, logFeedbackValue]
    apply lintegral_congr
    intro t
    rw [ih, historyLogSum_new]
    rfl

/-- The manuscript’s adaptive envelope R_n, with fresh independent uniforms
and all admitted measurable predictable policies. -/
noncomputable def historyR (n : ℕ) : ℝ≥0∞ :=
  ⨆ (h : ℝ → ℝ) (_ : Monotone h) (_ : ∀ t ≥ 0, 0 ≤ h t)
    (_ : ∃ H : ℝ, ∀ t ≥ 0, h t ≤ H)
    (L : List PredictableRankAction) (_ : L.length = n)
    (_ : 1 < historyFeedbackValue (fun s => ENNReal.ofReal (h s)) L 0 (fun _ => (0,0))),
      1 / expBudget (profileModular n h)

theorem logMarkovR_le_historyR (n : ℕ) : logMarkovR n ≤ historyR n := by
  unfold logMarkovR
  refine iSup_le fun h => iSup_le fun hm => iSup_le fun hp => iSup_le fun hb =>
    iSup_le fun L => iSup_le fun hL => iSup_le fun hs => ?_
  let P := L.map logFeedback_as_predictable
  have hP : P.length = n := by simpa [P] using hL
  have hsucc : 1 < historyFeedbackValue (fun s => ENNReal.ofReal (h s)) P 0 (fun _ => (0,0)) := by
    rw [show P = L.map logFeedback_as_predictable by rfl, historyFeedbackValue_of_logFeedback]
    simpa [historyLogSum] using hs
  unfold historyR
  exact le_iSup_of_le h (le_iSup_of_le hm (le_iSup_of_le hp (le_iSup_of_le hb
    (le_iSup_of_le P (le_iSup_of_le hP
      (le_iSup (fun _ : 1 < historyFeedbackValue (fun s => ENNReal.ofReal (h s)) P 0
        (fun _ => (0,0)) => 1 / expBudget (profileModular n h)) hsucc))))))

/-- Both directions of the released bridge lemma for positive dimension,
using exactly the fixed-rank and adaptive-history constants, and exactly
the least endpoint constant for the uncentered rectangular operator. -/
theorem strong_maximal_endpoint_bridge (n : ℕ) (hn : 0 < n) :
    rankQ n ≤ endpointConst n ∧ endpointConst n ≤ historyR n :=
  ⟨rankQ_le_endpoint n hn, (endpointConst_le_logMarkovR n hn).trans (logMarkovR_le_historyR n)⟩

#print axioms historyFeedbackValue_of_logFeedback
#print axioms logMarkovR_le_historyR
#print axioms strong_maximal_endpoint_bridge
end StrongMaximalEndpoint

