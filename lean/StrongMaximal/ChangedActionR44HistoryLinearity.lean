import StrongMaximal.AdaptiveDensityBound

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 3500000 in
private theorem R44_measurable_history_advance (a : PredictableRankAction) (k : ℕ) :
    Measurable (fun z : RankHistory×ℝ =>
      Function.update z.1 k (z.2,quantileLog (a.action k z.1) z.2)) := by
  have Q : Measurable (fun z : ℝ×ℝ => quantileLog z.1 z.2) := by
    unfold quantileLog rankQuantile
    fun_prop
  have A : Measurable (fun z : RankHistory×ℝ => a.action k z.1) :=
    (a.measurable_action k).comp measurable_fst
  have F : Measurable (fun z : RankHistory×ℝ => quantileLog (a.action k z.1) z.2) :=
    Q.comp (A.prodMk measurable_snd)
  have hu : Measurable (fun pt : RankHistory×(ℝ×ℝ) => Function.update pt.1 k pt.2) :=
    measurable_update'
  exact hu.comp (measurable_fst.prodMk (measurable_snd.prodMk F))

theorem R44_history_value_measurable {f : ℝ→ℝ≥0∞} (hf : Measurable f)
    (P : List PredictableRankAction) (k : ℕ) :
    Measurable (historyFeedbackValue f P k) := by
  induction P generalizing k with
  | nil => exact hf.comp (measurable_historyLogSum k)
  | cons a P ih =>
    change Measurable (fun h : RankHistory =>
      ∫⁻ t, historyFeedbackValue f P (k+1)
        (Function.update h k (t,quantileLog (a.action k h) t)) ∂unitRankUniform)
    have H : Measurable (Function.uncurry (fun h : RankHistory => fun t : ℝ =>
      historyFeedbackValue f P (k+1) (Function.update h k (t,quantileLog (a.action k h) t)))) :=
      (ih (k+1)).comp (R44_measurable_history_advance a k)
    exact H.lintegral_prod_right

theorem R44_history_value_mono {f g : ℝ→ℝ≥0∞} (h : f≤g)
    (P : List PredictableRankAction) (k : ℕ) (H : RankHistory) :
    historyFeedbackValue f P k H≤historyFeedbackValue g P k H := by
  induction P generalizing k H with
  | nil => exact h _
  | cons a P ih => exact lintegral_mono (fun t => ih (k+1) _)

theorem R44_history_value_add {f g : ℝ→ℝ≥0∞} (hf : Measurable f)
    (P : List PredictableRankAction) (k : ℕ) (H : RankHistory) :
    historyFeedbackValue (fun z => f z+g z) P k H=
      historyFeedbackValue f P k H+historyFeedbackValue g P k H := by
  induction P generalizing k H with
  | nil => rfl
  | cons a P ih =>
    simp only [historyFeedbackValue,ih]
    have h : Measurable (fun t : ℝ => historyFeedbackValue f P (k+1)
        (Function.update H k (t,quantileLog (a.action k H) t))) :=
      (R44_history_value_measurable hf P (k+1)).comp
        ((R44_measurable_history_advance a k).comp (measurable_const.prodMk measurable_id))
    exact lintegral_add_left h _

theorem R44_history_value_const_mul (C : ℝ≥0∞) (hC : C≠⊤) (f : ℝ→ℝ≥0∞)
    (P : List PredictableRankAction) (k : ℕ) (H : RankHistory) :
    historyFeedbackValue (fun z => C*f z) P k H=C*historyFeedbackValue f P k H := by
  induction P generalizing k H with
  | nil => rfl
  | cons a P ih =>
    simp only [historyFeedbackValue,ih]
    exact lintegral_const_mul' _ _ hC

theorem R44_history_value_const (C : ℝ≥0∞) (P : List PredictableRankAction) (k : ℕ) (H : RankHistory) :
    historyFeedbackValue (fun _ => C) P k H=C := by
  induction P generalizing k H with
  | nil => rfl
  | cons a P ih => simp only [historyFeedbackValue,ih,lintegral_const,measure_univ,mul_one]

#print axioms R44_history_value_measurable
#print axioms R44_history_value_add
#print axioms R44_history_value_mono
#print axioms R44_history_value_const_mul
#print axioms R44_history_value_const
end StrongMaximalEndpoint
