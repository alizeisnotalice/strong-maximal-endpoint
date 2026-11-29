import StrongMaximal.IncrementDensityBound

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable def expResidual (φ : ℝ → ℝ≥0∞) : ℕ → ℝ → ℝ≥0∞
  | 0, s => φ s
  | k+1, s => ∫⁻ z, expResidual φ k (s-z) ∂expMeasure 1

theorem measurable_expResidual {φ : ℝ → ℝ≥0∞} (hm : Measurable φ) (k : ℕ) :
    Measurable (expResidual φ k) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction k with
  | zero => exact hm
  | succ k ih =>
    have hv : Measurable (Function.uncurry (fun s z : ℝ => expResidual φ k (s-z))) :=
      ih.comp (measurable_fst.sub measurable_snd)
    exact Measurable.lintegral_prod_right hv

theorem expResidual_gamma {φ : ℝ → ℝ≥0∞} (hm : Measurable φ) (k : ℕ) (s : ℝ) :
    expResidual φ (k+1) s =
      ∫⁻ z, φ (s-z) ∂gammaMeasure ((k : ℝ)+1) 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction k generalizing s with
  | zero => simp [expResidual,expMeasure]
  | succ k ih =>
    have : IsProbabilityMeasure (gammaMeasure ((k : ℝ)+1) 1) :=
      isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
    have hconv : gammaMeasure (((k+1:ℕ):ℝ)+1) 1 = expMeasure 1 ∗ gammaMeasure ((k:ℝ)+1) 1 := by
      rw [Measure.conv_comm, gamma_int_conv_exp]
    change (∫⁻ y, expResidual φ (k+1) (s-y) ∂expMeasure 1) = _
    have hφ : Measurable (fun z : ℝ => φ (s-z)) := hm.comp (measurable_id.const_sub s)
    rw [hconv, Measure.lintegral_conv hφ]
    apply lintegral_congr
    intro y
    rw [ih]
    apply lintegral_congr
    intro z
    congr 1
    ring

theorem modulatedExpResidual_supersolution {φ : ℝ → ℝ≥0∞} (hm : Measurable φ) :
    rankActionSupersolution (fun k s => (2:ℝ≥0∞)^k * expResidual φ k s) := by
  intro k s r hr hr1
  let G : ℝ → ℝ≥0∞ := fun z => (2:ℝ≥0∞)^k * expResidual φ k (s-z)
  have hG : Measurable G := by
    dsimp [G]
    exact measurable_const.mul ((measurable_expResidual hm k).comp (measurable_id.const_sub s))
  change (∫⁻ t, G (quantileLog r t) ∂unitRankUniform) ≤ _
  rw [← lintegral_map hG (measurable_quantileLog r)]
  calc
    _ ≤ ∫⁻ z, G z ∂(2:ℝ≥0∞) • expMeasure 1 :=
      lintegral_mono' (quantileLog_law_le_two_exp hr hr1) le_rfl
    _ = _ := by
      dsimp only [G]
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), pow_succ', mul_assoc]
      rfl

/-- The manuscript’s uniform adaptive terminal-density domination, in
stronger test-function form. Thus the law of any n-step controlled sum
is dominated by 2^n times Gamma(n,1), without assuming independent
controlled increments. -/
theorem historyFeedbackValue_le_gamma {φ : ℝ → ℝ≥0∞} (hm : Measurable φ)
    (k : ℕ) (L : List PredictableRankAction) (hL : L.length = k+1) :
    historyFeedbackValue φ L 0 (fun _ => (0,0)) ≤
      (2 : ℝ≥0∞)^(k+1) * ∫⁻ z, φ z ∂gammaMeasure ((k:ℝ)+1) 1 := by
  let ψ : ℝ → ℝ≥0∞ := fun s => φ (-s)
  have hmψ : Measurable ψ := hm.comp measurable_neg
  have h0 : ψ ≤ fun s => (2:ℝ≥0∞)^0 * expResidual ψ 0 s := by
    intro s
    simp [expResidual]
  have h := historyFeedbackValue_le_supersolution h0 (modulatedExpResidual_supersolution hmψ)
    L 0 (fun _ => (0,0)) 0
  change historyFeedbackValue (fun inc => ψ (0-inc)) L 0 (fun _ => (0,0)) ≤ _ at h
  rw [hL, historyLogSum, Finset.sum_range_zero, sub_zero, expResidual_gamma hmψ] at h
  simpa [ψ] using h

#print axioms expResidual_gamma
#print axioms historyFeedbackValue_le_gamma
end StrongMaximalEndpoint

