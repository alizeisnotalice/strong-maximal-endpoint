import StrongMaximal.ChangedActionR43AssemblyEndpoints
import StrongMaximal.AdaptiveMGF

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

/-- Uniform exponential majorization over literal history-dependent rank
actions, derived by Bellman induction rather than independence. -/
theorem R44_history_exp_majorant (μ θ K : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hθ : 0≤θ) (hθ' : θ≤1/2)
    (φ : ℝ→ℝ≥0∞) (hφ : ∀ x, φ x≤ENNReal.ofReal (Real.exp (K+θ*x)))
    (P : List PredictableRankAction) :
    historyFeedbackValue φ P 0 (fun _ => (0,0)) ≤
      ENNReal.ofReal (Real.exp (K+(P.length:ℝ)*(μ*θ+18*θ^2))) := by
  let A := μ*θ+18*θ^2
  let W : ℕ→ℝ→ℝ≥0∞ := fun k v => ENNReal.ofReal (Real.exp (K+(k:ℝ)*A-θ*v))
  have hW : rankActionSupersolution W := by
    intro k v p hp hp'
    obtain ⟨a,ha,hl⟩ := quantile_logLaw hp hp'
    have F : Measurable (fun z : ℝ => W k (v-z)) := by unfold W; fun_prop
    unfold residualKernel
    rw [← lintegral_map F (measurable_quantileLog p),hl]
    let M := ENNReal.ofReal (Real.exp (K+(k:ℝ)*A-θ*v))
    have e (z : ℝ) : W k (v-z)=M*ENNReal.ofReal (Real.exp (θ*z)) := by
      unfold W M
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' (le_rfl : M≤M) (incrementLaw_mgf_le ha hθ hθ' hμ)).trans_eq ?_
    unfold W M
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    push_cast
    ring
  let ψ : ℝ→ℝ≥0∞ := fun v => φ (-v)
  have H₀ : ψ≤W 0 := by
    intro v
    change φ (-v)≤_
    simpa only [W,Nat.cast_zero,zero_mul,add_zero,mul_neg,sub_eq_add_neg] using hφ (-v)
  have H := historyFeedbackValue_le_supersolution H₀ hW P 0 (fun _ => (0,0)) 0
  simpa only [ψ,zero_sub,neg_neg,historyLogSum,Finset.range_zero,Finset.sum_empty,
    W,mul_zero,sub_zero,A] using H

theorem R44_history_exp_tail (μ θ η y : ℝ) (hμ : μ=1+Real.exp (-μ))
    (hθ : 0≤θ) (hη : 0≤η) (hStep : θ+η≤1/2)
    (P : List PredictableRankAction) :
    historyFeedbackValue ((Ioi y).indicator (fun x => ENNReal.ofReal (Real.exp (θ*x)))) P 0 (fun _ => (0,0)) ≤
      ENNReal.ofReal (Real.exp (-η*y+(P.length:ℝ)*(μ*(θ+η)+18*(θ+η)^2))) := by
  apply R44_history_exp_majorant μ (θ+η) (-η*y) hμ (add_nonneg hθ hη) hStep
  intro x
  by_cases hx : x∈Ioi y
  · rw [indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h : 0≤x-y := sub_nonneg.mpr (show y<x from hx).le
    nlinarith only [mul_nonneg hη h]
  · rw [indicator_of_notMem hx]
    exact bot_le

#print axioms R44_history_exp_majorant
#print axioms R44_history_exp_tail
end StrongMaximalEndpoint
