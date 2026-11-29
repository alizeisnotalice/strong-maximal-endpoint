import StrongMaximal.ChangedActionR36PhysicalNearFar
import StrongMaximal.ChangedActionR36ClockTubeSpend

namespace StrongMaximalEndpoint
open Set

/-- Fix ε and the Young slack before fixing the action radius. -/
theorem R36_central_gain_constants (α : ℝ) (hα : 1<α) :
    ∃ ε σ : ℝ, 0<ε ∧ ε≤1/2 ∧ 0<σ ∧ (1+σ)/(1-ε)^2≤α := by
  let ε := min (1/4) ((α-1)/(8*α))
  let σ := (α-1)/4
  have ha : 0<α := zero_lt_one.trans hα
  have hε : 0<ε := by unfold ε; positivity
  have hσ : 0<σ := by unfold σ; positivity
  have he : ε≤1/2 := (min_le_left _ _).trans (by norm_num)
  have he' : ε≤(α-1)/(8*α) := min_le_right _ _
  have HH := (le_div_iff₀ (show 0<8*α by positivity)).1 he'
  refine ⟨ε,σ,hε,he,hσ,?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith only [he] : 0<1-ε))).2
  unfold σ
  nlinarith only [HH,hα,mul_nonneg ha.le (sq_nonneg ε)]

/-- Choose a fixed near-action interval and a reference action neighborhood.
The latter can be smaller, ensuring a strict far-action mean margin. -/
theorem R36_central_action_neighborhood (μ ε : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hε : 0<ε) (hε' : ε≤1/2) :
    ∃ δ δa : ℝ, 0<δ ∧ δ≤1 ∧ 0<δa ∧ δa≤δ ∧ δ≤μ ∧ μ+δ≤3 ∧
      ∀ a : ℝ, |a-μ|≤δa →
        μ-R36_farMeanBudget δ/2≤actionMean a ∧
        ∀ c∈Icc (μ-δ) (μ+δ), (1-ε/2)*actionP a≤R36_actionCurvatureMain c := by
  have hμ₀ : 1≤μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₁ : μ≤2 := by
    have h := Real.exp_le_exp.mpr (show -μ≤0 by linarith only [hμ₀])
    rw [Real.exp_zero] at h
    linarith only [hμ,h]
  obtain ⟨δ,hδ,hδ',hc⟩ := R36_near_action_curvature_main μ (ε/2) hμ (by positivity)
    (by linarith only [hε'])
  let η := R36_farMeanBudget δ/2
  have hη : 0<η := div_pos
    ((R36_far_mean_uniform hμ hδ hδ' (c:=μ+δ)
      (show δ≤|μ+δ-μ| by rw [show μ+δ-μ=δ by ring,abs_of_pos hδ])).1) (by norm_num)
  have hmean : actionMean μ=μ := by
    have h : μ-actionMean μ=0 := by rw [actionMean_loss_exact hμ]; simp
    linarith only [h]
  have hcont : Continuous actionMean := Differentiable.continuous fun x => (actionMean_hasDerivAt x).differentiableAt
  obtain ⟨d,hd,hC⟩ := Metric.continuousAt_iff.mp hcont.continuousAt η hη
  let δa := min δ (d/2)
  refine ⟨δ,δa,hδ,hδ',by unfold δa; positivity,min_le_left _ _,hδ'.trans hμ₀,by linarith only [hμ₁,hδ'],?_⟩
  intro a ha
  have h := hC (show dist a μ<d by
    rw [Real.dist_eq]
    exact ha.trans_lt ((min_le_right _ _).trans_lt (by linarith only [hd])))
  rw [Real.dist_eq,hmean] at h
  refine ⟨?_,?_⟩
  · have hh := (abs_lt.mp h).1; unfold η at hh; linarith only [hh]
  · intro c hc'
    exact hc a c (ha.trans (min_le_left _ _))
      (abs_le.mpr ⟨by linarith only [hc'.1],by linarith only [hc'.2]⟩)

#print axioms R36_central_gain_constants
#print axioms R36_central_action_neighborhood
end StrongMaximalEndpoint
