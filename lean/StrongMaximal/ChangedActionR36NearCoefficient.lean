import StrongMaximal.ChangedActionR36FarActionBound

namespace StrongMaximalEndpoint
open Set

noncomputable def R36_actionCurvatureMain (c : ℝ) : ℝ :=
  actionP c*(1-(2*actionP c-1)*(actionMean c-c))

/-- The leading curvature coefficient keeps the sharp factor p_a, uniformly
on a sufficiently small fixed action neighborhood. -/
theorem R36_near_action_curvature_main (μ ε : ℝ) (hμ : μ=1+Real.exp (-μ))
    (he : 0 < ε) (he₁ : ε≤1) :
    ∃ δ : ℝ, 0 < δ ∧ δ≤1 ∧ ∀ a c : ℝ,
      |a-μ|≤δ → |c-μ|≤δ → (1-ε)*actionP a≤R36_actionCurvatureMain c := by
  have hmean : actionMean μ=μ := by
    have h : μ-actionMean μ=0 := by rw [actionMean_loss_exact hμ]; simp
    linarith only [h]
  have hBase : R36_actionCurvatureMain μ=actionP μ := by unfold R36_actionCurvatureMain; rw [hmean]; ring
  have dp : Differentiable ℝ actionP := fun x => (R41_actionP_deriv_action x).differentiableAt
  have hP : Continuous actionP := Differentiable.continuous dp
  have dm : Differentiable ℝ actionMean := fun x => (actionMean_hasDerivAt x).differentiableAt
  have hM : Continuous actionMean := Differentiable.continuous dm
  have hC : Continuous R36_actionCurvatureMain := by
    unfold R36_actionCurvatureMain
    exact hP.mul (continuous_const.sub (((continuous_const.mul hP).sub continuous_const).mul
      (hM.sub continuous_id)))
  let τ := ε*actionP μ/4
  have ht : 0 < τ := by unfold τ; positivity [actionP_pos μ]
  obtain ⟨δ₁,h₁,hp⟩ := Metric.continuousAt_iff.mp hP.continuousAt τ ht
  obtain ⟨δ₂,h₂,hc⟩ := Metric.continuousAt_iff.mp hC.continuousAt τ ht
  let δ := min (min δ₁ δ₂/2) 1
  have hδ : 0 < δ := by unfold δ; positivity
  have hd₁ : δ<δ₁ := (min_le_left _ _).trans_lt (by
    have h := min_le_left δ₁ δ₂
    linarith only [h,h₁])
  have hd₂ : δ<δ₂ := (min_le_left _ _).trans_lt (by
    have h := min_le_right δ₁ δ₂
    linarith only [h,h₂])
  refine ⟨δ,hδ,min_le_right _ _,?_⟩
  intro a c ha hc'
  have Ha := hp (show dist a μ<δ₁ by rw [Real.dist_eq]; exact ha.trans_lt hd₁)
  have Hc := hc (show dist c μ<δ₂ by rw [Real.dist_eq]; exact hc'.trans_lt hd₂)
  rw [Real.dist_eq] at Ha Hc
  rw [hBase] at Hc
  have ah := (abs_lt.mp Ha).2
  have ch := (abs_lt.mp Hc).1
  have H := mul_le_mul_of_nonneg_left (show actionP a≤actionP μ+τ by linarith only [ah]) (sub_nonneg.mpr he₁)
  have e : (1-ε)*(actionP μ+τ)≤actionP μ-τ := by
    have hz := mul_nonneg he.le ht.le
    unfold τ at hz ⊢
    nlinarith only [hz,mul_nonneg he.le (actionP_pos μ).le]
  exact H.trans (e.trans (by linarith only [ch]))

#print axioms R36_near_action_curvature_main
end StrongMaximalEndpoint
