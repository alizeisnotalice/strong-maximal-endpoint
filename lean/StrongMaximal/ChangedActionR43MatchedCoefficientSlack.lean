import StrongMaximal.ChangedActionR43EarlyActionSettlement
import StrongMaximal.ChangedActionR36NearCoefficient

namespace StrongMaximalEndpoint

noncomputable def R43_matchedActionCoefficient (a : ℝ) : ℝ :=
  (actionP a/8)*(tiltedVariance a 0+(actionMean a-a)^2)^2

theorem R43_matched_action_coefficient_continuous :
    Continuous R43_matchedActionCoefficient := by
  have hP : Continuous actionP := Differentiable.continuous
    (fun a => (R41_actionP_deriv_action a).differentiableAt)
  have hV : Continuous (fun a => tiltedVariance a 0) := Differentiable.continuous
    (fun a => (R41_zeroTiltVariance_action_deriv a).differentiableAt)
  have hM : Continuous actionMean := Differentiable.continuous
    (fun a => (actionMean_hasDerivAt a).differentiableAt)
  unfold R43_matchedActionCoefficient
  exact (hP.div_const 8).mul ((hV.add ((hM.sub continuous_id).pow 2)).pow 2)

theorem R43_matched_action_coefficient_at_optimum (μ : ℝ) (hμ : μ=1+Real.exp (-μ)) :
    R43_matchedActionCoefficient μ=actionP μ*μ^2/8 := by
  have hM : actionMean μ=μ := by
    have h : μ-actionMean μ=0 := by rw [actionMean_loss_exact hμ]; simp
    linarith only [h]
  unfold R43_matchedActionCoefficient
  rw [hM,(R41_zeroTilt_optimal_coefficients μ hμ).2.1]
  ring

theorem R43_matched_action_coefficient_slack (μ ε : ℝ) (hμ : μ=1+Real.exp (-μ)) (hε : 0<ε) :
    ∃ r:ℝ, 0<r ∧ ∀ a:ℝ, |a-μ| ≤ r →
      |R43_matchedActionCoefficient a-actionP μ*μ^2/8| ≤ ε := by
  obtain ⟨r,hr,H⟩ := Metric.continuousAt_iff.mp R43_matched_action_coefficient_continuous.continuousAt ε hε
  refine ⟨r/2,by positivity,?_⟩
  intro a ha
  have h : dist a μ<r := by rw [Real.dist_eq]; linarith only [ha,hr]
  have G := H h
  rw [Real.dist_eq,R43_matched_action_coefficient_at_optimum μ hμ] at G
  exact G.le

set_option maxHeartbeats 7200000 in
/-- Choose the action radius before the time threshold, leaving half of
the prescribed curvature slack to the genuine spatial errors. -/
theorem R43_matched_action_near_radius (μ δ : ℝ) (hμ : μ=1+Real.exp (-μ))
    (hδ : 0<δ) (hδ' : δ ≤ 1) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ ≤ 1 ∧ 0 ≤ μ-ρ ∧
      ∀ a c : ℝ, |a-μ| ≤ ρ → |c-μ| ≤ ρ →
        (1-δ/2)*actionP a ≤ actionP c ∧ |c-actionMean c| ≤ δ/4 := by
  have hm : actionMean μ=μ := by
    have h : μ-actionMean μ=0 := by rw [actionMean_loss_exact hμ]; simp
    linarith only [h]
  have hμ₀ : 1<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hP : Continuous actionP := Differentiable.continuous
    (fun a => (R41_actionP_deriv_action a).differentiableAt)
  have hM : Continuous actionMean := Differentiable.continuous
    (fun a => (actionMean_hasDerivAt a).differentiableAt)
  let B := fun c => c-actionMean c
  have hb : Continuous B := continuous_id.sub hM
  let τ := δ*actionP μ/8
  have ht : 0<τ := by unfold τ; positivity [actionP_pos μ]
  obtain ⟨u,hu,HU⟩ := Metric.continuousAt_iff.mp hP.continuousAt τ ht
  obtain ⟨v,hv,HV⟩ := Metric.continuousAt_iff.mp hb.continuousAt (δ/4) (by positivity)
  let ρ := min (min u v/2) 1
  have hρ : 0<ρ := by unfold ρ; positivity
  have hρ' : ρ≤1 := min_le_right _ _
  have hρu : ρ<u := (min_le_left _ _).trans_lt (by linarith only [hu,min_le_left u v])
  have hρv : ρ<v := (min_le_left _ _).trans_lt (by linarith only [hv,min_le_right u v])
  refine ⟨ρ,hρ,hρ',by linarith only [hμ₀,hρ'],?_⟩
  intro a c ha hc
  have Ha := HU (show dist a μ<u by rw [Real.dist_eq]; exact ha.trans_lt hρu)
  have Hc := HU (show dist c μ<u by rw [Real.dist_eq]; exact hc.trans_lt hρu)
  have Hb := HV (show dist c μ<v by rw [Real.dist_eq]; exact hc.trans_lt hρv)
  rw [Real.dist_eq] at Ha Hc Hb
  have hBμ : B μ=0 := by unfold B; rw [hm,sub_self]
  rw [hBμ,sub_zero] at Hb
  have hL : 0 ≤ 1-δ/2 := by linarith only [hδ']
  have hA := mul_le_mul_of_nonneg_left (show actionP a ≤ actionP μ+τ by linarith only [(abs_lt.mp Ha).2]) hL
  have hRes : (1-δ/2)*(actionP μ+τ) ≤ actionP μ-τ := by
    have H := mul_nonneg hδ.le ht.le
    unfold τ at *
    nlinarith only [H,mul_nonneg hδ.le (actionP_pos μ).le]
  exact ⟨hA.trans (hRes.trans (by linarith only [(abs_lt.mp Hc).1])),Hb.le⟩

#print axioms R43_matched_action_coefficient_slack
#print axioms R43_matched_action_near_radius
end StrongMaximalEndpoint
