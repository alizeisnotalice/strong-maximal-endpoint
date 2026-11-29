import StrongMaximal.ChangedActionR44EndpointUpper
import Mathlib.Topology.Instances.EReal.Lemmas

namespace StrongMaximalEndpoint
open Filter
open scoped Topology ENNReal

noncomputable def R44_endpoint_normalized_log (μ : ℝ) (Q : ℕ→ℝ≥0∞) (N : ℕ) : ℝ :=
  (Real.log (Q N).toReal-(N:ℝ)*μ+Real.sqrt (μ*(N:ℝ))*paperZ μ N)/Real.log (N:ℝ)

theorem R44_normalized_log_eventually_le (μ C : ℝ) (Q : ℕ→ℝ≥0∞) (hμ : 0<μ)
    (H : ∀ᶠ N : ℕ in atTop, Q N≤ENNReal.ofReal (Real.exp (R44_paperThreshold μ C N))) :
    ∀ᶠ N : ℕ in atTop, R44_endpoint_normalized_log μ Q N≤C := by
  obtain ⟨k,hk,hG⟩ := R44_budget_threshold_gates μ C hμ
  filter_upwards [H,hG] with N hN hG
  obtain ⟨hn,hL,hs,_,_,_,_,_,_⟩ := hG
  have hS : 0≤R44_paperThreshold μ C N := by linarith only [hL,hs]
  have hpos : 0<Real.log (N:ℝ) := zero_lt_one.trans_le hL
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at ht
  have hl : Real.log (Q N).toReal≤R44_paperThreshold μ C N := by
    by_cases h : (Q N).toReal=0
    · rw [h,Real.log_zero]
      exact hS
    · have j := Real.log_le_log (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)) ht
      rwa [Real.log_exp] at j
  unfold R44_endpoint_normalized_log
  apply (div_le_iff₀ hpos).2
  unfold R44_paperThreshold at hl
  linarith only [hl]

theorem R44_limsup_bound_from_thresholds (μ c : ℝ) (Q : ℕ→ℝ≥0∞) (hμ : 0<μ)
    (H : ∀ C, c<C → ∀ᶠ N : ℕ in atTop,
      Q N≤ENNReal.ofReal (Real.exp (R44_paperThreshold μ C N))) :
    Filter.limsup (fun N : ℕ => (R44_endpoint_normalized_log μ Q N:EReal)) atTop≤(c:EReal) := by
  rw [Filter.limsup_le_iff]
  intro z hz
  induction z using EReal.rec with
  | bot => exact (not_lt_of_ge bot_le hz).elim
  | top => exact Eventually.of_forall (fun _ => EReal.coe_lt_top _)
  | coe z =>
    have hcz : c<z := EReal.coe_lt_coe_iff.mp hz
    let C := (c+z)/2
    have h₁ : c<C := by unfold C; linarith only [hcz]
    have h₂ : C<z := by unfold C; linarith only [hcz]
    filter_upwards [R44_normalized_log_eventually_le μ C Q hμ (H C h₁)] with N hN
    exact EReal.coe_lt_coe_iff.mpr (hN.trans_lt h₂)

/-- Paper's exact upper log coefficient for the literal history model
and the original strong maximal operator. The lower bounds and any
equality for the true endpoint constant are deliberately not asserted. -/
theorem R44_actual_endpoint_upper_limsup (μ : ℝ) (hμ : μ=1+Real.exp (-μ)) :
    Filter.limsup (fun N : ℕ => (R44_endpoint_normalized_log μ historyR N:EReal)) atTop≤
      (((3+μ)/12:ℝ):EReal) ∧
    Filter.limsup (fun N : ℕ => (R44_endpoint_normalized_log μ endpointConst N:EReal)) atTop≤
      (((3+μ)/12:ℝ):EReal) := by
  have hp : 0<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  exact ⟨R44_limsup_bound_from_thresholds μ _ historyR hp
    (fun C hC => (R44_endpoint_upper_at_every_larger_coefficient μ C hμ hC).mono (fun _ H => H.1)),
    R44_limsup_bound_from_thresholds μ _ endpointConst hp
    (fun C hC => (R44_endpoint_upper_at_every_larger_coefficient μ C hμ hC).mono (fun _ H => H.2))⟩

#print axioms R44_actual_endpoint_upper_limsup
end StrongMaximalEndpoint
