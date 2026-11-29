import StrongMaximal.ChangedActionR43MatchedAllAction
import StrongMaximal.ChangedActionR43AllLeftRemainder

namespace StrongMaximalEndpoint
open MeasureTheory Filter

set_option maxHeartbeats 10000000 in
/-- Once the physical all-action loss fits the explicit source slack,
close the true nonlinear early-left step. The predecessor exponential
remainder is charged only once, and the exact time floor is retained. -/
theorem R43_early_physical_action_settlement
    (a ℓ α μ g r M B : ℝ) (s : ℕ→ℝ) {N t : ℕ}
    (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ)) (hα : 0 ≤ α) (hN : 0<N) (ht : 2 ≤ t)
    (hs : 0 ≤ s (t+1)) :
    let G := R43_earlyLinearGap a ℓ α μ g s N
    let E := R43_earlyRemainder a ℓ α s N
    let F := R43_earlyGap a ℓ α μ g s N
    let f := R41_referenceDensity a (t+1) r
    let src := α*(actionP a/8)*f*(r/((t+1:ℕ):ℝ)-ℓ)^2+(s (t+1)-s t)*f
    let floor := (g-(μ-actionMean a))/N
    M+B ≤ src+floor →
    (∀ c≥0, (∫ z,G t (r-z) ∂incrementLaw a)-(∫ z,G t (r-z) ∂incrementLaw c) ≤ M) →
    (∀ z≥0, E t (r-z) ≤ B) →
    ∀ c≥0, F (t+1) r ≤ ∫ z,F t (r-z) ∂incrementLaw c := by
  intro G E F f src floor hPay hLoss hBound c hc
  let U := R41_poissonPotential a ℓ α s (t+1) r
  let v := (referencePayoff a N (t+1) r).toReal
  have hU : 0 ≤ U := by
    unfold U R41_poissonPotential
    exact add_nonneg (mul_nonneg hα (R41_poisson_bounds ha ℓ (t+1) r).1)
      (mul_nonneg hs (R41_referenceDensity_bounds ha (t+1) r).1)
  have hv : 0<v := (R36_reference_toReal_finite a hN (t+1) r).1
  have hCur : 0 ≤ E (t+1) r := by
    change 0 ≤ v*Real.exp (U/v)-v-U
    exact (R43_exp_remainder_bound hv hU).1
  have hD : Continuous (R41_poissonPotential a ℓ α s t) := by
    obtain ⟨m,hm⟩ : ∃ m : ℕ,t=m+2 := ⟨t-2,by omega⟩
    rw [hm]
    exact (continuous_const.mul (R36_poisson_continuous ha ℓ m)).add
      (continuous_const.mul (R36_density_continuous (t:=m+2) a (by omega)))
  have hU' : Integrable (fun z => R41_poissonPotential a ℓ α s t (r-z)) (incrementLaw c) :=
    R36_left_affine_increment_integrable hD 0 0 (fun x hx => by
      unfold R41_poissonPotential
      rw [(R41_poisson_bounds ha ℓ t x).2.2 hx,(R41_referenceDensity_bounds ha t x).2.2 hx]
      ring) r c hc
  have hV : Integrable (fun z => (referencePayoff a N t (r-z)).toReal) (incrementLaw c) :=
    R36_left_affine_increment_integrable (R36_reference_toReal_continuous a μ ha hμ hN t)
      (1+(t:ℝ)*actionMean a/N) (-(1/(N:ℝ))) (fun x hx => by
        rw [R36_reference_left_affine a μ ha hμ hN t x hx.le]; ring) r c hc
  have hE : Integrable (fun z => E t (r-z)) (incrementLaw c) :=
    ((R43_early_corrected_integrable a ℓ α μ c s ha hμ hN ht r hc).sub hV).sub hU'
  have hAE : ∀ᵐ z ∂incrementLaw c, E t (r-z) ≤ B := by
    filter_upwards [R41_increment_nonneg_ae hc] with z hz
    exact hBound z hz
  have hRef := R43_earlyLinearGap_reference_ledger a ℓ α μ g s ha hμ hN ht r
  simp only [R36_exact_source a ℓ α ha s t ht r] at hRef
  change (∫ z,G t (r-z) ∂incrementLaw a)-G (t+1) r=src+floor at hRef
  have hGain : B ≤ (∫ z,G t (r-z) ∂incrementLaw c)-G (t+1) r := by
    linarith only [hPay,hRef,hLoss c hc]
  exact R43_earlyLinearGap_transfer_all_actions a ℓ α μ g c s ha hμ hN ht r hc B B
    hE hCur hAE le_rfl hGain

#print axioms R43_early_physical_action_settlement
end StrongMaximalEndpoint
