import StrongMaximal.ChangedActionR36MatchedReferenceLead
import StrongMaximal.ChangedActionR36NearActionClose
import StrongMaximal.ChangedActionR36ActualFarKernel

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 2800000 in
/-- Closes the actual central single step once the precise numerical
clock/floor budget and the near/far action estimates are supplied. -/
theorem R36_actual_central_step_of_budgets (a μ ℓ α : ℝ) (s : ℕ→ℝ) {N : ℕ}
    (hN : 0<N) (ha : 0 ≤ a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (n : ℕ) (hn : 0<n) (r lo hi ε δ E J floor : ℝ)
    (hε : ε<1) (hδ : 0 < δ) (hE : 0≤E) (haI : a∈Icc lo hi)
    (hα : (1+δ)/(1-ε)^2≤α) :
    let t := n+16
    let T₁ := ((t+1:ℕ):ℝ)
    let V := R36_correctedReal a ℓ α s N
    let K := fun c => ∫ z,V t (r-z) ∂incrementLaw c
    let D := fun c => actionP c*(K c-V t (r-c))
    let f := R41_referenceDensity a (t+1) r
    let Q := 1-R43_leftPrimitive (R41_referenceDensity a (t+1)) r
    let d := -deriv (fun x => (referencePayoff a N (t+1) x).toReal) r
    let p := actionP a
    let b := actionMean a-a
    let X := r/T₁-ℓ
    0 < f → 0≤Q → Q≤1 → Q/(N:ℝ)≤d → (1-ε)*f≤d →
    |D a-p*(f*X/2+b*Q/N)|≤p*f*E →
    (∀ c∈Ioo lo hi, actionP c*((2*actionP c-1)*(K c-V t (r-c))+deriv (V t) (r-c)) ≤
      -((1-ε)*p*d)) →
    (∀ c≥0, c∉Icc lo hi → K c≤K a) →
    K a+R41_poissonSource a ℓ α s t r≤V (t+1) r+J →
    J+(p*(1+1/δ)/(1-ε))*(b^2/N+f*E^2/(1-ε))≤
      (s (t+1)-s t)*f+floor →
    ∀ c≥0, K c≤V (t+1) r+floor := by
  intro t T₁ V K D f Q d p b X hf hQ₀ hQ₁ hQd hdf hDerivative hCurve hFar hRef hSpend c hc
  have hp : 0 < p := actionP_pos a
  have hd : 0 < d := (mul_pos (sub_pos.mpr hε) hf).trans_le hdf
  have hm : 0 < (1-ε)*p*d := by positivity
  let M := f*X/2+b*Q/N
  let err := D a/p-M
  have hErr : |err|≤f*E := by
    have e : err=(D a-p*M)/p := by unfold err; field_simp [hp.ne']
    rw [e,abs_div,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    exact hDerivative.trans_eq (by ring)
  have eD : D a=p*(f*X/2+b*Q/N+err) := by unfold err M; field_simp [hp.ne'] <;> ring
  have hGain := R36_actual_action_gain_of_curvature a μ ℓ α s hN ha ha' hμ n hn r lo hi
    ((1-ε)*p*d) haI hm hCurve hFar c hc
  change K c-K a≤(D a)^2/(2*((1-ε)*p*d)) at hGain
  rw [eD] at hGain
  have H := R36_finite_action_square_budget (b:=b) (x:=X) hp hf (show 0 < (N:ℝ) by exact_mod_cast hN) hε hδ hQ₀ hQ₁
    hQd hdf hE hErr
  have B := hGain.trans H
  have hCoeff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hα (show 0 ≤ p/8 by positivity)) hf.le) (sq_nonneg X)
  have hSource := R36_exact_source a ℓ α ha s t (by unfold t; omega) r
  change R41_poissonSource a ℓ α s t r=α*(p/8)*f*X^2+(s (t+1)-s t)*f at hSource
  rw [hSource] at hRef
  nlinarith only [B,hCoeff,hRef,hSpend]

#print axioms R36_actual_central_step_of_budgets
end StrongMaximalEndpoint
