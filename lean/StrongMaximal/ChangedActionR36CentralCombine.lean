import StrongMaximal.ChangedActionR36CentralStepBudget
import StrongMaximal.ChangedActionR36ClockEventual
import StrongMaximal.ChangedActionR36SourceMonomials

namespace StrongMaximalEndpoint
open MeasureTheory Set

theorem R36_actual_action_derivative_split (a μ ℓ α : ℝ) (s : ℕ→ℝ)
    (ha : 0≤a) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r : ℝ) :
    let V := R36_correctedReal a ℓ α s N t
    let v := fun x => (referencePayoff a N t x).toReal
    let F := R36_nonlinearCorrection a ℓ α s N t
    let G := fun c => ∫ z,v (r-z) ∂incrementLaw c
    let H := fun c => ∫ z,F (r-z) ∂incrementLaw c
    let K := fun c => ∫ z,V (r-z) ∂incrementLaw c
    actionP a*(K a-V (r-a))=deriv G a+deriv H a := by
  intro V v F G H K
  have hG := (R36_actual_reference_action_deriv a μ ha hμ hN (t:=t) r a).deriv
  have hH := (R36_nonlinearCorrection_action a ℓ α μ s ha hμ hN ht r a).deriv
  change deriv G a=actionP a*(G a-v (r-a)) at hG
  change deriv H a=actionP a*(H a-F (r-a)) at hH
  have e (x : ℝ) : V x=v x+F x := by
    change V x=v x+(V x-v x)
    ring
  have hi := R43_ref_toReal_integrable a μ ha hμ N t r
  obtain ⟨hFc,hF₀⟩ := R36_nonlinearCorrection_cont_left a ℓ α μ s ha hμ hN ht
  have hz (x : ℝ) (hx : x<0) : F x=0+0*x := by simpa using hF₀ x hx
  have hi' := R36_left_affine_increment_integrable hFc 0 0 hz r a ha
  have hK : K a=G a+H a := by
    unfold K G H
    simp_rw [e]
    exact integral_add hi hi'
  rw [hG,hH,hK,e]
  ring

set_option maxHeartbeats 3500000 in
/-- The action reference and nonlinear slopes and normalized Jensen loss
close the actual central step once the physical near-far tests are met.
The source settles with the stated explicit O(b²/N) finite floor. -/
theorem R36_central_step_combined (a μ α ε δ σ ρ CJ CR CA B Λ r : ℝ)
    (n N : ℕ) (hN : 0<N) (hn : 0<n)
    (ha : 0≤a) (ha3 : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (hε : ε<1) (hσ : 0<σ) (hδ : 0<δ) (haδ : |a-μ|≤δ)
    (hα : (1+σ)/(1-ε)^2≤α)
    (hCJ : 0≤CJ) (hCR : 0≤CR) (hCA : 0≤CA) (hρ : 0≤ρ)
    (hΛ : (1+1/σ)/(1-ε)≤Λ) :
    let t := n+16
    let τ := Real.sqrt (t:ℝ)
    let ℓ := 2*a-actionMean a
    let s := R36_calibratedSource B
    let v := fun x => (referencePayoff a N t x).toReal
    let F := R36_nonlinearCorrection a ℓ α s N t
    let V := R36_correctedReal a ℓ α s N
    let K := fun c => ∫ z,V t (r-z) ∂incrementLaw c
    let f := R41_referenceDensity a (t+1) r
    let Q := 1-R43_leftPrimitive (R41_referenceDensity a (t+1)) r
    let d := -deriv (fun x => (referencePayoff a N (t+1) x).toReal) r
    let p := actionP a
    let b := actionMean a-a
    let X := r/((t+1:ℕ):ℝ)-ℓ
    let E := CR*ρ^2+CA*(τ^2*ρ^4+τ^4*ρ^6)
    let J := CJ*f*τ^4*ρ^7
    let q := p*(1+1/σ)/(1-ε)
    0 < f → 0≤Q → Q≤1 → Q/(N:ℝ)≤d → (1-ε)*f≤d →
    |deriv (fun c => ∫ z,v (r-z) ∂incrementLaw c) a-p*(f*X/2+b*Q/N)|≤p*f*CR*ρ^2 →
    |deriv (fun c => ∫ z,F (r-z) ∂incrementLaw c) a|≤p*CA*f*(τ^2*ρ^4+τ^4*ρ^6) →
    K a+R41_poissonSource a ℓ α s t r≤V (t+1) r+J →
    (∀ c∈Ioo (μ-δ) (μ+δ), actionP c*((2*actionP c-1)*(K c-V t (r-c))+deriv (V t) (r-c)) ≤
      -((1-ε)*p*d)) →
    (∀ c≥0, c∉Icc (μ-δ) (μ+δ) → K c≤K a) →
    (∃ CJ' CE', J≤CJ'*f*R36_logCubeSource t ∧ E^2≤CE'*R36_logCubeSource t ∧
      CJ'+q*(CE'/(1-ε))≤B) →
    ∀ c≥0, K c≤V (t+1) r+Λ*(b^2/N) := by
  intro t τ ℓ s v F V K f Q d p b X E J q hf hQ hQ₁ hQd hfd hRef hNon hJ hNear hFar hSource
  obtain ⟨CJ',CE',hJ',hE',hB⟩ := hSource
  have hτ : 0≤τ := Real.sqrt_nonneg _
  have hE : 0≤E := by unfold E; positivity
  have hq : 0≤q := by unfold q p; positivity [actionP_pos a]
  have hqp : q≤Λ := by
    unfold q p
    apply le_trans _ hΛ
    exact div_le_div_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (actionP_le_one a) (show 0≤1+1/σ by positivity))
      (sub_pos.mpr hε).le
  have hSpend := R36_calibratedSource_spends t J E f b (N:ℝ) q (1-ε) CJ' CE' B hf.le hq
    (sub_pos.mpr hε) hJ' hE' hB
  have hSpend' := hSpend.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hqp (by positivity : 0≤b^2/(N:ℝ))))
  have hi := R36_actual_action_derivative_split a μ ℓ α s ha hμ hN (t:=t) (by unfold t; omega) r
  change p*(K a-V t (r-a))=deriv (fun c => ∫ z,v (r-z) ∂incrementLaw c) a+
    deriv (fun c => ∫ z,F (r-z) ∂incrementLaw c) a at hi
  have hD : |p*(K a-V t (r-a))-p*(f*X/2+b*Q/N)|≤p*f*E := by
    rw [hi,add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add hRef hNon).trans_eq (by unfold E; ring))
  have haI : a∈Icc (μ-δ) (μ+δ) :=
    ⟨by have e := (abs_le.mp haδ).1; linarith only [e],
     by have e := (abs_le.mp haδ).2; linarith only [e]⟩
  exact R36_actual_central_step_of_budgets a μ ℓ α s hN ha ha3 hμ n hn r (μ-δ) (μ+δ) ε σ E J
    (Λ*(b^2/N)) hε hσ hE haI hα hf hQ hQ₁ hQd hfd hD hNear hFar hJ hSpend'

#print axioms R36_actual_action_derivative_split
#print axioms R36_central_step_combined
end StrongMaximalEndpoint
