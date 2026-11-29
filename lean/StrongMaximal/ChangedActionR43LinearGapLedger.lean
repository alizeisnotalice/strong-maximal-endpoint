import StrongMaximal.ChangedActionR43LinearizedEarlyGap

namespace StrongMaximalEndpoint
open MeasureTheory

noncomputable def R43_earlyLinearGap (a ℓ α μ g : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ) : ℝ :=
  R43_earlyGap a ℓ α μ g s N t r + R43_earlyRemainder a ℓ α s N t r

theorem R43_earlyLinearGap_exact (a ℓ α μ g : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ) :
    R43_earlyLinearGap a ℓ α μ g s N t r =
      R43_trueDeficit a N t r-R41_poissonPotential a ℓ α s t r-(g-(μ-actionMean a))*(t:ℝ)/N := by
  unfold R43_earlyLinearGap
  rw [R43_earlyGap_decompose]
  ring

theorem R43_earlyGap_integrable_all_actions (a ℓ α μ g c : ℝ) (s : ℕ→ℝ)
    (ha : 0≤ a) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ}
    (hN : 0<N) (ht : 2≤t) (r : ℝ) (hc : 0≤c) :
    Integrable (fun z => R43_earlyGap a ℓ α μ g s N t (r-z)) (incrementLaw c) := by
  let P := 1-r/(N:ℝ)+(t:ℝ)*μ/N
  have hL : Integrable (fun z : ℝ => 1-(r-z)/(N:ℝ)+(t:ℝ)*μ/N) (incrementLaw c) := by
    have e (z : ℝ) : 1-(r-z)/(N:ℝ)+(t:ℝ)*μ/N=P+(1/(N:ℝ))*z := by unfold P; ring
    simp_rw [e]
    exact (R43_integral_affine c P _).1
  have hI := (R43_early_corrected_integrable a ℓ α μ c s ha hμ hN ht r hc).add
    (integrable_const (g*(t:ℝ)/N))
  exact hL.sub hI

theorem R43_earlyLinearGap_reference_ledger (a ℓ α μ g : ℝ) (s : ℕ→ℝ)
    (ha : 0≤ a) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ}
    (hN : 0<N) (ht : 2≤t) (r : ℝ) :
    let G := R43_earlyLinearGap a ℓ α μ g s N
    (∫ z,G t (r-z) ∂incrementLaw a)-G (t+1) r =
      R41_poissonSource a ℓ α s t r+(g-(μ-actionMean a))/N := by
  intro G
  let E := R43_earlyRemainder a ℓ α s N
  let F := R43_earlyGap a ℓ α μ g s N
  let f := fun z => F t (r-z)
  let e := fun z => E t (r-z)
  have hF : Integrable f (incrementLaw a) := R43_earlyGap_integrable_all_actions a ℓ α μ g a s ha hμ hN ht r ha
  have hU : Integrable (fun z => R41_poissonPotential a ℓ α s t (r-z)) (incrementLaw a) :=
    ((R41_poisson_predecessor_integrable ha ℓ t r).const_mul α).add
      ((R41_referenceDensity_predecessor_integrable ha t r).const_mul (s t))
  have hE : Integrable e (incrementLaw a) :=
    ((R43_early_corrected_integrable a ℓ α μ a s ha hμ hN ht r ha).sub
      (R43_ref_toReal_integrable a μ ha hμ N t r)).sub hU
  have h := R43_earlyGap_ref_integral a ℓ α μ g s ha hμ hN ht r
  change (∫ z,f z ∂incrementLaw a)-F (t+1) r =
    R41_poissonSource a ℓ α s t r+(E (t+1) r-(∫ z,e z ∂incrementLaw a))+(g-(μ-actionMean a))/N at h
  change (∫ z,f z+e z ∂incrementLaw a)-(F (t+1) r+E (t+1) r) = _
  rw [integral_add hF hE]
  linarith only [h]

theorem R43_earlyLinearGap_transfer_all_actions (a ℓ α μ g c : ℝ) (s : ℕ→ℝ)
    (ha : 0≤ a) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ}
    (hN : 0<N) (ht : 2≤t) (r : ℝ) (hc : 0≤c) (B ε : ℝ) :
    let G := R43_earlyLinearGap a ℓ α μ g s N
    let E := R43_earlyRemainder a ℓ α s N
    let F := R43_earlyGap a ℓ α μ g s N
    Integrable (fun z => E t (r-z)) (incrementLaw c) →
    0≤ E (t+1) r → (∀ᵐ z ∂incrementLaw c, E t (r-z)≤ B) → B≤ε →
    ε≤(∫ z,G t (r-z) ∂incrementLaw c)-G (t+1) r →
    F (t+1) r≤∫ z,F t (r-z) ∂incrementLaw c := by
  intro G E F hE hE₁ hB hε hG
  let f := fun z => F t (r-z)
  let e := fun z => E t (r-z)
  have hF : Integrable f (incrementLaw c) :=
    R43_earlyGap_integrable_all_actions a ℓ α μ g c s ha hμ hN ht r hc
  have hH := R43_linearized_action_transfer (incrementLaw c) (f+e) e
    (F (t+1) r+E (t+1) r) (E (t+1) r) B ε (hF.add hE) hE hE₁ hB hε hG
  simpa only [Pi.add_apply,add_sub_cancel_right,f] using hH

#print axioms R43_earlyLinearGap_reference_ledger
#print axioms R43_earlyLinearGap_transfer_all_actions
end StrongMaximalEndpoint
