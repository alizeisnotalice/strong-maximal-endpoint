import StrongMaximal.ChangedActionR36CorrectionLikelihood
import StrongMaximal.ChangedActionR36WeightedTaylor

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 2100000 in
/-- Actual change-of-action first derivative with both the vanishing mean
factor b and the weighted spatial curvature budget retained. -/
theorem R36_actual_nonlinear_action_first_budget (a μ ℓ α : ℝ) (s : ℕ→ℝ) {N : ℕ}
    (hN : 0<N) (ha : 0 ≤ a) (ha3 : a≤3) (hμ : μ=1+Real.exp (-μ))
    (n : ℕ) (hn : 0<n) (r A W E₀ E₁ E₂ B₁ B₂ : ℝ)
    (hA : 0 ≤ A) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    let t := n+16
    let v := fun x => (referencePayoff a N t x).toReal
    let U := R41_poissonPotential a ℓ α s t
    let F := R36_nonlinearCorrection a ℓ α s N t
    let w := fun x => U x/v x
    let b := actionMean a-a
    let G := fun c => ∫ z,F (r-z) ∂incrementLaw c
    let L := E₁+W*B₁+E₀/(N:ℝ)
    let X₁ := Real.exp W*(W^2*B₁+W*E₀/(N:ℝ)+E₁)*A
    let X₂ := Real.exp W*(W^2*B₂+E₂+(A/v r)*L^2)*A
    (∀ x≤r, 0 ≤ w x ∧ w x≤W) →
    (∀ z≥0, |U (r-z)|≤E₀*A*Real.exp (z/16)) →
    (∀ z≥0, |deriv U (r-z)|≤E₁*A*Real.exp (z/16)) →
    (∀ z≥0, |deriv (deriv U) (r-z)|≤E₂*A*Real.exp (z/16)) →
    (∀ z≥0, |deriv v (r-z)|≤B₁*A*Real.exp (z/16)+v (r-z)/(N:ℝ)) →
    (∀ z≥0, |deriv (deriv v) (r-z)|≤B₂*A*Real.exp (z/16)) →
    |deriv G a|≤actionP a*Real.exp (a/8)*(|b| *X₁+8*R41_doobMomentPolyConst*X₂) := by
  intro t v U F w b G L X₁ X₂ hW h₀ h₁ h₂ h₃ h₄
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha]
  have hW₀ := (hW r le_rfl).1.trans (hW r le_rfl).2
  have hv : 0 < v r := (R36_reference_toReal_finite a hN t r).1
  have hX₂ : 0≤X₂ := by unfold X₂; positivity
  have hp := actionP_pos a
  have hJets (z : ℝ) (hz : 0≤z) :
      |deriv F (r-z)|≤X₁*Real.exp (z/8) ∧
      HasDerivAt (deriv F) (deriv (deriv F) (r-z)) (r-z) ∧
      |deriv (deriv F) (r-z)|≤X₂*Real.exp (z/8) :=
    R36_correction_jets_with_likelihood a μ ℓ α s hN ha ha' hμ n hn r z A W E₀ E₁ E₂ B₁ B₂ hz
      hA hE₀ hE₁ hE₂ hB₁ hB₂ (hW _ (sub_le_self _ hz)) (h₀ z hz) (h₁ z hz)
      (h₂ z hz) (h₃ z hz) (h₄ z hz)
  have hF (x : ℝ) : DifferentiableAt ℝ F x := by
    have hu := R36_actual_potential_globally_differentiable a ℓ α s ha ha' n hn x
    have hv := (R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) x).1.differentiableAt
    exact (R36_correction_jet_first v U x _ _ (R36_reference_toReal_finite a hN t x).1.ne'
      hv.hasDerivAt hu.hasDerivAt).differentiableAt
  have hSecond (x : ℝ) (hx : x≤r) :
      ∃ d, HasDerivAt (deriv F) d x ∧ |d|≤X₂*Real.exp ((1/8:ℝ)*(r-x)) := by
    obtain ⟨_,hD,hb⟩ := hJets (r-x) (sub_nonneg.mpr hx)
    rw [sub_sub_cancel] at hD hb
    exact ⟨_,hD,hb.trans_eq (by rw [show (r-x)/8=(1/8:ℝ)*(r-x) by ring])⟩
  have H := R36_actual_cancellation_from_second a μ ℓ α s ha ha3 hμ hN (t:=t) (by unfold t; omega)
    r X₂ (1/8) hX₂ (by norm_num) le_rfl (fun x _ => hF x) hSecond
  change |deriv G a+actionP a*b*deriv F (r-a)|≤_ at H
  have hE : deriv G a=(deriv G a+actionP a*b*deriv F (r-a))-actionP a*b*deriv F (r-a) := by ring
  calc
    |deriv G a| ≤ |deriv G a+actionP a*b*deriv F (r-a)|+|actionP a*b*deriv F (r-a)| := by
      nth_rw 1 [hE]
      exact abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_pos hp]
      have G := mul_le_mul_of_nonneg_left (hJets a ha).1 (mul_nonneg hp.le (abs_nonneg b))
      exact (add_le_add H G).trans_eq (by rw [show (1/8:ℝ)*a=a/8 by ring]; ring)

#print axioms R36_actual_nonlinear_action_first_budget
end StrongMaximalEndpoint
