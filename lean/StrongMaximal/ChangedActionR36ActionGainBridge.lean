import StrongMaximal.ChangedActionR36CorrectionBudget
import StrongMaximal.ChangedActionR36CentralReference

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 1800000 in
/-- Applies the sharp variational gain to the actual corrected kernel.
The numerical curvature estimate and far-action exclusion are not assumed
implicitly; they are the two main premises. -/
theorem R36_actual_action_gain_of_curvature (a μ ℓ α : ℝ) (s : ℕ→ℝ) {N : ℕ}
    (hN : 0<N) (ha : 0 ≤ a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (n : ℕ) (hn : 0<n) (r lo hi m : ℝ) (haI : a∈Icc lo hi) (hm : 0 < m) :
    let t := n+16
    let F := R36_correctedReal a ℓ α s N t
    let K := fun c => ∫ z,F (r-z) ∂incrementLaw c
    let D := fun c => actionP c*(K c-F (r-c))
    (∀ c∈Ioo lo hi, actionP c*((2*actionP c-1)*(K c-F (r-c))+deriv F (r-c)) ≤ -m) →
    (∀ c≥0, c∉Icc lo hi → K c≤K a) →
    ∀ c≥0, K c-K a≤(D a)^2/(2*m) := by
  intro t F K D hCurve hFar c hc
  have h₁ (c : ℝ) : HasDerivAt K (D c) c :=
    R36_corrected_action_derivative a ℓ α μ s ha hμ hN (t:=t) (by unfold t; omega) r c
  let v := fun x => (referencePayoff a N t x).toReal
  let U := R41_poissonPotential a ℓ α s t
  have hF (x : ℝ) : DifferentiableAt ℝ F x := by
    have H := R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) x
    have hV : DifferentiableAt ℝ v x := H.1.differentiableAt
    have hu : DifferentiableAt ℝ U x := R36_actual_potential_globally_differentiable a ℓ α s ha ha' n hn x
    exact (R36_exp_jet_first v U x _ _ (R36_reference_toReal_finite a hN t x).1.ne'
      hV.hasDerivAt hu.hasDerivAt).differentiableAt
  have e : deriv K=D := funext fun c => (h₁ c).deriv
  let E := fun c => actionP c*((2*actionP c-1)*(K c-F (r-c))+deriv F (r-c))
  have h₂ (c : ℝ) : HasDerivAt D (E c) c := by
    have H := R36_actual_corrected_action_second a ℓ α μ s ha hμ hN (t:=t)
      (by unfold t; omega) r c (deriv F (r-c)) (hF _).hasDerivAt
    change HasDerivAt (deriv K) (E c) c at H
    rw [e] at H
    exact H
  by_cases hcI : c∈Icc lo hi
  · exact R36_curvature_sharp_gain (F:=K) (D:=D) (E:=E) haI hcI hm
      (fun u _ => h₁ u) (fun u _ => h₂ u) hCurve
  · exact (sub_nonpos.mpr (hFar c hc hcI)).trans (by positivity)

#print axioms R36_actual_action_gain_of_curvature
end StrongMaximalEndpoint
