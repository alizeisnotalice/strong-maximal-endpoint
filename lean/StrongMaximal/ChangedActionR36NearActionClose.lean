import StrongMaximal.ChangedActionR36NearCoefficient
import StrongMaximal.ChangedActionR36ActionGainBridge

namespace StrongMaximalEndpoint
open MeasureTheory Set

theorem R36_near_curvature_from_spatial_errors (a μ ℓ α : ℝ) (s : ℕ→ℝ) {N : ℕ}
    (hN : 0<N) (ha : 0 ≤ a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (n : ℕ) (hn : 0<n) (r c d ε E₀ E₁ : ℝ)
    (hd : 0 < d) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hcoef : (1-ε/2)*actionP a≤R36_actionCurvatureMain c)
    (hSpend : E₀+E₁≤(ε/2)*actionP a*d) :
    let t := n+16
    let V := R36_correctedReal a ℓ α s N t
    let K := fun c => ∫ z,V (r-z) ∂incrementLaw c
    |K c-V (r-c)-(actionMean c-c)*d|≤E₀ →
    |deriv V (r-c)+d|≤E₁ →
    HasDerivAt (deriv K)
      (actionP c*((2*actionP c-1)*(K c-V (r-c))+deriv V (r-c))) c ∧
    actionP c*((2*actionP c-1)*(K c-V (r-c))+deriv V (r-c)) ≤
      -((1-ε)*actionP a*d) := by
  intro t V K h₀ h₁
  let p := actionP c
  let m := actionMean c-c
  let F := K c-V (r-c)
  let T := deriv V (r-c)
  have hp : 0 ≤ p := (actionP_pos c).le
  have hp' : p≤1 := actionP_le_one c
  have hp₂ : |2*p-1|≤1 := abs_le.mpr ⟨by linarith only [hp],by linarith only [hp']⟩
  let v := fun x => (referencePayoff a N t x).toReal
  let U := R41_poissonPotential a ℓ α s t
  have hD : DifferentiableAt ℝ V (r-c) := by
    have hv := (R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) (r-c)).1
    have hU := (R36_actual_potential_globally_differentiable a ℓ α s ha ha' n hn (r-c)).hasDerivAt
    exact (R36_exp_jet_first v U (r-c) _ _ (R36_reference_toReal_finite a hN t (r-c)).1.ne' hv hU).differentiableAt
  refine ⟨R36_actual_corrected_action_second a ℓ α μ s ha hμ hN (t:=t) (by unfold t; omega)
    r c (deriv V (r-c)) hD.hasDerivAt,?_⟩
  have hterm : (2*p-1)*(F-m*d)+(T+d)≤E₀+E₁ := by
    have H : (2*p-1)*(F-m*d)≤E₀ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul hp₂ h₀ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith only [H,(abs_le.mp h₁).2]
  have hErr : p*((2*p-1)*(F-m*d)+(T+d))≤E₀+E₁ := by
    exact (mul_le_mul_of_nonneg_left hterm hp).trans
      ((mul_le_mul_of_nonneg_right hp' (add_nonneg hE₀ hE₁)).trans_eq (one_mul _))
  have H := mul_le_mul_of_nonneg_right hcoef hd.le
  unfold R36_actionCurvatureMain at H
  change (1-ε/2)*actionP a*d≤p*(1-(2*p-1)*m)*d at H
  change p*((2*p-1)*F+T)≤_
  nlinarith only [H,hErr,hSpend]

#print axioms R36_near_curvature_from_spatial_errors
end StrongMaximalEndpoint
