import StrongMaximal.ChangedActionR43LinearGapLedger
import StrongMaximal.ChangedActionR36SharpAction

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory

theorem R43_early_linear_gap_regular (a ℓ α μ g : ℝ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2 ≤ t) :
    let G := R43_earlyLinearGap a ℓ α μ g s N t
    let P := -(g-(μ-actionMean a))*(t:ℝ)/N
    Continuous G ∧ ∀ x<0,G x=P := by
  intro G P
  have hU : Continuous (R41_poissonPotential a ℓ α s t) := by
    obtain ⟨n,rfl⟩ : ∃ n : ℕ,t=n+2 := ⟨t-2,by omega⟩
    exact (continuous_const.mul (R36_poisson_continuous ha ℓ n)).add
      (continuous_const.mul (R36_density_continuous (t:=n+2) a (by omega)))
  have hv := R36_reference_toReal_continuous a μ ha hμ hN t
  have hA : Continuous (R43_trueDeficit a N t) := by
    unfold R43_trueDeficit
    exact (show Continuous (fun x : ℝ => 1-x/(N:ℝ)+(t:ℝ)*actionMean a/N) by fun_prop).sub hv
  have e : G=fun x => R43_trueDeficit a N t x-R41_poissonPotential a ℓ α s t x+P := by
    funext x
    unfold G
    rw [R43_earlyLinearGap_exact]
    unfold P
    ring
  rw [e]
  refine ⟨(hA.sub hU).add continuous_const,?_⟩
  intro x hx
  dsimp only [R43_trueDeficit,R41_poissonPotential]
  rw [R36_reference_left_affine a μ ha hμ hN t x hx.le]
  rw [(R41_poisson_bounds ha ℓ t x).2.2 hx,(R41_referenceDensity_bounds ha t x).2.2 hx]
  ring

set_option maxHeartbeats 7800000 in
/-- Exact first and second action derivatives of the true linearized gap.
The first is global in c; the second needs just the spatial derivative at
the shifted argument (not smoothness on the whole left tail). -/
theorem R43_actual_early_linear_gap_action_derivatives (a ℓ α μ g : ℝ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2 ≤ t) (r c : ℝ) :
    let G := R43_earlyLinearGap a ℓ α μ g s N t
    let K := fun u => ∫ z,G (r-z) ∂incrementLaw u
    HasDerivAt K (actionP c*(K c-G (r-c))) c ∧
    ∀ D, HasDerivAt G D (r-c) →
      HasDerivAt (deriv K) (actionP c*((2*actionP c-1)*(K c-G (r-c))+D)) c := by
  intro G K
  let P := -(g-(μ-actionMean a))*(t:ℝ)/N
  obtain ⟨hG,hG₀⟩ := R43_early_linear_gap_regular a ℓ α μ g s ha hμ hN ht
  have hC : Continuous G := hG
  have hLin (u : ℝ) (hu : u<0) : G u=P+0*u := by
    rw [zero_mul,add_zero]
    exact hG₀ u hu
  have h₁ := R36_left_affine_weighted_integrable hC P 0 hLin
  have h₂ (x : ℝ) : Integrable (fun z : ℝ => G (x-z)) (expMeasure 1) := by
    rw [← incrementLaw_zero]
    exact R36_left_affine_increment_integrable hC P 0 hLin x 0 le_rfl
  exact ⟨R36_actual_kernel_action_deriv G hC h₁ h₂ r c,
    fun D hD => R36_actual_kernel_action_second G hC h₁ h₂ r c D hD⟩

#print axioms R43_actual_early_linear_gap_action_derivatives
end StrongMaximalEndpoint
