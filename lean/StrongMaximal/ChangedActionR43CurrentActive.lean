import StrongMaximal.ChangedActionR43EarlyBandBudgetScalar

namespace StrongMaximalEndpoint

/-- Activity gives the true contact ratio and floor gates, while the
nonactive branch of clipping is handled without the derivative proof. -/
theorem R43_current_active_gap_controls
    (a μ ℓ α g r : ℝ) (N t : ℕ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hN : 0<N) (hs : 0 ≤ s t)
    (hg : 0 ≤ g-(μ-actionMean a))
    (hAct : 0 < R43_earlyGap a ℓ α μ g s N t r) :
    let A := R43_trueDeficit a N t r
    let U := R41_poissonPotential a ℓ α s t r
    let Q := U/A
    0<A ∧ 0 ≤ Q ∧ Q ≤ 1 ∧ (g-(μ-actionMean a))*(t:ℝ)/N ≤ A := by
  intro A U Q
  let v := (referencePayoff a N t r).toReal
  have hv : 0 < v := (R36_reference_toReal_finite a hN t r).1
  have hU : 0 ≤ U := by
    unfold U R41_poissonPotential
    exact add_nonneg (mul_nonneg hα (R41_poisson_bounds ha ℓ t r).1)
      (mul_nonneg hs (R41_referenceDensity_bounds ha t r).1)
  have hE : 0 ≤ R43_earlyRemainder a ℓ α s N t r := (R43_exp_remainder_bound hv hU).1
  rw [R43_earlyGap_decompose] at hAct
  have hF : 0 ≤ (g-(μ-actionMean a))*(t:ℝ)/N := by positivity
  have hA : 0 < A := by unfold A U at *; linarith only [hU,hE,hF,hAct]
  have hg' : U ≤ A := by unfold A U at *; linarith only [hU,hE,hF,hAct]
  have hFloor : (g-(μ-actionMean a))*(t:ℝ)/N ≤ A := by unfold A U at *; linarith only [hU,hE,hAct]
  exact ⟨hA,div_nonneg hU hA.le,(div_le_iff₀ hA).2 (by simpa only [one_mul] using hg'),hFloor⟩

#print axioms R43_current_active_gap_controls
end StrongMaximalEndpoint
