import StrongMaximal.ChangedActionR43LeftProbability

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

/-- The actual finite-horizon left-floor ledger. The loss coefficient
is μ−m(a), not the discrepancy between 1 and the reference payoff. -/
theorem R43_late_floor_switch (a ℓ α κ μ : ℝ) (s : ℕ→ℝ) {N : ℕ} (hN : 0<N)
    (t : ℕ) (r : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (hα : 0≤α) (hκ : 0≤κ) (hs : 0 ≤ s t)
    (hBudget : R43_leftProbability a t r+R43_gammaBump N t r ≤
      (κ-(μ-actionMean a)/(N:ℝ))*(t:ℝ)) :
    R43_leftOuter μ N t r≤R43_innerPayoff a ℓ α κ s N t r := by
  have H := R43_reference_affine_lower a μ ha hμ hN t r
  have hf := (R41_referencePayoff_finite_pos a (1/2) hN t r (by norm_num) (by norm_num)).2
  have hRight : referencePayoff a N t r+ENNReal.ofReal (κ*(t:ℝ))≤
      R43_innerPayoff a ℓ α κ s N t r := by
    unfold R43_innerPayoff
    have hI := R43_reference_le_inner a ℓ α 0 s N t r ha hα hs
    unfold R43_innerPayoff at hI
    simp only [zero_mul,ENNReal.ofReal_zero,add_zero] at hI
    exact add_le_add hI le_rfl
  refine le_trans ?_ hRight
  unfold R43_leftOuter R43_leftOuterReal
  rw [← ENNReal.ofReal_toReal hf,← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [div_eq_mul_inv] at hBudget H ⊢
  linarith only [hBudget,H]

theorem R43_late_floor_chernoff_gate (a ℓ α κ μ q : ℝ) (s : ℕ→ℝ) {N : ℕ} (hN : 0<N)
    (t : ℕ) (r : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (hα : 0≤α) (hκ : 0≤κ) (hs : 0 ≤ s t) (hq : 0≤q)
    (hBudget : Real.exp (q*r+(t:ℝ)*actionLogMGF a (-q))+R43_gammaBump N t r ≤
      (κ-(μ-actionMean a)/(N:ℝ))*(t:ℝ)) :
    R43_outer μ N t r≤R43_innerPayoff a ℓ α κ s N t r := by
  apply (min_le_left _ _).trans
  exact R43_late_floor_switch a ℓ α κ μ s hN t r ha hμ hα hκ hs
    ((add_le_add (R43_leftProbability_chernoff a q hq t r) le_rfl).trans hBudget)

#print axioms R43_late_floor_switch
#print axioms R43_late_floor_chernoff_gate
end StrongMaximalEndpoint
