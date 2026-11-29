import StrongMaximal.ChangedActionRightBand
import StrongMaximal.UpperSupersolution

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

theorem R41_expPhasePayoff_measurable (a ℓ α : ℝ) (s : ℕ→ℝ) (N t : ℕ) :
    Measurable (R41_expPhasePayoff a ℓ α s N t) :=
  (measurable_referencePayoff a N t).mul
    (measurable_weightExp.comp (R41_actualPhase_measurable a ℓ α s N t))

noncomputable def R43_innerPayoff (a ℓ α κ : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ) : ℝ≥0∞ :=
  R41_expPhasePayoff a ℓ α s N t r+ENNReal.ofReal (κ*(t:ℝ))

theorem R43_innerPayoff_measurable (a ℓ α κ : ℝ) (s : ℕ→ℝ) (N t : ℕ) :
    Measurable (R43_innerPayoff a ℓ α κ s N t) :=
  (R41_expPhasePayoff_measurable a ℓ α s N t).add measurable_const

theorem R43_floor_preserves_step (a ℓ α κ c : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ)
    (hκ : 0≤κ)
    (hStep : (∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c) ≤
      R41_expPhasePayoff a ℓ α s N (t+1) r) :
    (∫⁻ z,R43_innerPayoff a ℓ α κ s N t (r-z) ∂incrementLaw c) ≤
      R43_innerPayoff a ℓ α κ s N (t+1) r := by
  unfold R43_innerPayoff
  have hm : Measurable (fun z : ℝ => R41_expPhasePayoff a ℓ α s N t (r-z)) :=
    (R41_expPhasePayoff_measurable a ℓ α s N t).comp (by fun_prop)
  rw [lintegral_add_left hm,
    lintegral_const,measure_univ,mul_one]
  exact add_le_add hStep (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by push_cast; linarith : (t:ℝ)≤((t+1:ℕ):ℝ)) hκ))

theorem R43_residualKernel_matches_increment (p v : ℝ) (g : ℝ→ℝ≥0∞)
    (hg : Measurable g) (hp : 0≤p) (hp1 : p≤1) :
    ∃ c≥0, residualKernel p g v = ∫⁻ z,g (v-z) ∂incrementLaw c := by
  obtain ⟨c,hc,hLaw⟩ := quantile_logLaw hp hp1
  refine ⟨c,hc,?_⟩
  unfold residualKernel
  have hm : Measurable (fun z : ℝ => g (v-z)) := hg.comp (by fun_prop)
  rw [← hLaw,lintegral_map hm (measurable_quantileLog p)]

/-- The right-band R41 estimate applies to the actual rank-action kernel in
R43, and retains the real increasing floor of the inner barrier. -/
theorem R43_right_band_rank_action (α S K₀ κ : ℝ)
    (hα : 1<α) (hS : 0≤S) (hK₀ : 0≤K₀) (hκ : 0≤κ) :
    ∃ ε A : ℝ, 0<ε ∧ 0<A ∧
    ∀ (a p θ μ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → a≤μ → 0≤p → p≤1 → 0<θ → θ≤ε → 8≤n → n+17≤N →
      Monotone s → 0 ≤ s (n+16) → s (n+16)≤S →
      μ=1+Real.exp (-μ) → |a-μ|≤K₀*θ →
      A*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      let t := n+16
      let r := ((n+17:ℕ):ℝ)*saddleMean a θ
      residualKernel p (R43_innerPayoff a (matchedEll a) α κ s N t) r ≤
        R43_innerPayoff a (matchedEll a) α κ s N (t+1) r := by
  obtain ⟨ε,A,hε,hA,hStep⟩ := R41_actual_right_band α S K₀ hα hS hK₀
  refine ⟨ε,A,hε,hA,?_⟩
  intro a p θ μ s N n hN ha0 haμ hp hp1 hθ ht hn hNn hs hs0 hsS hμ hax hW t r
  obtain ⟨c,hc,hLaw⟩ := R43_residualKernel_matches_increment p r
    (R43_innerPayoff a (matchedEll a) α κ s N t)
    (R43_innerPayoff_measurable a (matchedEll a) α κ s N t) hp hp1
  rw [hLaw]
  exact R43_floor_preserves_step a (matchedEll a) α κ c s N t r hκ
    (hStep a c θ μ s N n hN ha0 haμ hc hθ ht hn hNn hs hs0 hsS hμ hax hW).le

#print axioms R43_floor_preserves_step
#print axioms R43_residualKernel_matches_increment
#print axioms R43_right_band_rank_action
end StrongMaximalEndpoint
