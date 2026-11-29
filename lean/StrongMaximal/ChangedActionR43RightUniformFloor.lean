import StrongMaximal.ChangedActionR43Floor

namespace StrongMaximalEndpoint
open MeasureTheory

/-- The right-band R41 estimate applies to the actual rank-action kernel in
R43, and retains the real increasing floor of the inner barrier. -/
theorem R43_right_band_rank_action_uniform_floor (α S K₀ : ℝ)
    (hα : 1<α) (hS : 0≤S) (hK₀ : 0≤K₀) :
    ∃ ε A : ℝ, 0<ε ∧ 0<A ∧
    ∀ (a p θ μ κ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0≤κ → 0<N → 0≤a → a≤μ → 0≤p → p≤1 → 0<θ → θ≤ε → 8≤n → n+17≤N →
      Monotone s → 0 ≤ s (n+16) → s (n+16)≤S →
      μ=1+Real.exp (-μ) → |a-μ|≤K₀*θ →
      A*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      let t := n+16
      let r := ((n+17:ℕ):ℝ)*saddleMean a θ
      residualKernel p (R43_innerPayoff a (matchedEll a) α κ s N t) r ≤
        R43_innerPayoff a (matchedEll a) α κ s N (t+1) r := by
  obtain ⟨ε,A,hε,hA,hStep⟩ := R41_actual_right_band α S K₀ hα hS hK₀
  refine ⟨ε,A,hε,hA,?_⟩
  intro a p θ μ κ s N n hκ hN ha0 haμ hp hp1 hθ ht hn hNn hs hs0 hsS hμ hax hW t r
  obtain ⟨c,hc,hLaw⟩ := R43_residualKernel_matches_increment p r
    (R43_innerPayoff a (matchedEll a) α κ s N t)
    (R43_innerPayoff_measurable a (matchedEll a) α κ s N t) hp hp1
  rw [hLaw]
  exact R43_floor_preserves_step a (matchedEll a) α κ c s N t r hκ
    (hStep a c θ μ s N n hN ha0 haμ hc hθ ht hn hNn hs hs0 hsS hμ hax hW).le

#print axioms R43_right_band_rank_action_uniform_floor
end StrongMaximalEndpoint
