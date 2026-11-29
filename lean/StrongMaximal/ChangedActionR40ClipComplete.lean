import StrongMaximal.ChangedActionR40ClipCompare

namespace StrongMaximalEndpoint

theorem R40_scalar_clip_margin {T θ α δ C L P D w : ℝ}
    (hT : 1≤T) (hθ : 0<θ) (hθ1 : θ≤1) (hα : 1<α)
    (hδ : 0<δ) (hC : 0≤C) (hL : 0≤L) (hP : 0<P)
    (hD : δ*θ^3≤D) (hWh : α*T*D-L*θ≤w)
    (hsmall : 4*C*θ≤(α-1)*δ)
    (hlarge : 4*(L+|Real.log P|+1)*(1+Real.log T)≤(α-1)*δ*T*θ^3) :
    T*(D+C*θ^4)+Real.log (T/P)≤w := by
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hlog : 0≤Real.log T := Real.log_nonneg hT
  rw [Real.log_div hTp.ne' hP.ne']
  have hQ : L*θ+Real.log T-Real.log P≤(L+|Real.log P|+1)*(1+Real.log T) := by
    have H := mul_le_mul_of_nonneg_left hθ1 hL
    nlinarith only [H,neg_le_abs (Real.log P),mul_nonneg hL hlog,mul_nonneg (abs_nonneg (Real.log P)) hlog]
  have hG := mul_le_mul_of_nonneg_right hsmall (show 0≤T*θ^3 by positivity)
  have hD' := mul_le_mul_of_nonneg_left hD (show 0≤(α-1)*T by positivity)
  have hnon : 0≤(α-1)*δ*T*θ^3 := by positivity
  nlinarith only [hQ,hG,hD',hlarge,hWh,hnon]

set_option maxHeartbeats 1900000 in
/-- The actual finite-terminal right clipping comparison over a fixed
positive tilt interval, with explicit small-tilt and width constraints. -/
theorem R40_right_clip_actual (α K K₀ : ℝ)
    (hα : 1<α) (hK : 0≤K) (hK₀ : 0≤K₀) :
    ∃ E C L : ℝ, 0≤E ∧ 0≤C ∧ 0≤L ∧
    ∀ (a θ μ κ : ℝ) (s : ℕ→ℝ) (N p : ℕ),
      0<N → 9≤p → 0≤a → a≤3 → 0<θ → θ≤1/166 →
      μ=1+Real.exp (-μ) → |a-μ|≤K₀*θ → 0≤actionMean a-a → 0 ≤ s (p+3) →
      |saddleMean a 0-matchedEll a|≤K*θ → E*θ≤1 →
      1/(N:ℝ)≤θ → p+3≤N →
      (16:ℝ)^6≤((p+3:ℕ):ℝ) → (43:ℝ)^2≤((p+3:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ) →
      4≤((p+3:ℕ):ℝ)*θ^2 → 2*R41_millsValueConst≤((p+3:ℕ):ℝ)*θ^2 →
      4*C*θ≤(α-1)*R41_nearCubicFloor →
      4*(L+|Real.log R40_prefactor|+1)*(1+Real.log ((p+3:ℕ):ℝ))≤
        (α-1)*R41_nearCubicFloor*((p+3:ℕ):ℝ)*θ^3 →
      let t := p+3
      let r := (t:ℝ)*saddleMean a θ
      outerRightBarrier N t r≤R43_innerPayoff a (matchedEll a) α κ s N t r := by
  obtain ⟨E,C,hE,hC,hAll⟩ := R40_all_action_logMGF K₀ hK₀
  let L := α*(K+13)^2*(1+2*R41_millsValueConst)
  have hMV : 0≤R41_millsValueConst := by unfold R41_millsValueConst R41_centerConst R41_densityConst; positivity [halfNormalFloor_pos]
  have hL : 0≤L := by unfold L; positivity
  refine ⟨E,C,L,hE,hC,hL,?_⟩
  intro a θ μ κ s N p hN hp ha0 ha hθ hθs hμ hA hb hs hMatch he hAd hNn
    hCut hSkew hErr hWidth hSmall hθC hGate t r
  have hθ1 : θ≤1/12 := by linarith
  have ht : θ<1 := by linarith
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha0]
  have hD := R41_true_poisson_cubic ha0 ha hθ.le hθs hb
  have hδ : 0<R41_nearCubicFloor := by unfold R41_nearCubicFloor; positivity
  have hPhase := R40_right_phase_lower a θ α K s hN hp ha0 ha (by linarith) hK
    hθ hθ1 hNn hs hCut hSkew hErr hWidth hSmall hMatch
  have hAmpl := R40_centered_payoff_prefactor a θ hN hp ha' hθ hθ1 hCut hSkew hErr hWidth hSmall
  have hOpt := R40_optimalMGF_le_reference a θ (exactSaddleCorrection a θ+C*θ^4) ht
    (fun c hc => hAll a c θ μ hμ hc hθ hθ1 he hA)
  have hMix := R40_scalar_clip_margin (T:=((p+3:ℕ):ℝ)) (P:=R40_prefactor)
    (show 1≤((p+3:ℕ):ℝ) by exact_mod_cast (show 1≤p+3 by omega))
    hθ (by linarith) hα hδ hC hL R40_prefactor_pos
    (show R41_nearCubicFloor*θ^3≤exactSaddleCorrection a θ from hD) hPhase hθC hGate
  exact R40_clip_compare_at_tilt a (matchedEll a) α κ θ (exactSaddleCorrection a θ+C*θ^4) s N t r
    (by unfold t; omega) ht hAd rfl hOpt hAmpl hMix

#print axioms R40_right_clip_actual
end StrongMaximalEndpoint
