import StrongMaximal.ChangedActionBellmanNearRate

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

set_option maxHeartbeats 1300000 in
/-- R41 (16) for the exact finite-terminal barrier and nearby actions. -/
theorem R41_equation16_actual_near (α S K K₀ K₁ : ℝ)
    (hα : 0≤α) (hS : 0≤S) (hK : 0≤K) (hK₀ : 0≤K₀) (hK₁ : 0≤K₁) :
    ∃ G A B C : ℝ, 0≤G ∧ 0≤A ∧ 0≤B ∧ 0≤C ∧
    ∀ (a c ℓ θ μ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → a≤3 → 0≤c → 0<θ → 2*θ<1/12 → 8≤n → n+17≤N →
      Monotone s → 0 ≤ s (n+16) → s (n+16)≤S →
      0≤μ → μ=1+Real.exp (-μ) → |a-μ|≤K₀*θ → |c-a|≤K₁*θ → |saddleMean a 0-ℓ|≤K*θ →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      4*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      G≤((n+16:ℕ):ℝ)*θ^2 → 20≤((n+16:ℕ):ℝ)*θ →
      96*R41_payoffConst*changedActionMomentConst≤((n+16:ℕ):ℝ)*θ →
      (5*A)*θ^2≤1/6 → B*θ^2≤((11/12:ℝ)*(1/4))/2 →
      let t := n+16
      let r := ((n+17:ℕ):ℝ)*saddleMean a θ
      let D := actionP a/8*θ*(1-θ)*(saddleMean a θ-ℓ)^2
      Real.log (((∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c)/
        R41_expPhasePayoff a ℓ α s N (t+1) r).toReal) ≤
      Real.log (actionMGF c θ/actionMGF a θ).toReal-α*D+C*(θ/(t:ℝ)+θ^4) := by
  obtain ⟨G₁,hG₁,C₁,hC₁,hTr⟩ := R41_phase_near_transport α S K K₀ K₁ hα hS hK hK₀ hK₁
  obtain ⟨G₂,A,B,C₂,hG₂,hA,hB,hC₂,hJ⟩ := R41_actualPhase_equation14 α S K hα hS hK
  obtain ⟨B₀,hB₀,hEnv⟩ := R41_phase_global_envelope α S K hα hS hK
  let C₃ := (2*(K₀+K₁+3)+15*changedActionMomentConst)*R41_payoffConst*K₁
  let C₄ := α*(K+13)^2*(1+2*R41_millsValueConst)
  have hMV : 0≤R41_millsValueConst := by
    unfold R41_millsValueConst R41_centerConst R41_densityConst
    positivity [halfNormalFloor_pos]
  have hC₃ : 0≤C₃ := by unfold C₃; positivity [changedActionMomentConst_pos,R41_payoffConst_nonneg]
  have hC₄ : 0≤C₄ := by unfold C₄; positivity
  let G := max (max G₁ G₂) (2*R41_millsValueConst)
  have hG : 0≤G := hG₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨G,A,B,C₁+C₂+C₃+C₄,hG,hA,hB,by positivity,?_⟩
  intro a c ℓ θ μ s N n hN ha0 ha hc hθ hθ2 hn hH hs hs0 hsS hμ hroot hNear hChange hMatch
    hCut hSkew hErr hWidth hg hscale hsize hshort hlong t r D
  let T := (t:ℝ)
  have hT : 0<T := by dsimp [T,t]; positivity
  have hθ1 : θ≤1/12 := by linarith
  have hη : θ<1 := by linarith
  have hT1 : 1≤T := by dsimp [T,t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hz := Real.log_nonneg hT1
  have hg₁ : G₁≤T*θ^2 := ((le_max_left _ _).trans (le_max_left _ _)).trans hg
  have hg₂ : G₂≤T*θ^2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hg
  have hdu : T≤((n+17:ℕ):ℝ) := by dsimp [T,t]; exact_mod_cast (show n+16≤n+17 by omega)
  have hwidth' : 4≤((n+17:ℕ):ℝ)*θ^2 :=
    (show 4≤T*θ^2 by nlinarith only [hWidth,hz]).trans (mul_le_mul_of_nonneg_right hdu (sq_nonneg θ))
  have hcut' : (16:ℝ)^6≤((n+17:ℕ):ℝ) := hCut.trans hdu
  have hskew' : (43:ℝ)^2≤((n+17:ℕ):ℝ) := hSkew.trans hdu
  have herr' : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+17:ℕ):ℝ) :=
    hErr.trans (mul_le_mul_of_nonneg_left hdu (mul_nonneg Real.pi_pos.le halfNormalFloor_pos.le))
  have hsmall' : 2*R41_millsValueConst≤((n+17:ℕ):ℝ)*θ^2 :=
    ((le_max_right _ _).trans hg).trans (mul_le_mul_of_nonneg_right hdu (sq_nonneg θ))
  have hTransport := hTr a c ℓ θ μ s N n hN ha0 ha hc hθ hθ2 hn hs0 hsS hμ hroot hNear hChange hMatch
    hCut hSkew hErr hWidth hg₁ hscale hsize
  have hj := hJ a ℓ c θ s N n hN ha0 ha hc hθ hθ2 hn hs0 hsS hCut hSkew hErr hMatch
    hWidth hg₂ (by linarith) hsize hshort hlong
  have henv (x : ℝ) (hx : x≤r) : 0≤R41_actualPhase a ℓ α s N t x ∧
      R41_actualPhase a ℓ α s N t x≤B₀*T*θ^3 :=
    hEnv a ℓ θ x s N n hN ha0 ha hθ hθ2 hn hs0 hsS hCut hSkew hErr hx hMatch
      (by nlinarith only [hWidth,hz]) (by linarith)
  have hExp := (R41_phase_integrable_under_envelope a ℓ α c θ s hN t r (B₀*T*θ^3) hθ hη hc henv).2
  have e₁ : n+13+3=n+16 := by omega
  have e₂ : n+13+4=n+17 := by omega
  have hp : 9≤n+13 := by omega
  have hRate := R41_bridge_log_near a c θ μ K₀ K₁ hN hp hθ hθ1 ha0 ha hc hμ hroot hK₀ hK₁ hNear hChange
    (by rwa [e₂]) (by rwa [e₂]) (by rwa [e₂]) (by rwa [e₂])
  simp only [e₁,show n+16+1=n+17 by omega] at hRate
  have hSource := R41_actual_source_log_rate a ℓ α θ K s hN hn ha0 ha hα hK hθ hθ1 hH hs
    hcut' hskew' herr' hwidth' hsmall' hMatch
  have H := R41_bellman_log_reduction a ℓ α c θ s hN t r _ (C₂*θ^4) (C₁*(θ/T+θ^4)) _ hθ hη
    hExp hRate hj ((le_abs_self _).trans hTransport) hSource
  refine H.trans ?_
  have p := mul_nonneg hC₂ (div_nonneg hθ.le hT.le)
  have q := mul_nonneg hC₃ (pow_nonneg hθ.le 4)
  have q' := mul_nonneg hC₄ (pow_nonneg hθ.le 4)
  change Real.log (actionMGF c θ/actionMGF a θ).toReal+C₃*θ/T+C₂*θ^4+
    C₁*(θ/T+θ^4)-(α*D-C₄*θ/T)≤
      Real.log (actionMGF c θ/actionMGF a θ).toReal-α*D+(C₁+C₂+C₃+C₄)*(θ/T+θ^4)
  apply sub_nonneg.mp
  convert add_nonneg (add_nonneg p q) q' using 1 <;> ring

#print axioms R41_equation16_actual_near
end StrongMaximalEndpoint
