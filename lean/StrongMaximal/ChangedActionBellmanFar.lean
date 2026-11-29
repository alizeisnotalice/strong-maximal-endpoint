import StrongMaximal.ChangedActionBridgeUniform
import StrongMaximal.ChangedActionPhaseFarTransport
import StrongMaximal.ChangedActionMGFFar

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

set_option maxHeartbeats 1300000 in
/-- Strict actual Bellman inequality uniformly over the unbounded far-action region. -/
theorem R41_actual_far_strict (α S K K₀ : ℝ)
    (hα : 0≤α) (hS : 0≤S) (hK : 0≤K) (hK₀ : 0≤K₀) :
    ∃ G A B E : ℝ, 0≤G ∧ 0≤A ∧ 0≤B ∧ 0≤E ∧
    ∀ (a c ℓ θ μ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → a≤3 → 0≤c → 0<θ → 2*θ<1/12 → 8≤n → n+17≤N →
      Monotone s → 0 ≤ s (n+16) → s (n+16)≤S →
      0≤μ → μ=1+Real.exp (-μ) → |a-μ|≤K₀*θ → K₀*θ≤1 → 1≤ |c-μ| → E*θ≤1 → |saddleMean a 0-ℓ|≤K*θ →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      4*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      G≤((n+16:ℕ):ℝ)*θ^2 → 20≤((n+16:ℕ):ℝ)*θ →
      96*R41_payoffConst*changedActionMomentConst≤((n+16:ℕ):ℝ)*θ →
      (5*A)*θ^2≤1/6 → B*θ^2≤((11/12:ℝ)*(1/4))/2 →
      let t := n+16
      let r := ((n+17:ℕ):ℝ)*saddleMean a θ
      Real.log (((∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c)/
        R41_expPhasePayoff a ℓ α s N (t+1) r).toReal) ≤
      -(5/18*actionP 3/2)*θ := by
  obtain ⟨G₁,U,hG₁,hU,hTr⟩ := R41_phase_uniform_transport α S K hα hS hK
  obtain ⟨G₂,A,B,C₂,hG₂,hA,hB,hC₂,hJ⟩ := R41_actualPhase_equation14 α S K hα hS hK
  obtain ⟨B₀,hB₀,hEnv⟩ := R41_phase_global_envelope α S K hα hS hK
  let q := 5/18*actionP 3
  let C₀ := 48*R41_payoffConst*changedActionMomentConst
  let C := (2*K₀^2)+18+U+C₂
  have hC₀ : 0≤C₀ := by unfold C₀; positivity [R41_payoffConst_nonneg,changedActionMomentConst_pos]
  have hq : 0<q := by unfold q; positivity [actionP_pos 3]
  let G := max (max G₁ G₂) (4*C₀/q)
  let E := 4*C/q
  have hG : 0≤G := hG₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨G,A,B,E,hG,hA,hB,by unfold E C; positivity,?_⟩
  intro a c ℓ θ μ s N n hN ha0 ha hc hθ hθ2 hn hH hs hs0 hsS hμ hroot haμ hKθ hFar hE hMatch
    hCut hSkew hErr hWidth hg hscale hsize hshort hlong t r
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
  have hTransport := hTr a c ℓ θ s N n hN ha0 ha hc hθ hθ2 hn hs0 hsS hMatch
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
  have hRate := R41_bridge_log_uniform a c θ hN hp hθ hθ1 ha0 ha hc
    (by rwa [e₂]) (by rwa [e₂]) (by rwa [e₂]) (by rwa [e₂])
  simp only [e₁,show n+16+1=n+17 by omega] at hRate
  have hSource : 0 ≤ R41_poissonSource a ℓ α s t r/(referencePayoff a N (t+1) r).toReal := by
    apply div_nonneg _ ENNReal.toReal_nonneg
    have H := R41_poissonSource_lower ha0 ℓ α hs (t:=t) (by unfold t; omega) r
    have hd := (R41_referenceDensity_bounds ha0 (t+1) r).1
    exact (show 0 ≤ α*(actionP a/8)*R41_referenceDensity a (t+1) r*(r/(↑(t+1):ℝ)-ℓ)^2 by positivity [actionP_pos a]).trans H
  obtain H := R41_bellman_log_reduction a ℓ α c θ s hN t r _ (C₂*θ^4) _ 0 hθ hη
    hExp hRate hj ((le_abs_self _).trans hTransport) hSource
  refine H.trans ?_
  change Real.log (actionMGF c θ/actionMGF a θ).toReal+C₀/(T*θ)+C₂*θ^4+U*θ^2-0≤_
  have hθ' : θ≤1 := by linarith
  have hM := R41_far_MGF_gap hroot hc hθ.le (by linarith) (haμ.trans hKθ) hFar
  have hx := pow_le_pow_left₀ (abs_nonneg _) haμ 2
  rw [sq_abs,mul_pow] at hx
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0≤2*θ by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hθ' (show 0≤2*K₀^2*θ^2 by positivity)
  have h₃ : C₂*θ^4≤C₂*θ^2 := by
    have hx := pow_le_pow_left₀ hθ.le hθ' 2
    have hy := mul_le_mul_of_nonneg_right hx (show 0≤C₂*θ^2 by positivity)
    nlinarith only [hy]
  have hTilt : C*θ^2≤q*θ/4 := by
    dsimp only [E] at hE
    rw [div_mul_eq_mul_div] at hE
    have hs := (div_le_iff₀ hq).mp hE
    have H := mul_le_mul_of_nonneg_right hs hθ.le
    nlinarith only [H]
  have hTime : C₀/(T*θ)≤q*θ/4 := by
    apply (div_le_iff₀ (mul_pos hT hθ)).mpr
    have hx : 4*C₀/q≤T*θ^2 := (le_max_right _ _).trans hg
    have hh := (div_le_iff₀ hq).mp hx
    nlinarith only [hh]
  unfold C at hTilt
  change _≤ -(q/2)*θ
  change Real.log (actionMGF c θ/actionMGF a θ).toReal ≤ -q*θ+2*θ*(a-μ)^2+18*θ^2 at hM
  nlinarith only [hM,h₁,h₂,h₃,hTilt,hTime]

#print axioms R41_actual_far_strict
end StrongMaximalEndpoint
