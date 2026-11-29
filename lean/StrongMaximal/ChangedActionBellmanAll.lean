import StrongMaximal.ChangedActionBellmanNearStrict
import StrongMaximal.ChangedActionMiddleStrict
import StrongMaximal.ChangedActionBellmanFar

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 3500000 in
/-- The genuine finite-horizon Bellman barrier is strict at a matched
state, simultaneously for every nonnegative competing action. -/
theorem R41_actual_all_actions_log (α S K K₀ : ℝ)
    (hα : 1<α) (hS : 0≤S) (hK : 0≤K) (hK₀ : 0≤K₀) :
    ∃ G A B E : ℝ, 0≤G ∧ 0≤A ∧ 0≤B ∧ 0≤E ∧
    ∀ (a c ℓ θ μ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → a≤3 → 0≤c → 0<θ → 2*θ<1/12 → 8≤n → n+17≤N → θ≤1/166 →
      ℓ=matchedEll a → 0≤actionMean a-a → E*θ≤1 →
      Monotone s → 0 ≤ s (n+16) → s (n+16)≤S →
      0≤μ → μ=1+Real.exp (-μ) → |a-μ|≤K₀*θ → |saddleMean a 0-ℓ|≤K*θ →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      4*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      G≤((n+16:ℕ):ℝ)*θ^2 → 20≤((n+16:ℕ):ℝ)*θ →
      96*R41_payoffConst*changedActionMomentConst≤((n+16:ℕ):ℝ)*θ →
      (5*A)*θ^2≤1/6 → B*θ^2≤((11/12:ℝ)*(1/4))/2 →
      let t := n+16
      let r := ((n+17:ℕ):ℝ)*saddleMean a θ
      Real.log (((∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c)/
        R41_expPhasePayoff a ℓ α s N (t+1) r).toReal) < 0 := by
  have hα0 : 0≤α := by linarith
  obtain ⟨Gm,Am,Bm,Q,hGm,hAm,hBm,hQ,hMiddle⟩ :=
    R41_actual_middle_strict α S K K₀ hα0 hS hK hK₀
  have hQ0 : 0≤Q := by linarith
  let K₁ := Q+K₀
  have hK₁ : 0≤K₁ := by unfold K₁; positivity
  obtain ⟨Gn,An,Bn,En,hGn,hAn,hBn,hEn,hNear⟩ :=
    R41_actual_near_strict α S K K₀ K₁ hα hS hK hK₀ hK₁
  obtain ⟨Gf,Af,Bf,Ef,hGf,hAf,hBf,hEf,hFar⟩ :=
    R41_actual_far_strict α S K K₀ hα0 hS hK hK₀
  let G := Gn+Gm+Gf
  let A := An+Am+Af
  let B := Bn+Bm+Bf
  let E := En+Ef+K₀+K₁
  refine ⟨G,A,B,E,by unfold G; positivity,by unfold A; positivity,
    by unfold B; positivity,by unfold E; positivity,?_⟩
  intro a c ℓ θ μ s N n hN ha0 ha3 hc0 hθ hθ2 hn hNn h166 hℓ hb hE
    hs hs0 hsS hm hμ hax hMatch hCut hSkew hErr hWidth hGate hT hSize hShort hLong t r
  have g (X : ℝ) (h : X≤G) : X≤((n+16:ℕ):ℝ)*θ^2 := h.trans hGate
  have aa (X : ℝ) (h : X≤A) : 5*X*θ^2≤1/6 := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (show (0:ℝ)≤5 by norm_num)) (sq_nonneg θ)
    exact H.trans hShort
  have bb (X : ℝ) (h : X≤B) : X*θ^2≤((11/12:ℝ)*(1/4))/2 :=
    (mul_le_mul_of_nonneg_right h (sq_nonneg θ)).trans hLong
  have ee (X : ℝ) (h : X≤E) : X*θ≤1 := (mul_le_mul_of_nonneg_right h hθ.le).trans hE
  by_cases hD : |c-μ|≤Q*θ
  · have hca : |c-a|≤K₁*θ := by
      rw [show c-a=(c-μ)-(a-μ) by ring]
      exact (abs_sub _ _).trans (by unfold K₁; linarith only [hD,hax])
    have H := hNear a c ℓ θ μ s N n hN ha0 ha3 hc0 hθ hθ2 hn hNn h166 hℓ hb
      (ee (K₀+K₁) (by unfold E; linarith)) (ee En (by unfold E; linarith))
      hs hs0 hsS hm hμ hax hca hMatch hCut hSkew hErr hWidth
      (g Gn (by unfold G; linarith)) hT hSize (aa An (by unfold A; linarith))
      (bb Bn (by unfold B; linarith))
    have e : -((α-1)*R41_nearCubicFloor/2)*θ^3 = -(((α-1)*R41_nearCubicFloor/2)*θ^3) := by ring
    rw [e] at H
    refine H.trans_lt (neg_lt_zero.mpr ?_)
    have δpos : 0<R41_nearCubicFloor := by unfold R41_nearCubicFloor; positivity
    positivity
  · by_cases hd : |c-μ|≤1
    · have H := hMiddle a c ℓ θ μ s N n hN ha0 ha3 hc0 hθ hθ2 hn hNn
        hs hs0 hsS hm hμ hax (le_of_not_ge hD) hd hMatch hCut hSkew hErr hWidth
        (g Gm (by unfold G; linarith)) hT hSize (aa Am (by unfold A; linarith))
        (bb Bm (by unfold B; linarith))
      have hD' : 0< |c-μ| := (mul_pos (by linarith : 0<Q) hθ).trans (lt_of_not_ge hD)
      have e : -(5/18*actionP 3/4)*θ*|c-μ|^2 = -((5/18*actionP 3/4)*θ*|c-μ|^2) := by ring
      rw [e] at H
      exact H.trans_lt (neg_lt_zero.mpr (by positivity [actionP_pos 3]))
    · have H := hFar a c ℓ θ μ s N n hN ha0 ha3 hc0 hθ hθ2 hn hNn
        hs hs0 hsS hm hμ hax (ee K₀ (by unfold E; linarith)) (le_of_not_ge hd)
        (ee Ef (by unfold E; linarith)) hMatch hCut hSkew hErr hWidth
        (g Gf (by unfold G; linarith)) hT hSize (aa Af (by unfold A; linarith))
        (bb Bf (by unfold B; linarith))
      have e : -(5/18*actionP 3/2)*θ = -((5/18*actionP 3/2)*θ) := by ring
      rw [e] at H
      exact H.trans_lt (neg_lt_zero.mpr (by positivity [actionP_pos 3]))

#print axioms R41_actual_all_actions_log
end StrongMaximalEndpoint
