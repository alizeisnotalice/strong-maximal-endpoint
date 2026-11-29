import StrongMaximal.ChangedActionBellmanAll

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R41_expPhase_kernel_lt_of_log (a ℓ α c θ : ℝ) (s : ℕ→ℝ) {N : ℕ} (hN : 0<N)
    (t : ℕ) (r : ℝ) (hθ : 0<θ) (ht : θ<1)
    (hE : Integrable (fun z => Real.exp (R41_actualPhase a ℓ α s N t (r-z)))
      (R41_payoffDoob a c N t r))
    (hLog : Real.log (((∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c)/
        R41_expPhasePayoff a ℓ α s N (t+1) r).toReal)<0) :
    (∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c) <
      R41_expPhasePayoff a ℓ α s N (t+1) r := by
  let F := fun z => Real.exp (R41_actualPhase a ℓ α s N t (r-z))
  let J := ∫⁻ z,referencePayoff a N t (r-z) ∂incrementLaw c
  let L := ∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c
  let V := R41_expPhasePayoff a ℓ α s N (t+1) r
  obtain ⟨hJ0,hJ1⟩ := R41_payoff_kernel_finite_pos a c θ hN t r hθ ht
  have he : Measurable (fun z => ENNReal.ofReal (F z)) :=
    (Real.continuous_exp.measurable.comp ((R41_actualPhase_measurable a ℓ α s N t).comp
      (by fun_prop : Measurable (fun z : ℝ => r-z)))).ennreal_ofReal
  have hD := R41_payoffDoob_test a c N t r he
  change (∫⁻ z, ENNReal.ofReal (F z) ∂R41_payoffDoob a c N t r)=L/J at hD
  rw [← ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall fun z => Real.exp_nonneg _)] at hD
  have hL : L ≠ ⊤ := by
    intro H
    rw [H,ENNReal.top_div_of_ne_top hJ1] at hD
    exact ENNReal.ofReal_ne_top hD
  obtain ⟨hv0,hv1⟩ := R41_referencePayoff_finite_pos a θ hN (t+1) r hθ ht
  have hV0 : V≠0 := mul_ne_zero hv0 (weightExp_pos _).ne'
  have hV1 : V≠⊤ := ENNReal.mul_ne_top hv1 ENNReal.ofReal_ne_top
  have hR1 : L/V≠⊤ := ENNReal.div_ne_top hL hV0
  change Real.log (L/V).toReal <0 at hLog
  have hP : 0<(L/V).toReal := by
    by_contra! h
    have e : (L/V).toReal=0 := le_antisymm h ENNReal.toReal_nonneg
    rw [e,Real.log_zero] at hLog
    exact (lt_irrefl 0) hLog
  have hR : (L/V).toReal<1 := (Real.log_neg_iff hP).1 hLog
  have hRatio : L/V<1 := (ENNReal.toReal_lt_toReal hR1 ENNReal.one_ne_top).mp (by simpa using hR)
  have H := (ENNReal.div_lt_iff (Or.inl hV0) (Or.inl hV1)).mp hRatio
  simpa only [one_mul] using H

set_option maxHeartbeats 2500000 in
/-- R41's exact one-step inequality at every admissible matched right-band state. -/
theorem R41_actual_all_actions_bellman (α S K K₀ : ℝ)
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
      (∫⁻ z,R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c) <
        R41_expPhasePayoff a ℓ α s N (t+1) r := by
  obtain ⟨G,A,B,E,hG,hA,hB,hE,hStep⟩ := R41_actual_all_actions_log α S K K₀ hα hS hK hK₀
  obtain ⟨B₀,hB₀,hEnv⟩ := R41_phase_global_envelope α S K (by linarith) hS hK
  refine ⟨G,A,B,E,hG,hA,hB,hE,?_⟩
  intro a c ℓ θ μ s N n hN ha0 ha3 hc0 hθ hθ2 hn hNn h166 hℓ hb hE
    hs hs0 hsS hm hμ hax hMatch hCut hSkew hErr hWidth hGate hT hSize hShort hLong t r
  let T := (t:ℝ)
  have hη : θ<1 := by linarith
  have hT1 : 1≤T := by dsimp [T,t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hz := Real.log_nonneg hT1
  have henv (x : ℝ) (hx : x≤r) : 0≤R41_actualPhase a ℓ α s N t x ∧
      R41_actualPhase a ℓ α s N t x≤B₀*T*θ^3 :=
    hEnv a ℓ θ x s N n hN ha0 ha3 hθ hθ2 hn hs0 hsS hCut hSkew hErr hx hMatch
      (by nlinarith only [hWidth,hz]) (by linarith)
  have hExp := (R41_phase_integrable_under_envelope a ℓ α c θ s hN t r (B₀*T*θ^3) hθ hη hc0 henv).2
  exact R41_expPhase_kernel_lt_of_log a ℓ α c θ s hN t r hθ hη hExp
    (hStep a c ℓ θ μ s N n hN ha0 ha3 hc0 hθ hθ2 hn hNn h166 hℓ hb hE
      hs hs0 hsS hm hμ hax hMatch hCut hSkew hErr hWidth hGate hT hSize hShort hLong)

#print axioms R41_expPhase_kernel_lt_of_log
#print axioms R41_actual_all_actions_bellman
end StrongMaximalEndpoint
