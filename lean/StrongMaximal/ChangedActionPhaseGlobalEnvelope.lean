import StrongMaximal.ChangedActionPhaseSaddle

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- Complete R41 predecessor envelope on both sides of the mean, for
the genuine finite-terminal phase and each physically reachable state. -/
theorem R41_phase_global_envelope (α S K : ℝ) (hα : 0 ≤ α) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a ℓ θ r : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0 < N → 0 ≤ a → a ≤ 3 → 0 < θ → 2*θ < 1/12 → 8 ≤ n →
      0 ≤ s (n+16) → s (n+16) ≤ S →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      r ≤ ((n+17:ℕ):ℝ)*saddleMean a θ →
      |saddleMean a 0-ℓ| ≤ K*θ →
      1+Real.log ((n+16:ℕ):ℝ) ≤ ((n+16:ℕ):ℝ)*θ^2 →
      5 ≤ ((n+16:ℕ):ℝ)*θ →
      0 ≤ R41_actualPhase a ℓ α s N (n+16) r ∧
      R41_actualPhase a ℓ α s N (n+16) r ≤ C*((n+16:ℕ):ℝ)*θ^3 := by
  obtain ⟨L,hL,hLeft⟩ := R41_phase_left_envelope α S K hα hS hK
  obtain ⟨D,hD,hD'⟩ := R41_actualAuxiliaryRatio_jet_bound
  let B := R41_densityConst 0/R41_zeroTiltFloorConst
  let U := α*((K+26)^2+D)+S
  have hB : 0 ≤ B := by unfold B R41_densityConst; positivity [R41_zeroTiltFloorConst_pos]
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨L+4*B*U,by positivity,?_⟩
  intro a ℓ θ r s N n hN ha0 ha hθ hθ2 hn hs hsS hCut hSkew hErr hr hd hgate hsc
  let t := n+16
  let T := (t:ℝ)
  let m := saddleMean a 0
  have hT : 0 < T := by unfold T t; positivity
  have hsT := Real.sqrt_pos.mpr hT
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by unfold T t; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
  by_cases hrL : r ≤ T*m
  · obtain ⟨h0,h1⟩ := hLeft a ℓ θ r s N n hN ha0 ha hθ hn hs hsS hCut hSkew hErr hrL hd hgate
    exact ⟨h0,h1.trans (by gcongr; linarith only [mul_nonneg (show 0≤4*B by positivity) hU])⟩
  · obtain ⟨η,hη,hη2,e⟩ := R41_predecessor_right_saddle a θ r n ha0 ha hθ hθ2 hsc (lt_of_not_ge hrL) hr
    let y := saddleMean a η
    let f := R41_referenceDensity a t r
    let V := (referencePayoff a N t r).toReal
    let H := R36_harmonic t-1
    let P := actionP a/8
    let Q := R41_actualAuxiliaryRatio a n η
    have hη' : η < 1/12 := hη2.trans_lt hθ2
    have hη1 : η < 1 := by linarith
    have hA : |a| ≤ 3 := by rwa [abs_of_nonneg ha0]
    have hTη : 1 ≤ T*θ^2 := by linarith
    have hroot : 1 ≤ Real.sqrt T*θ := by
      have E : (Real.sqrt T*θ)^2=T*θ^2 := by rw [mul_pow,Real.sq_sqrt hT.le]
      have E' := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (show 0 ≤ T*θ^2 by positivity)).mpr (by simpa using hTη)
      rwa [← E, Real.sqrt_sq (by positivity)] at E'
    have hm := R41_saddleMean_window a 0 η hA le_rfl hη.le hη'.le
    have hdY : |y-ℓ| ≤ (K+26)*θ := by
      rw [show y-ℓ = y-m+(m-ℓ) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show 0≤y-m by dsimp [y,m]; linarith only [hm.1,hη])]
      dsimp [y,m] at *
      have H := hm.2
      nlinarith only [H,hd,hη2]
    have hdY2 : (y-ℓ)^2 ≤ ((K+26)*θ)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdY 2
    have hQ := (hD' a η n 0 ha0 hA hη hη' (by omega) (by decide) hCut hSkew hErr).2
    rw [iteratedDeriv_zero] at hQ
    obtain ⟨hH0,hH⟩ := R41_R36_harmonic_bounds t (by unfold t; omega)
    have hP : 0 ≤ P := by unfold P; exact div_nonneg (actionP_pos a).le (by norm_num)
    have hP1 : P ≤ 1 := by unfold P; linarith [actionP_le_one a]
    have hθr : 2/Real.sqrt T ≤ 2*θ := by
      apply (div_le_iff₀ hsT).mpr
      nlinarith only [hroot]
    have hρ : f/V ≤ 4*B*θ := by
      have h := R41_true_density_payoff_closed_tilt a η (p:=n+13) hN (by omega) hA hη.le hη'.le
        (by simpa only [show n+13+3=n+16 by omega] using hCut)
        (by simpa only [show n+13+3=n+16 by omega] using hSkew)
        (by simpa only [show n+13+3=n+16 by omega] using hErr)
      simp only [show n+13+3=n+16 by omega] at h
      unfold f V
      rw [e]
      refine h.trans ?_
      change B*(η+2/Real.sqrt T) ≤ 4*B*θ
      exact (mul_le_mul_of_nonneg_left (add_le_add hη2 hθr) hB).trans_eq (by ring)
    have hρ0 : 0 ≤ f/V := div_nonneg (R41_referenceDensity_bounds ha0 t r).1 ENNReal.toReal_nonneg
    have hLog : Real.log T ≤ T*θ^2 := by linarith
    have hBracket : α*P*(T*(y-ℓ)^2+Q*H)+s t ≤ U*(T*θ^2) := by
      have A := mul_le_mul_of_nonneg_left hdY2 hT.le
      have B := (mul_le_mul_of_nonneg_right ((le_abs_self Q).trans hQ) hH0).trans
        ((mul_le_mul_of_nonneg_left hH hD).trans (mul_le_mul_of_nonneg_left hLog hD))
      have H' : T*(y-ℓ)^2+Q*H ≤ ((K+26)^2+D)*(T*θ^2) := by nlinarith only [A,B]
      have N : 0 ≤ ((K+26)^2+D)*(T*θ^2) := by positivity
      have hAP := mul_le_mul_of_nonneg_left hP1 hα
      have hAP0 : 0 ≤ α*P := mul_nonneg hα hP
      have hS' := mul_le_mul_of_nonneg_left hTη hS
      have h := add_le_add ((mul_le_mul_of_nonneg_left H' hAP0).trans
        (mul_le_mul_of_nonneg_right hAP N)) (hsS.trans (by simpa using hS'))
      exact h.trans_eq (by unfold U; ring)
    have eP : R41_actualPhase a ℓ α s N t r = (f/V)*(α*P*(T*(y-ℓ)^2+Q*H)+s t) := by
      unfold f V
      rw [e]
      exact R41_actualPhase_at_saddle a ℓ α η s N n ha0 hη1
    have hJ0 := (R41_poisson_bounds ha0 ℓ t r).1
    have hP0 : 0 ≤ R41_actualPhase a ℓ α s N t r := by
      unfold R41_actualPhase R41_poissonPotential
      exact div_nonneg (add_nonneg (mul_nonneg hα hJ0)
        (mul_nonneg hs (R41_referenceDensity_bounds ha0 t r).1)) ENNReal.toReal_nonneg
    refine ⟨hP0,?_⟩
    rw [eP]
    calc
      _ ≤ (f/V)*(U*(T*θ^2)) := mul_le_mul_of_nonneg_left hBracket hρ0
      _ ≤ (4*B*θ)*(U*(T*θ^2)) := mul_le_mul_of_nonneg_right hρ (by positivity)
      _ = (4*B*U)*T*θ^3 := by ring
      _ ≤ _ := by
        change (4*B*U)*T*θ^3 ≤ (L+4*B*U)*T*θ^3
        gcongr
        linarith

#print axioms R41_phase_global_envelope
end StrongMaximalEndpoint
