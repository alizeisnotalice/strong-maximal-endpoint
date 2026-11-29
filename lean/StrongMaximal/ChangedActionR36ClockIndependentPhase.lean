import StrongMaximal.ChangedActionPhaseGlobalEnvelope

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem R36_phase_left_clock_gate (α K : ℝ) (hα : 0 ≤ α) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a ℓ θ r : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0 < N → 0 ≤ a → a ≤ 3 → 0 < θ → 8 ≤ n →
      0 ≤ s (n+16) → s (n+16) ≤ ((n+16:ℕ):ℝ)*θ^2 →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      r ≤ ((n+16:ℕ):ℝ)*saddleMean a 0 →
      |saddleMean a 0-ℓ| ≤ K*θ →
      1+Real.log ((n+16:ℕ):ℝ) ≤ ((n+16:ℕ):ℝ)*θ^2 →
      0 ≤ R41_actualPhase a ℓ α s N (n+16) r ∧
      R41_actualPhase a ℓ α s N (n+16) r ≤ C*((n+16:ℕ):ℝ)*θ^3 := by
  obtain ⟨D,hD,hD'⟩ := R41_poisson_left_source_bound
  let A := 4*R41_densityConst 0
  let c := R41_zeroTiltFloorConst/2
  let B := α*D*(1+K^2)+A
  have hA : 0 ≤ A := by unfold A R41_densityConst; positivity
  have hc : 0 < c := div_pos R41_zeroTiltFloorConst_pos (by norm_num)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B/c,by positivity,?_⟩
  intro a ℓ θ r s N n hN ha0 ha hθ hn hs hsS hCut hSkew hErr hr hd hgate
  let t := n+16
  let T := (t:ℝ)
  let x := T*saddleMean a 0-r
  let V := (referencePayoff a N t r).toReal
  let F := R41_referenceDensity a t r
  let J := R41_poisson a ℓ t r
  have hT : 0 < T := by unfold T t; positivity
  have hsT := Real.sqrt_pos.mpr hT
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by unfold T t; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hgate1 : 1 ≤ T*θ^2 := by linarith
  have hroot : 1 ≤ Real.sqrt T*θ := by
    have e : (Real.sqrt T*θ)^2 = T*θ^2 := by rw [mul_pow,Real.sq_sqrt hT.le]
    have h := Real.le_sqrt (by norm_num : (0:ℝ)≤1) (show 0≤T*θ^2 by positivity)
    have h' := h.mpr (by simpa using hgate1)
    rwa [← e,Real.sqrt_sq (by positivity)] at h'
  have hbridge : T*θ^2/Real.sqrt T ≤ T*θ^3 := by
    apply (div_le_iff₀ hsT).mpr
    have h := mul_le_mul_of_nonneg_left hroot (show 0≤T*θ^2 by positivity)
    nlinarith only [h]
  have hV := R41_true_payoff_below_mean a N (p:=n+13) (by omega)
    (by rwa [abs_of_nonneg ha0]) (by simpa only [show n+13+3=n+16 by omega] using hCut)
    (by simpa only [show n+13+3=n+16 by omega] using hSkew)
    (by simpa only [show n+13+3=n+16 by omega] using hErr)
    (by simpa only [show n+13+3=n+16 by omega] using hr)
  have hfin := (R41_referencePayoff_finite_pos a (1/2) hN t r (by norm_num) (by norm_num)).2
  have hVc : c ≤ V := by
    have h' := ENNReal.toReal_mono hfin (by simpa only [show n+13+3=n+16 by omega] using hV :
      ENNReal.ofReal c ≤ referencePayoff a N t r)
    simpa only [ENNReal.toReal_ofReal hc.le,V] using h'
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hf := R41_referenceDensity_left_gaussian a x n ha0 ha hx hn
  change R41_referenceDensity a t (T*saddleMean a 0-x) ≤ _ at hf
  rw [show T*saddleMean a 0-x=r by unfold x; ring] at hf
  have hF : F ≤ A/Real.sqrt T := by
    refine hf.trans ?_
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)))
  obtain ⟨hJ0,hJ⟩ := hD' a ℓ r n ha0 ha hn hr
  have hd2 : (saddleMean a 0-ℓ)^2 ≤ (K*θ)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    simpa only [sq_abs] using h
  have hJT : J ≤ D*(1+K^2)*(T*θ^2)/Real.sqrt T := by
    refine hJ.trans ?_
    apply div_le_div_of_nonneg_right _ hsT.le
    have H := mul_le_mul_of_nonneg_left hd2 hT.le
    apply le_trans (mul_le_mul_of_nonneg_left (show 1+T*(saddleMean a 0-ℓ)^2+Real.log T ≤
      (1+K^2)*(T*θ^2) by nlinarith only [H,hgate]) hD)
    ring_nf
    exact le_rfl
  have hFT : F ≤ A*(T*θ^2)/Real.sqrt T := by
    exact hF.trans (div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hgate1 hA]) hsT.le)
  have hF0 : 0 ≤ F := (R41_referenceDensity_bounds ha0 t r).1
  have hU : α*J+s t*F ≤ B*(T*θ^2/Real.sqrt T) := by
    have H := add_le_add (mul_le_mul_of_nonneg_left hJT hα)
      (mul_le_mul hsS hF hF0 (by positivity))
    exact H.trans_eq (by unfold B; ring)
  have hU0 : 0 ≤ α*J+s t*F := add_nonneg (mul_nonneg hα hJ0) (mul_nonneg hs hF0)
  change 0 ≤ (α*J+s t*F)/V ∧ (α*J+s t*F)/V ≤ _
  refine ⟨div_nonneg hU0 (hc.le.trans hVc),?_⟩
  calc
    _ ≤ (α*J+s t*F)/c := div_le_div_of_nonneg_left hU0 hc hVc
    _ ≤ (B*(T*θ^2/Real.sqrt T))/c := div_le_div_of_nonneg_right hU hc.le
    _ ≤ (B*(T*θ^3))/c := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbridge hB) hc.le
    _ = _ := by ring

#print axioms R36_phase_left_clock_gate


set_option maxHeartbeats 700000 in
/-- Complete R41 predecessor envelope on both sides of the mean, for
the genuine finite-terminal phase and each physically reachable state. -/
theorem R36_phase_global_clock_gate (α K : ℝ) (hα : 0 ≤ α) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a ℓ θ r : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0 < N → 0 ≤ a → a ≤ 3 → 0 < θ → 2*θ < 1/12 → 8 ≤ n →
      0 ≤ s (n+16) → s (n+16) ≤ ((n+16:ℕ):ℝ)*θ^2 →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      r ≤ ((n+17:ℕ):ℝ)*saddleMean a θ →
      |saddleMean a 0-ℓ| ≤ K*θ →
      1+Real.log ((n+16:ℕ):ℝ) ≤ ((n+16:ℕ):ℝ)*θ^2 →
      5 ≤ ((n+16:ℕ):ℝ)*θ →
      0 ≤ R41_actualPhase a ℓ α s N (n+16) r ∧
      R41_actualPhase a ℓ α s N (n+16) r ≤ C*((n+16:ℕ):ℝ)*θ^3 := by
  obtain ⟨L,hL,hLeft⟩ := R36_phase_left_clock_gate α K hα hK
  obtain ⟨D,hD,hD'⟩ := R41_actualAuxiliaryRatio_jet_bound
  let B := R41_densityConst 0/R41_zeroTiltFloorConst
  let U := α*((K+26)^2+D)+1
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
      have h := add_le_add ((mul_le_mul_of_nonneg_left H' hAP0).trans
        (mul_le_mul_of_nonneg_right hAP N)) (by simpa only [one_mul] using hsS)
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

#print axioms R36_phase_global_clock_gate
end StrongMaximalEndpoint
