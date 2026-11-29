import StrongMaximal.ChangedActionR43AllLeftPotentialEnvelope

namespace StrongMaximalEndpoint

private theorem R43_left_density_power_succ (a q : ℝ) (n : ℕ)
    (hq : 0<q) (hq' : q ≤ 1/12) (hscaled : |(1+q)*a| ≤ 3)
    (hLog : 32*Real.log (((n+16:ℕ):ℝ)) ≤ ((n+16:ℕ):ℝ)*q^2) :
    let t := n+16
    let f := R41_referenceDensity a (t+1) (((t+1:ℕ):ℝ)*saddleMean a (-q))
    |f| ≤ (32*R41_densityConst 0)/((t:ℝ)^8) := by
  intro t f
  let T := (t:ℝ)
  let T' := ((t+1:ℕ):ℝ)
  have hT : 1 ≤ T := by unfold T t; exact_mod_cast (show 1 ≤ n+16 by omega)
  have hT₀ : 0<T := by linarith only [hT]
  have hT' : T ≤ T' := by unfold T T'; exact_mod_cast (show t ≤ t+1 by omega)
  have hTp : 1 ≤ T' := hT.trans hT'
  have eT : n+1+16=t+1 := by unfold t; omega
  have h := R43_actual_current_density_gaussian a q (n+1) hq hq' hscaled
  simp only [eT] at h
  change |f| ≤ 32*R41_densityConst 0/Real.sqrt T'*Real.exp (-T'*q^2/4) at h
  have hC : 0 ≤ 32*R41_densityConst 0 := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hS : 1 ≤ Real.sqrt T' := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hTp
  have hdiv : 32*R41_densityConst 0/Real.sqrt T' ≤ 32*R41_densityConst 0 := by
    apply (div_le_iff₀ (show 0<Real.sqrt T' by positivity)).2
    exact le_mul_of_one_le_right hC hS
  have hexp : Real.exp (-T'*q^2/4) ≤ Real.exp (-T*q^2/4) := by
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hT' (sq_nonneg q)
    linarith only [H]
  refine h.trans ?_
  have H := mul_le_mul hdiv (hexp.trans (R43_early_gaussian_to_power T q hT hLog))
    (Real.exp_nonneg _) hC
  simpa only [mul_one_div] using H

private theorem R43_left_predecessor_payoff_floor (a q z : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (ha' : a ≤ 3) (hN : 0<N) (hq : 0<q) (hq' : q ≤ 1/12) (hz : 0 ≤ z)
    (hCut : (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ))
    (hStep : 10 ≤ ((n+16:ℕ):ℝ)*q) :
    let t := n+16
    let R := ((t+1:ℕ):ℝ)*saddleMean a (-q)
    R41_zeroTiltFloorConst/2 ≤ (referencePayoff a N t (R-z)).toReal := by
  intro t R
  let T := (t:ℝ)
  let y := saddleMean a (-q)
  have hy : y ≤ 5 := (le_abs_self _).trans (R36_signed_saddle_abs_le_five a (-q) ha ha' (by linarith only [hq]))
  have hT : 0 ≤ T := by unfold T; positivity
  have hMean := R36_signed_mean_window_lower a (-q) 0 (by linarith only [hq'])
    (by norm_num) (by linarith only [hq])
  have H := mul_le_mul_of_nonneg_left hMean hT
  have er : R=T*y+y := by unfold R T y; push_cast; ring
  have hr : R-z ≤ T*saddleMean a 0 := by
    change 10 ≤ T*q at hStep
    change T*((0-(-q))/2) ≤ T*(saddleMean a 0-y) at H
    rw [er]
    linarith only [H,hStep,hy,hz]
  have et : n+13+3=t := by unfold t; omega
  have h := R36_left_of_mean_reference_floor a N (p:=n+13) (by omega) hN
    (by simpa only [abs_of_nonneg ha] using ha') (R-z) (by simpa only [et] using hr)
    (by simpa only [et] using hCut) (by simpa only [et] using hSkew) (by simpa only [et] using hErr)
  simpa only [et] using h

set_option maxHeartbeats 10500000 in
/-- A genuine uniform `E = v exp(U/v) - v - U` value envelope for all
left predecessors. No derivative of E or bound on c-dependent actions is assumed. -/
theorem R43_all_left_predecessor_remainder_bound (P₀ D S : ℝ)
    (hP₀ : 0 ≤ P₀) (hD : 0 ≤ D) (hS : 0 ≤ S) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (a μ q z ℓ α : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0 ≤ a → μ=1+Real.exp (-μ) → 0<N → 0<n → 0<q → q ≤ 1/12 → 0 ≤ z →
      1 ≤ (N:ℝ)*q → |(1+q)*a| ≤ 3 →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let y := saddleMean a (-q)
      let R := ((t+1:ℕ):ℝ)*y
      let f := R41_referenceDensity a (t+1) R
      let P := α*(actionP a/8)
      let E := R43_earlyRemainder a ℓ α s N t (R-z)
      0 ≤ P → P ≤ P₀ → 0 ≤ s t → s t ≤ S → |y-ℓ| ≤ D →
      1 ≤ T*q^2 → 10 ≤ T*q → 32*Real.log T ≤ T*q^2 →
      B/T^7 ≤ R41_zeroTiltFloorConst/2 →
      0 ≤ E ∧ E ≤ (C/T^5)*f*q^2 := by
  obtain ⟨K,hK,HK⟩ := R43_all_left_predecessor_potential_envelope P₀ D S hP₀ hD hS
  let c := R41_zeroTiltFloorConst/2
  let F₀ := 32*R41_densityConst 0
  let B := 4*K*F₀
  let C := (Real.exp 1/(2*c))*(4*K)^2*F₀
  have hc : 0<c := by unfold c; positivity [R41_zeroTiltFloorConst_pos]
  have hF₀ : 0 ≤ F₀ := by unfold F₀ R41_densityConst; positivity [Real.pi_pos]
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,B,hC,hB,?_⟩
  intro a μ q z ℓ α N n s ha hμ hN hn hq hq' hz hGate hscaled hCut hSkew hErr
    t T y R f P E hP hP' hs hs' hPhase hScale hStep hLog hBig
  let v := (referencePayoff a N t (R-z)).toReal
  let U := R41_poissonPotential a ℓ α s t (R-z)
  have hT₀ : 0<T := by unfold T t; positivity
  have ha' : a ≤ 3 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (1+q)*a)] at hscaled
    nlinarith only [hscaled,mul_nonneg hq.le ha]
  have hv : c ≤ v := R43_left_predecessor_payoff_floor a q z N n ha ha' hN hq hq' hz
    hCut hSkew hErr hStep
  have hF : f ≤ F₀/T^8 := (le_abs_self f).trans (R43_left_density_power_succ a q n hq hq' hscaled hLog)
  have hf : 0 ≤ f := (R41_referenceDensity_bounds ha (t+1) R).1
  have H := HK a μ q z ℓ α N n s ha hμ hN hn hq hq' hz hGate hscaled hCut hSkew hErr
    hP hP' hs hs' hPhase hScale
  have hU : 0 ≤ U := H.1
  have hU' : U ≤ 4*K*T*f := H.2.2
  have cap : 4*K*T*f ≤ c := by
    refine (mul_le_mul_of_nonneg_left hF (show 0 ≤ 4*K*T by positivity)).trans ?_
    have e : (4*K*T)*(F₀/T^8)=B/T^7 := by unfold B; field_simp [hT₀.ne'] <;> ring
    rw [e]
    exact hBig
  obtain ⟨hE,hE'⟩ := R43_exp_remainder_of_uniform_potential hc hv hU hU' cap
  have e : E=v*Real.exp (U/v)-v-U := by
    unfold E R43_earlyRemainder R36_correctedReal R41_actualPhase
    rfl
  rw [e]
  refine ⟨hE,hE'.trans ?_⟩
  have H₁ := mul_le_mul_of_nonneg_left hF (show 0 ≤ f by positivity)
  have hX : (Real.exp 1/(2*c))*(4*K*T*f)^2 ≤ (C/T^6)*f := by
    have M := mul_le_mul_of_nonneg_left H₁
      (show 0 ≤ (Real.exp 1/(2*c))*(4*K*T)^2 by positivity)
    refine le_of_eq (by ring) |>.trans (M.trans_eq ?_)
    unfold C
    field_simp [hT₀.ne'] <;> ring
  have hY : 1/T ≤ q^2 := (div_le_iff₀ hT₀).2 (by simpa only [mul_comm] using hScale)
  have J := mul_le_mul_of_nonneg_left hY (show 0 ≤ (C/T^5)*f by positivity)
  have e' : (C/T^5)*f*(1/T)=(C/T^6)*f := by field_simp [hT₀.ne'] <;> ring
  rw [e'] at J
  exact hX.trans J

#print axioms R43_all_left_predecessor_remainder_bound
end StrongMaximalEndpoint
