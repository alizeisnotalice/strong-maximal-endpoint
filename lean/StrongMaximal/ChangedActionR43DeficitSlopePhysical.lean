import StrongMaximal.ChangedActionR43DeficitSlopeRates

namespace StrongMaximalEndpoint

theorem R43_negative_saddle_variance_ceiling (a q : ℝ)
    (hq : 0≤ q) (ha : |(1+q)*a|≤3) : tiltedVariance a (-q)≤10 := by
  let b := (1+q)*a
  let p := tiltedActionP b 0
  have hb : b^2≤9 := by
    have H := pow_le_pow_left₀ (abs_nonneg b) (show |b|≤3 from ha) 2
    norm_num [sq_abs] at H ⊢
    exact H
  have hp : 0≤ p := tiltedActionP_nonneg b 0
  have hp' : p≤1 := tiltedActionP_le_one b 0
  have hpB : p*(1-p)≤1 := by nlinarith only [hp',sq_nonneg p]
  have hbB := mul_le_mul hb hpB (mul_nonneg hp (sub_nonneg.mpr hp')) (by norm_num : (0:ℝ)≤9)
  have hB : tiltedVariance b 0≤10 := by
    unfold tiltedVariance
    change (1-(0:ℝ))⁻¹^2+b^2*p*(1-p)≤10
    norm_num
    nlinarith only [hbB]
  have hV := R43_signed_tilt_variance_rescale a (-q) (by linarith only [hq])
  rw [sub_neg_eq_add] at hV
  have h := mul_le_mul_of_nonneg_right (show (1:ℝ)≤(1+q)^2 by nlinarith only [hq,sq_nonneg q])
    (tiltedVariance_pos a (-q) (by linarith only [hq])).le
  rw [one_mul,hV] at h
  exact h.trans hB

set_option maxHeartbeats 6300000 in
/-- Uniform physical first slope with explicit tilt, terminal, square-root
and centered curvature losses. The constants do not depend on N or t. -/
theorem R43_actual_contact_deficit_slope_rates :
    ∃ C : ℝ, 0≤ C ∧ ∀ (a μ q : ℝ) (N n : ℕ),
      0< N → 0≤ a → μ=1+Real.exp (-μ) → 0< q → q≤1/12 → |(1+q)*a|≤3 →
      2*(1+q)≤(N:ℝ)*q → (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let τ := Real.sqrt T
      let V := T*tiltedVariance a (-q)
      let r := T*saddleMean a (-q)
      let h := fun x => R43_trueDeficit a N t (r+x)/R41_referenceDensity a t (r+x)
      R43_earlyMillsConst/(T*q^2)≤1/2 →
      0< h 0 ∧ |V*q*deriv h 0/h 0-1|≤
        C*(1/T+q+1/((N:ℝ)*q)+1/(T*q^2)+1/(τ*q)) := by
  let c := min (halfNormalFloor/28) (1/4)
  let K := 10+2* |R41_centerConst 1|+32*R41_densityConst 2+32*R41_densityConst 3
  let U := (|R41_errorConst 0|+|R41_errorConst 2|)/Real.pi
  let M₀ := U/c
  let M₁ := 2*K^3/c^3
  let M₂ := 5*K*(K+K^2/(2*c))/c^2
  let C := 2*(4*M₀+4+R43_earlyMillsConst+M₁+M₂)
  have hc : 0< c := lt_min (by positivity [halfNormalFloor_pos]) (by norm_num)
  have hC₂ : 0≤ R41_densityConst 2 := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hC₃ : 0≤ R41_densityConst 3 := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hK : 0≤ K := by unfold K; positivity
  have hU : 0≤ U := by unfold U; positivity [Real.pi_pos]
  have hMC : 0≤ R43_earlyMillsConst := by unfold R43_earlyMillsConst R41_centerConst R41_densityConst; positivity [halfNormalFloor_pos,Real.pi_pos]
  have h₀ : 0≤ M₀ := by unfold M₀; positivity
  have h₁ : 0≤ M₁ := by unfold M₁; positivity
  have h₂ : 0≤ M₂ := by unfold M₂; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro a μ q N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr t T τ V r h hHalf
  let g := actualCenteredTiltedDensity a (-q) (n+15)
  let d := g 0
  let k := deriv g 0
  let mass := R43_signedLeftMass N q
  let D := (2*(|R41_errorConst 0|+|R41_errorConst 2|)/(2*Real.pi*T*τ))/d
  let J := 2*q+4/((N:ℝ)*q)
  let H := R43_earlyMillsConst/(T*q^2)
  let B₂ := 32*R41_densityConst 2/τ^3
  let B₃ := 32*R41_densityConst 3/τ^4
  let E := (|k|^2/d)*(1/q^2+2/((N:ℝ)*q^3))+
    (B₃+(|k|/d)*(B₂/2))*(2/q^3+6/((N:ℝ)*q^4))
  have hT : 1≤ T := by unfold T t; exact_mod_cast (show 1≤ n+16 by omega)
  have hT₀ : 0< T := by linarith only [hT]
  have hτ : 1≤τ := (Real.le_sqrt (by norm_num) hT₀.le).2 (by simpa only [one_pow] using hT)
  have hτ₀ : 0<τ := by linarith only [hτ]
  have eτ : τ^2=T := Real.sq_sqrt hT₀.le
  have bound := R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr
  have hd : c/τ≤ d := (div_le_div_of_nonneg_right (min_le_left _ _) hτ₀.le).trans bound.2.1
  have hmass : c/q≤ mass := by
    have hM := R43_signedLeftMass_floor hN hq hGate
    have hqD : (1/4:ℝ)/q≤1/(2*q*(1+q)) := by
      rw [show (1:ℝ)/(2*q*(1+q))=(1/(2*(1+q)))/q by field_simp [hq.ne',show 1+q≠0 by positivity] <;> ring]
      apply div_le_div_of_nonneg_right _ hq.le
      exact (le_div_iff₀ (by positivity)).2 (by linarith only [hq'])
    exact ((div_le_div_of_nonneg_right (min_le_right _ _) hq.le).trans hqD).trans hM
  have hk : |k|≤ K/τ^3 := by
    have h := bound.2.2.1
    change |k|≤2*R41_centerConst 1/(T*τ) at h
    rw [← eτ,show τ^2*τ=τ^3 by ring] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    unfold K
    linarith only [le_abs_self (R41_centerConst 1),hC₂,hC₃]
  have hV : 0≤ V := by unfold V; exact mul_nonneg hT₀.le (tiltedVariance_pos a (-q) (by linarith only [hq])).le
  have hV' : V≤ K*τ^2 := by
    rw [eτ]
    unfold V
    rw [mul_comm K]
    apply mul_le_mul_of_nonneg_left _ hT₀.le
    exact (R43_negative_saddle_variance_ceiling a q hq.le hscaled).trans (by unfold K; linarith only [abs_nonneg (R41_centerConst 1),hC₂,hC₃])
  have hB₂ : B₂≤ K/τ^3 := by
    unfold B₂
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold K
    linarith only [abs_nonneg (R41_centerConst 1),hC₃]
  have hB₃ : B₃≤ K/τ^4 := by
    unfold B₃
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold K
    linarith only [abs_nonneg (R41_centerConst 1),hC₂]
  have hE : V*q*E/(d*mass)≤ M₁/T+M₂/(τ*q) := by
    rw [← eτ]
    exact R43_contact_slope_rates_numeric τ q N d k B₂ B₃ V mass c K hτ hq hc hK hGate
      hd hmass hk (by unfold B₂; positivity) hB₂ (by unfold B₃; positivity) hB₃ hV hV'
  have hD : D≤ M₀/T := by
    have he : D=(U/(T*τ))/d := by unfold D U; ring
    rw [he]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0< c/τ) hd).trans_eq ?_
    unfold M₀
    field_simp [hc.ne',hT₀.ne',hτ₀.ne'] <;> ring
  have hJ : 1+J≤4 := by
    unfold J
    have hp : 0<(N:ℝ)*q := by positivity
    have e : 4/((N:ℝ)*q)≤2 := (div_le_iff₀ hp).2 (by linarith only [hGate,hq])
    linarith only [e,hq']
  have hJ₀ : 0≤1+J := by unfold J; positivity
  have hdJ : D*(1+J)≤4*(M₀/T) :=
    (mul_le_mul_of_nonneg_right hD hJ₀).trans (by
      rw [mul_comm 4]
      exact mul_le_mul_of_nonneg_left hJ (by positivity))
  obtain ⟨hh,hSlope⟩ := R43_contact_relative_deficit_slope_normalized a μ q N n hN ha hμ hq hq' hscaled
    hGate hCut hSkew hErr hHalf
  change |V*q*deriv h 0/h 0-1|≤2*(D*(1+J)+J+H+V*q*E/(d*mass)) at hSlope
  refine ⟨hh,hSlope.trans ?_⟩
  have hBound : 2*(D*(1+J)+J+H+V*q*E/(d*mass))≤
      (2*(4*M₀+M₁))*(1/T)+4*q+8*(1/((N:ℝ)*q))+
        (2*R43_earlyMillsConst)*(1/(T*q^2))+2*M₂*(1/(τ*q)) := by
    calc
      _ ≤ 2*(4*(M₀/T)+J+H+(M₁/T+M₂/(τ*q))) := by linarith only [hdJ,hE]
      _ = _ := by unfold J H; ring
  refine hBound.trans ?_
  have hc0 : 2*(4*M₀+M₁)≤ C := by unfold C; linarith only [hMC,h₂]
  have hc1 : (4:ℝ)≤ C := by unfold C; linarith only [h₀,h₁,h₂,hMC]
  have hc2 : (8:ℝ)≤ C := by unfold C; linarith only [h₀,h₁,h₂,hMC]
  have hc3 : 2*R43_earlyMillsConst≤ C := by unfold C; linarith only [h₀,h₁,h₂]
  have hc4 : 2*M₂≤ C := by unfold C; linarith only [h₀,h₁,hMC]
  have h := add_le_add (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hc0 (by positivity : 0≤1/T))
      (mul_le_mul_of_nonneg_right hc1 hq.le))
    (mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤1/((N:ℝ)*q))))
    (mul_le_mul_of_nonneg_right hc3 (by positivity : 0≤1/(T*q^2))))
    (mul_le_mul_of_nonneg_right hc4 (by positivity : 0≤1/(τ*q)))
  exact h.trans_eq (by ring)

#print axioms R43_negative_saddle_variance_ceiling
#print axioms R43_actual_contact_deficit_slope_rates
end StrongMaximalEndpoint
