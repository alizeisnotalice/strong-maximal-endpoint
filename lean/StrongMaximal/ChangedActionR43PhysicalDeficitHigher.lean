import StrongMaximal.ChangedActionR43DeficitHigherRates

namespace StrongMaximalEndpoint

set_option maxHeartbeats 7400000 in
/-- Uniform actual higher derivatives with all scale assumptions exposed.
On the contact band, W=√T q grows at least as T^(1/6). -/
theorem R43_actual_deficit_higher_rates :
    ∃ C : ℝ, 0≤ C ∧ ∀ (a μ q : ℝ) (N n : ℕ),
      0< N → 0≤ a → μ=1+Real.exp (-μ) → 0< q → q≤1/12 → |(1+q)*a|≤3 →
      2*(1+q)≤(N:ℝ)*q → (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let τ := Real.sqrt T
      let V := T*tiltedVariance a (-q)
      let W := τ*q
      let r := T*saddleMean a (-q)
      let f := R41_referenceDensity a t
      let h := fun x => R43_trueDeficit a N t (r+x)/f (r+x)
      let H := R43_earlyMillsConst/(T*q^2)
      H≤1/2 → |V*q*deriv h 0/h 0-1|≤1 →
      |V*iteratedDeriv 2 h 0/h 0|≤ C*(1/W+H) ∧
      |V*iteratedDeriv 3 h 0/(q*h 0)|≤ C*(1/W+H)/W := by
  let c := halfNormalFloor/28
  let K := 2* |R41_centerConst 1|+32*(R41_densityConst 2+R41_densityConst 3+R41_densityConst 4)
  let D := K/c
  let K₂ := 34*D
  let K₃ := D*(42+3*K₂)
  let C := 10*(K₂+K₃)
  have hc : 0< c := by unfold c; positivity [halfNormalFloor_pos]
  have hKi (j : ℕ) : 0≤ R41_densityConst j := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hK : 0≤ K := by unfold K; positivity [hKi 2,hKi 3,hKi 4]
  have hD : 0≤ D := by unfold D; positivity
  have hK₂ : 0≤ K₂ := by unfold K₂; positivity
  have hK₃ : 0≤ K₃ := by unfold K₃; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro a μ q N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr t T τ V W r f h H hHalf h1
  let v := tiltedVariance a (-q)
  let g := actualCenteredTiltedDensity a (-q) (n+15)
  let d := g 0
  let M := R43_signedLeftMass N q
  let L := 1/q^2+2/((N:ℝ)*q^3)
  have hT : 1≤ T := by unfold T t; exact_mod_cast (show 1≤ n+16 by omega)
  have hT₀ : 0< T := by linarith only [hT]
  have hτ : 1≤τ := (Real.le_sqrt (by norm_num) hT₀.le).2 (by simpa only [one_pow] using hT)
  have hτ₀ : 0<τ := by linarith only [hτ]
  have hW : 0< W := mul_pos hτ₀ hq
  have eT : τ^2=T := Real.sq_sqrt hT₀.le
  have hv := R43_negative_saddle_variance_floor a q hq.le hq'
  have hv' := R43_negative_saddle_variance_ceiling a q hq.le hscaled
  have hv₀ : 0< v := (by norm_num : (0:ℝ)<1/4).trans_le hv
  obtain ⟨hh',hqH'⟩ := R43_contact_relative_deficit_mass_floor a μ q N n hN ha hμ hq hq' hscaled
    hGate hCut hSkew hErr hHalf
  have hh : 0<h 0 := by simpa only [h,add_zero] using hh'
  have hqH : (1/8:ℝ)≤q*h 0 := by simpa only [h,add_zero] using hqH'
  have hH₀ : 0≤ H := by unfold H R43_earlyMillsConst R41_densityConst R41_centerConst; positivity [Real.pi_pos,halfNormalFloor_pos]
  have hm₀ : 0< M := (by positivity : 0<1/(2*q*(1+q))).trans_le (R43_signedLeftMass_floor hN hq hGate)
  have hm : M≤2*h 0 := by
    have E : |h 0/M-1|≤ H := by
      unfold h
      rw [add_zero,div_div,mul_comm (f r) M]
      exact R43_earlyMills_physical a μ q n N hN ha hμ hq hq' hscaled hGate hCut hSkew hErr
    have E' : (1/2:ℝ)≤ h 0/M := by linarith only [(abs_le.mp E).1,hHalf]
    have Z := (le_div_iff₀ hm₀).1 E'
    linarith only [Z]
  have hL₀ : 0≤ L := by unfold L; positivity
  have hd : c/τ≤ d := (R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr).2.1
  have hd₀ : 0< d := (by positivity : 0< c/τ).trans_le hd
  have hSlope : |τ*deriv h 0/h 0|≤8/W := by
    have A : |V*q*deriv h 0/h 0|≤2 := by
      rw [show V*q*deriv h 0/h 0=V*q*deriv h 0/h 0-1+1 by ring]
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [h1])
    have e : τ*deriv h 0/h 0=(V*q*deriv h 0/h 0)/(v*W) := by
      unfold V W
      change _=(T*v*q*deriv h 0/h 0)/(v*(τ*q))
      rw [← eT]
      field_simp [hh.ne',hv₀.ne',hτ₀.ne',hq.ne'] <;> ring
    rw [e,abs_div,abs_of_pos (mul_pos hv₀ hW)]
    refine (div_le_div_of_nonneg_right A (by positivity)).trans ?_
    have H := mul_le_mul_of_nonneg_right hv hW.le
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0<(1/4:ℝ)*W) H).trans_eq ?_
    field_simp [hW.ne'] <;> ring
  have gJets := (R43_signed_spatial_density_jets a q n hq.le hq' hscaled).2
  have hKi' (j : ℕ) (hj : j∈({2,3,4}:Finset ℕ)) : 32*R41_densityConst j≤ K := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> unfold K <;> linarith only [abs_nonneg (R41_centerConst 1),hKi 2,hKi 3,hKi 4]
  have hKiDiv (j : ℕ) (hj : j∈({2,3,4}:Finset ℕ)) :
      32*R41_densityConst j/τ^(j+1)≤ K/τ^(j+1) :=
    div_le_div_of_nonneg_right (hKi' j hj) (by positivity)
  have hg₂ : |iteratedDeriv 2 g 0|≤ K/τ^3 :=
    (gJets 2 (by decide) 0).trans (hKiDiv 2 (by decide))
  have hg₃ : |iteratedDeriv 3 g 0|≤ K/τ^4 :=
    (gJets 3 (by decide) 0).trans (hKiDiv 3 (by decide))
  have hg₁ : |deriv g 0|≤ K/τ^3 := by
    have e := (R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr).2.2.1
    change |deriv g 0|≤2*R41_centerConst 1/(T*τ) at e
    rw [← eT,show τ^2*τ=τ^3 by ring] at e
    refine e.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    unfold K
    linarith only [le_abs_self (R41_centerConst 1),hKi 2,hKi 3,hKi 4]
  obtain ⟨h2,h3⟩ := R43_contact_relative_deficit_higher_error a μ q N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr
  change |iteratedDeriv 2 h 0|≤(32*R41_densityConst 3/τ^4*L+H*M* |iteratedDeriv 2 g 0|+
    2* |deriv h 0| * |deriv g 0|)/d at h2
  change |iteratedDeriv 3 h 0|≤(32*R41_densityConst 4/τ^5*L+H*M* |iteratedDeriv 3 g 0|+
    3* |deriv h 0| * |iteratedDeriv 2 g 0|+3* |iteratedDeriv 2 h 0| * |deriv g 0|)/d at h3
  have h2' := h2.trans (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hKiDiv 3 (by decide)) hL₀)
       (mul_le_mul_of_nonneg_left hg₂ (mul_nonneg hH₀ hm₀.le)))
       (mul_le_mul_of_nonneg_left hg₁ (by positivity))) hd₀.le)
  have h3' := h3.trans (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hKiDiv 4 (by decide)) hL₀)
       (mul_le_mul_of_nonneg_left hg₃ (mul_nonneg hH₀ hm₀.le)))
       (mul_le_mul_of_nonneg_left hg₂ (by positivity)))
       (mul_le_mul_of_nonneg_left hg₁ (by positivity))) hd₀.le)
  obtain ⟨H₂,H₃⟩ := R43_contact_higher_rates_numeric τ q N d (h 0) (deriv h 0) (iteratedDeriv 2 h 0)
    (iteratedDeriv 3 h 0) M H c K 8 hτ hq hc hK (by norm_num) hGate hd
    ((div_le_iff₀ hq).2 (by rwa [mul_comm])) hm hH₀ hSlope h2' h3'
  let J := 1/W+H
  have hJ : 0≤ J := by unfold J; positivity
  have hW' : 0≤1/W := by positivity
  have hBudget₂ : D*((16+2*8)/W+2*H)≤K₂*J := by
    rw [show K₂*J=D*(34*J) by unfold K₂; ring]
    apply mul_le_mul_of_nonneg_left _ hD
    unfold J
    simp only [div_eq_mul_inv] at hW' ⊢
    linarith only [hW',hH₀]
  have HB₂ : |τ^2*iteratedDeriv 2 h 0/h 0|≤K₂*J := H₂.trans hBudget₂
  have HB₃ : |τ^3*iteratedDeriv 3 h 0/h 0|≤K₃*J := by
    refine H₃.trans ?_
    rw [show K₃*J=D*((42+3*K₂)*J) by unfold K₃; ring]
    apply mul_le_mul_of_nonneg_left _ hD
    change (16+3*8)/W+2*H+3*(D*((16+2*8)/W+2*H))≤(42+3*K₂)*J
    have HA : (16+3*8)/W+2*H≤42*J := by
      unfold J
      simp only [div_eq_mul_inv] at hW' ⊢
      linarith only [hW',hH₀]
    calc
      _ ≤ 42*J+3*(K₂*J) := add_le_add HA (mul_le_mul_of_nonneg_left hBudget₂ (by norm_num))
      _ = _ := by ring
  have e₂ : V*iteratedDeriv 2 h 0/h 0=v*(τ^2*iteratedDeriv 2 h 0/h 0) := by unfold V v; rw [eT]; ring
  have e₃ : V*iteratedDeriv 3 h 0/(q*h 0)=(v*(τ^3*iteratedDeriv 3 h 0/h 0))/W := by
    unfold V v W
    rw [← eT]
    field_simp [hτ₀.ne',hq.ne',hh.ne'] <;> ring
  constructor
  · rw [e₂,abs_mul,abs_of_pos hv₀]
    exact (mul_le_mul hv' HB₂ (abs_nonneg _) (by norm_num)).trans (by
      rw [← mul_assoc]
      change (10*K₂)*J≤C*J
      apply mul_le_mul_of_nonneg_right _ hJ
      unfold C; linarith only [hK₃])
  · rw [e₃,abs_div,abs_of_pos hW,abs_mul,abs_of_pos hv₀]
    apply div_le_div_of_nonneg_right _ hW.le
    exact (mul_le_mul hv' HB₃ (abs_nonneg _) (by norm_num)).trans (by
      rw [← mul_assoc]
      change (10*K₃)*J≤C*J
      apply mul_le_mul_of_nonneg_right _ hJ
      unfold C; linarith only [hK₂])

#print axioms R43_actual_deficit_higher_rates
end StrongMaximalEndpoint
