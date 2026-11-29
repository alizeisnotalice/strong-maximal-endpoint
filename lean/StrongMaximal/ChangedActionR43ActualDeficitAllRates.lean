import StrongMaximal.ChangedActionR43ActualDeficitNormJets

namespace StrongMaximalEndpoint

private theorem R43_scaled_density_relative_jet (C c τ q d z : ℝ) (j : ℕ)
    (hC : 0≤ C) (hc : 0< c) (hτ : 0<τ) (hq : 0< q)
    (hW : 1≤τ*q) (hj : 0< j)
    (hd : c/τ≤ d) (hz : |z|≤ C/τ^(j+1)) :
    |z/(q^j*d)|≤(C/c)/(τ*q) := by
  have hd₀ : 0< d := (by positivity : 0< c/τ).trans_le hd
  rw [abs_div,abs_of_pos (by positivity : 0< q^j*d)]
  calc
    _ ≤ (C/τ^(j+1))/(q^j*d) := div_le_div_of_nonneg_right hz (by positivity)
    _ ≤ (C/τ^(j+1))/(q^j*(c/τ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = (C/c)/(τ*q)^j := by
      rw [pow_succ τ,mul_pow]
      field_simp [hτ.ne',hq.ne',hc.ne',pow_ne_zero j hτ.ne',pow_ne_zero j hq.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by
      simpa only [pow_one] using pow_le_pow_right₀ hW hj)

private theorem R43_relative_h_jet_from_scaling (q W v V z h E : ℝ) (j : ℕ)
    (hq : 0< q) (hW : 0< W) (hv : (1/4:ℝ)≤ v) (hzH : 0< h)
    (eq : V*q^2=v*W^2) (hE : 0≤ E)
    (hBound : |V*q^(2-j)*z/(q^(j-2)*h)|≤ E) (hj : j=1 ∨ j=2 ∨ j=3) :
    |z/(q^j*h)|≤4*E/W^2 := by
  have hV : 0< V := by
    have H : 0< v*W^2 := mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) hv) (by positivity)
    exact pos_of_mul_pos_left (eq.symm ▸ H) (sq_nonneg q)
  have hD : W^2/4≤ V*q^2 := by
    rw [eq]
    have H := mul_le_mul_of_nonneg_right hv (sq_nonneg W)
    linarith only [H]
  have e : z/(q^j*h)=(V*q^(2-j)*z/(q^(j-2)*h))/(V*q^2) := by
    rcases hj with rfl|rfl|rfl <;>
      norm_num [Nat.reduceSub] <;> field_simp [hq.ne',hzH.ne',hV.ne'] <;> ring
  rw [e,abs_div,abs_of_pos (by positivity : 0< V*q^2)]
  refine (div_le_div_of_nonneg_right hBound (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_left hE (by positivity : 0< W^2/4) hD).trans_eq ?_
  field_simp [hW.ne'] <;> ring

set_option maxHeartbeats 6900000 in
/-- The actual normalized affine-deficit jets through order 3 converge to
one on the whole active early-left band when the explicit budgets are small. -/
theorem R43_actual_deficit_all_normalized_rates :
    ∃ C : ℝ, 0≤ C ∧ ∀ (a μ q : ℝ) (N n : ℕ),
      0< N → 0≤ a → μ=1+Real.exp (-μ) → 0< q → q≤1/12 → |(1+q)*a|≤3 →
      2*(1+q)≤(N:ℝ)*q → (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let W := Real.sqrt T*q
      let V := T*tiltedVariance a (-q)
      let r := T*saddleMean a (-q)
      let f := R41_referenceDensity a t
      let A := fun z => R43_trueDeficit a N t (r+z)
      let h := fun z => A z/f (r+z)
      let H := R43_earlyMillsConst/(T*q^2)
      let e := C/W+H+q+1/((N:ℝ)*q)
      1≤ W → H≤1/2 → |V*q*deriv h 0/h 0-1|≤1 → e≤1 →
      ∀ j≤3, |q*iteratedDeriv j A 0/(q^j*f r)-1|≤129*e := by
  obtain ⟨C₁,hC₁,HC⟩ := R43_actual_deficit_higher_rates
  let c := halfNormalFloor/28
  let D := 32*(R41_densityConst 1+R41_densityConst 2+R41_densityConst 3)
  let C := 8+6*C₁+D/c
  have hc : 0< c := by unfold c; positivity [halfNormalFloor_pos]
  have hD₁ (i : ℕ) : 0≤ R41_densityConst i := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hD : 0≤ D := by unfold D; positivity [hD₁ 1,hD₁ 2,hD₁ 3]
  have hC : 0≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro a μ q N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr t T W V r f A h H e hW hHalf hSlope he j hj
  let τ := Real.sqrt T
  let g := actualCenteredTiltedDensity a (-q) (n+15)
  let v := tiltedVariance a (-q)
  have hT : 0< T := by unfold T t; positivity
  have hτ : 0<τ := Real.sqrt_pos.mpr hT
  have hW₀ : 0< W := by linarith only [hW]
  have hH₀ : 0≤ H := by unfold H R43_earlyMillsConst R41_centerConst R41_densityConst; positivity [Real.pi_pos,halfNormalFloor_pos]
  have he₀ : 0≤ e := by unfold e; positivity
  have hh : 0< h 0 := by
    have H := (R43_contact_relative_deficit_mass_floor a μ q N n hN ha hμ hq hq' hscaled hGate
      hCut hSkew hErr hHalf).1
    simpa only [h,A,add_zero] using H
  have ha₀ : |q*h 0-1|≤ e := by
    have H := R43_actual_deficit_normalized_value a μ q N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr
    refine (show |q*h 0-1|≤_ by simpa only [h,A,add_zero] using H).trans ?_
    unfold e
    have hC' : 0≤ C/W := by positivity
    linarith only [hC']
  have hd : c/τ≤ g 0 := (R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr).2.1
  have hg (i : ℕ) (hi₀ : 0< i) (hi : i≤3) : |iteratedDeriv i g 0/(q^i*g 0)|≤ e := by
    have hD' : 32*R41_densityConst i≤ D := by
      interval_cases i <;> unfold D <;> linarith only [hD₁ 1,hD₁ 2,hD₁ 3]
    have h := ((R43_signed_spatial_density_jets a q n hq.le hq' hscaled).2 i (by omega) 0).trans
      (div_le_div_of_nonneg_right hD' (by positivity : 0≤τ^(i+1)))
    have H := R43_scaled_density_relative_jet D c τ q (g 0) (iteratedDeriv i g 0) i hD hc hτ hq hW hi₀ hd h
    refine H.trans ?_
    unfold e C
    have H₁ : 0≤(8+6*C₁)/W := by positivity
    rw [add_div]
    linarith only [H₁,hH₀,hq,show 0≤1/((N:ℝ)*q) by positivity]
  obtain ⟨H₂,H₃⟩ := HC a μ q N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr hHalf hSlope
  have hv : (1/4:ℝ)≤ v := R43_negative_saddle_variance_floor a q hq.le hq'
  have eq : V*q^2=v*W^2 := by
    unfold V W v
    rw [mul_pow,Real.sq_sqrt hT.le]
    ring
  have hU : 1/W+H≤3/2 := by
    have H := (div_le_iff₀ hW₀).2 (show 1≤1*W by simpa only [one_mul] using hW)
    linarith only [H,hHalf]
  have hV (i : ℕ) (hi₀ : 0< i) (hi : i≤3) : |iteratedDeriv i h 0/(q^i*h 0)|≤ e := by
    have hAux : |V*q^(2-i)*iteratedDeriv i h 0/(q^(i-2)*h 0)|≤2+(3/2)*C₁ := by
      interval_cases i
      · simp only [Nat.reduceSub,pow_one,pow_zero,one_mul,iteratedDeriv_one]
        have H : |V*q*deriv h 0/h 0|≤2 := by
          rw [show V*q*deriv h 0/h 0=V*q*deriv h 0/h 0-1+1 by ring]
          exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hSlope])
        exact H.trans (by linarith only [hC₁])
      · simp only [Nat.reduceSub,pow_zero,mul_one,one_mul]
        exact H₂.trans ((mul_le_mul_of_nonneg_left hU hC₁).trans (by linarith))
      · simp only [Nat.reduceSub,pow_zero,pow_one,mul_one]
        have h : C₁*(1/W+H)/W≤(3/2)*C₁ := (div_le_iff₀ hW₀).2 (by
          have h := mul_le_mul_of_nonneg_left hU hC₁
          have h' := mul_le_mul_of_nonneg_left hW (show 0≤(3/2)*C₁ by positivity)
          nlinarith only [h,h'])
        exact H₃.trans (h.trans (by linarith))
    have h := R43_relative_h_jet_from_scaling q W v V (iteratedDeriv i h 0) (h 0)
      (2+(3/2)*C₁) i hq hW₀ hv hh eq (by positivity) hAux (by omega)
    refine h.trans ?_
    have H' : 4*(2+(3/2)*C₁)/W^2≤ C/W := by
      calc
        _ ≤ 4*(2+(3/2)*C₁)/W :=
          div_le_div_of_nonneg_left (by positivity) hW₀ (by nlinarith only [mul_le_mul_of_nonneg_right hW hW₀.le])
        _ ≤ _ := div_le_div_of_nonneg_right (by unfold C; linarith only [show 0≤ D/c by positivity]) hW₀.le
    refine H'.trans ?_
    unfold e
    linarith only [hH₀,hq,show 0≤1/((N:ℝ)*q) by positivity]
  exact R43_actual_deficit_normalized_jets a μ q e N n hN ha hμ hq hq' hscaled hCut hSkew hErr
    he₀ he hh ha₀ hV hg j hj

#print axioms R43_actual_deficit_all_normalized_rates
end StrongMaximalEndpoint
