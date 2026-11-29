import StrongMaximal.ChangedActionR36PhysicalTubeScale
import StrongMaximal.ChangedActionR36MatchedReferenceLead

namespace StrongMaximalEndpoint

set_option maxHeartbeats 3500000 in
/-- The small signed predecessor reference jets have the improved cancellation
orders ρ/τ and ρ²/τ rather than the pointwise payoff-bound orders. -/
theorem R36_predecessor_reference_tube_shapes (a η ρ : ℝ) (n N : ℕ)
    (hη : |η|≤1/12) (hηρ : |η|≤ρ) (hρ₁ : ρ≤1) (htN : n+16≤N)
    (hτρ : 1≤Real.sqrt ((n+16:ℕ):ℝ)*ρ) :
    let τ := Real.sqrt ((n+16:ℕ):ℝ)
    let C := 8321*(6*R41_densityConst 0+5*(2*R41_centerConst 1+2*R41_densityConst 2)+16*R41_densityConst 2)
    R36_predecessorCurvatureSize a η N n≤C*ρ/τ ∧
      R36_predecessorThirdSize a η N n≤C*ρ^2/τ := by
  intro τ C
  let T := ((n+16:ℕ):ℝ)
  let S := tiltedStandardDeviation ((1-η)*a) 0 (n+16)
  let q := 1-η
  let H := 2*R41_centerConst 1+2*R41_densityConst 2
  let F := R41_densityConst 0
  let G := R41_densityConst 2
  have hT : 0<T := by unfold T; positivity
  have hτ : 0<τ := Real.sqrt_pos.mpr hT
  have hτ₂ : τ^2=T := Real.sq_sqrt hT.le
  have hτS : τ≤S := R36_tube_standardDeviation_zero_lower _ _
  have hN : 0<(N:ℝ) := by
    have h : T≤(N:ℝ) := by unfold T; exact_mod_cast htN
    exact hT.trans_le h
  have hq : 0<q := by unfold q; have h := (abs_le.mp hη).2; linarith only [h]
  have hq' : q≤2 := by unfold q; have h := (abs_le.mp hη).1; linarith only [h]
  have hqi : 1/q≤2 := by
    apply (div_le_iff₀ hq).2
    unfold q
    have h := (abs_le.mp hη).2
    linarith only [h]
  have hq2 : 1/q^2≤4 := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1/q) hqi 2
    rw [div_pow,one_pow] at h
    norm_num at h
    rwa [one_div]
  have hq3 : 1/q^3≤8 := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1/q) hqi 3
    rw [div_pow,one_pow] at h
    norm_num at h
    rwa [one_div]
  have hH : 0≤H := by unfold H R41_centerConst R41_densityConst; positivity [Real.pi_pos]
  have hF : 0≤F := by unfold F R41_densityConst; positivity [Real.pi_pos]
  have hG : 0≤G := by unfold G R41_densityConst; positivity [Real.pi_pos]
  have hρ : 0≤ρ := (abs_nonneg η).trans hηρ
  have hsmall : ρ^2≤ρ := by nlinarith only [mul_le_mul_of_nonneg_right hρ₁ hρ]
  -- The useful rate assumes the natural tube is at least one standard error.
  show R36_predecessorCurvatureSize a η N n ≤ C*ρ/τ ∧ R36_predecessorThirdSize a η N n ≤ C*ρ^2/τ
  have hτρ₂ : 1≤T*ρ^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ 2
    change (1:ℝ)^2≤(τ*ρ)^2 at h
    rwa [one_pow,mul_pow,hτ₂] at h
  have hTinv : 1/T≤ρ^2 := (div_le_iff₀ hT).2 (by nlinarith only [hτρ₂])
  have hNinv : 1/(N:ℝ)≤ρ^2 :=
    (div_le_div_of_nonneg_left zero_le_one hT (by unfold T; exact_mod_cast htN)).trans hTinv
  have hF₁ : q*(F/S)≤2*F/τ := by
    refine (mul_le_mul hq' (div_le_div_of_nonneg_left hF hτ hτS)
      (div_nonneg hF (hτ.le.trans hτS)) (by norm_num)).trans_eq ?_
    ring
  have ha₁ : |η|/q+1/(N:ℝ)≤3*ρ := by
    have H := mul_le_mul hηρ hqi (by positivity : 0≤1/q) hρ
    rw [← div_eq_mul_one_div] at H
    nlinarith only [H,hNinv,hsmall]
  have ha₂ : η^2/q+|η|/(N:ℝ)≤3*ρ^2 := by
    have H := mul_le_mul (pow_le_pow_left₀ (abs_nonneg η) hηρ 2) hqi
      (by positivity : 0≤1/q) (sq_nonneg ρ)
    rw [sq_abs,← div_eq_mul_one_div] at H
    have H' := mul_le_mul (hηρ.trans hρ₁) hNinv (by positivity : 0≤1/(N:ℝ)) zero_le_one
    rw [← div_eq_mul_one_div] at H'
    nlinarith only [H,H']
  have hFs : 0≤q*(F/S) := mul_nonneg hq.le (div_nonneg hF (hτ.le.trans hτS))
  have hC₁ : (|η|/q+1/(N:ℝ))*(q*(F/S))≤(6*F)*ρ/τ := by
    refine (mul_le_mul ha₁ hF₁ hFs (by positivity)).trans_eq ?_
    ring
  have hC₂ : (η^2/q+|η|/(N:ℝ))*(q*(F/S))≤(6*F)*ρ^2/τ := by
    refine (mul_le_mul ha₂ hF₁ hFs (by positivity)).trans_eq ?_
    ring
  have hp₁ : H*(1/q^2)+2*G/q^3≤5*H+16*G := by
    have H₁ := mul_le_mul_of_nonneg_left hq2 hH
    have H₂ := mul_le_mul_of_nonneg_left hq3 (show 0≤2*G by positivity)
    rw [← div_eq_mul_one_div] at H₂
    nlinarith only [H₁,H₂,hH]
  have hp₂ : H*(1/q^2+1)+2*G/q^3≤5*H+16*G := by
    have H₁ := mul_le_mul_of_nonneg_left hq2 hH
    have H₂ := mul_le_mul_of_nonneg_left hq3 (show 0≤2*G by positivity)
    rw [← div_eq_mul_one_div] at H₂
    nlinarith only [H₁,H₂]
  have hb (X : ℝ) (hX : X≤5*H+16*G) : X/(T*τ)≤(5*H+16*G)*ρ^2/τ := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hX hT.le).trans
      (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hTinv (by positivity))) hτ.le
  have h₁ := add_le_add hC₁ ((hb _ hp₁).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) hτ.le))
  have h₂ := add_le_add hC₂ (hb _ hp₂)
  change 8321*((|η|/q+1/(N:ℝ))*(q*(F/S))+(H*(1/q^2)+2*G/q^3)/(T*τ))≤C*ρ/τ ∧
    8321*((η^2/q+|η|/(N:ℝ))*(q*(F/S))+(H*(1/q^2+1)+2*G/q^3)/(T*τ))≤C*ρ^2/τ
  have e : C=8321*(6*F+5*H+16*G) := rfl
  rw [e]
  exact ⟨(mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤8321)).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤8321)).trans_eq (by ring)⟩


/-- Upper bound on the explicit matched reference error once the predecessor
derivative budgets are expressed relative to the next-layer density. -/
theorem R36_reference_error_numeric (ρ b v f B₁ B₂ A₁ A₂ e₁ e₂ θ D : ℝ)
    (hρ : 0≤ρ) (hρ' : ρ≤1) (hf : 0<f) (hD : 1≤D)
    (hv : 0≤v/2) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
    (hA₁ : 0≤A₁) (hA₂ : 0≤A₂) (h₁ : 0≤e₁) (h₂ : 0≤e₂)
    (hb : |b|≤ρ) (hθ : |θ|≤ρ) (hV : v/2≤D) (hA : A₁≤D) (hA' : A₂≤D)
    (hb₁ : B₁≤D*f*ρ) (hb₂ : B₂≤D*f*ρ^2) (he₁ : e₁≤D*ρ) (he₂ : e₂≤D*ρ^2) :
    (A₁*B₂+(|b| *B₁+(v/2)*B₂)*A₂)/f
      +|b| *e₁+(v/2)*e₂+(43*θ^2+b^2*|θ|)/2≤(22+D+3*D^2+D^3)*ρ^2 := by
  have hp : 0≤D := zero_le_one.trans hD
  have H₀ := mul_le_mul hA hb₂ hB₂ hp
  have H₁ := mul_le_mul hb hb₁ hB₁ hρ
  have H₂ := mul_le_mul hV hb₂ hB₂ hp
  have H₃ := mul_le_mul (add_le_add H₁ H₂) hA' hA₂ (by positivity)
  have H₄ := mul_le_mul hb he₁ h₁ hρ
  have H₅ := mul_le_mul hV he₂ h₂ hp
  have Hθ := pow_le_pow_left₀ (abs_nonneg θ) hθ 2
  rw [sq_abs] at Hθ
  have Hb := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at Hb
  have H₆ := mul_le_mul Hb (hθ.trans hρ') (abs_nonneg θ) (sq_nonneg ρ)
  have J : (A₁*B₂+(|b| *B₁+(v/2)*B₂)*A₂)/f≤(2*D^2+D^3)*ρ^2 := by
    apply (div_le_iff₀ hf).2
    nlinarith only [H₀,H₃]
  nlinarith only [J,H₄,H₅,H₆,Hθ]

#print axioms R36_predecessor_reference_tube_shapes
#print axioms R36_reference_error_numeric
end StrongMaximalEndpoint
