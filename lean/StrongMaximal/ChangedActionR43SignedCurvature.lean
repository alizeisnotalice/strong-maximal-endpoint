import StrongMaximal.ChangedActionR43CurvatureParity

namespace StrongMaximalEndpoint
open scoped ContDiff

/-- Exact variance rescaling for a signed saddle. -/
theorem R43_signed_tilt_variance_rescale (a θ : ℝ) (hθ : θ<1) :
    (1-θ)^2*tiltedVariance a θ=tiltedVariance ((1-θ)*a) 0 := by
  have h : 1-θ≠0 := (sub_pos.mpr hθ).ne'
  have hp : tiltedActionP a θ=actionP ((1-θ)*a) := tiltedActionP_closed a θ
  unfold tiltedVariance
  rw [hp,show tiltedActionP ((1-θ)*a) 0=actionP ((1-θ)*a) by simp [tiltedActionP,actionP]]
  simp only [sub_zero,inv_one,one_pow]
  field_simp [h] <;> ring

private theorem R43_signed_curvature_numeric (T τ S d v U g g₂ G G₂ : ℝ)
    (hT : 0<T) (hτ : 0<τ) (hS : τ≤S) (hd : 0<d) (hd₂ : d≤2)
    (hU : 0≤U) (e₀ : g=d*G) (e₂ : g₂=d^3*G₂) (hS₂ : S^2=T*(d^2*v))
    (h : |S^2*G₂+G|≤U/(2*Real.pi*T*S)) :
    |(T*v)*g₂+g|≤2*U/(2*Real.pi*T*τ) := by
  have e : (T*v)*g₂+g=d*(S^2*G₂+G) := by rw [e₀,e₂,hS₂]; ring
  have hD : 0<2*Real.pi*T*τ := by positivity [Real.pi_pos]
  have hDen : (2*Real.pi*T)*τ≤(2*Real.pi*T)*S :=
    mul_le_mul_of_nonneg_left hS (by positivity [Real.pi_pos])
  have hB : U/(2*Real.pi*T*S)≤U/(2*Real.pi*T*τ) :=
    div_le_div_of_nonneg_left hU hD hDen
  rw [e,abs_mul,abs_of_pos hd, mul_div_assoc]
  exact mul_le_mul hd₂ (h.trans hB) (abs_nonneg _) (by norm_num)

set_option maxHeartbeats 3800000 in
/-- Actual signed density curvature at its center, retaining the coefficient
-1 after variance normalization. -/
theorem R43_signed_tilt_even_center (a q : ℝ) (n : ℕ)
    (hq : 0≤q) (hq' : q≤1/12) (ha : |(1+q)*a|≤3) :
    let t := n+16
    let T := (t:ℝ)
    let τ := Real.sqrt T
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    |(T*tiltedVariance a (-q))*iteratedDeriv 2 g 0+g 0|≤
      2*(|R41_errorConst 0|+|R41_errorConst 2|)/(2*Real.pi*T*τ) := by
  intro t T τ g
  let d := 1+q
  let b := d*a
  let G := actualCenteredTiltedDensity b 0 (n+15)
  let S := tiltedStandardDeviation b 0 t
  have hq₁ : -q<1 := by linarith only [hq]
  have hd : 0<d := by unfold d; positivity
  have hd₂ : d≤2 := by unfold d; linarith only [hq']
  have hG : ContDiff ℝ 2 G := by
    have h := (actualCenteredTiltedDensity_higher_bound b 0 (n+13) 2 (by omega) ha le_rfl (by norm_num)).1
    simpa only [show n+13+2=n+15 by omega,Nat.cast_ofNat] using h
  have hG' : ContDiff ℝ 2 (actualCenteredTiltedDensity ((1-(-q))*a) 0 (n+15)) := by
    rw [sub_neg_eq_add]; exact hG
  have e₀ := R43_signed_centered_density_rescale a (-q) 0 (k:=n+15) (by omega) hq₁
  rw [sub_neg_eq_add,mul_zero] at e₀
  change g 0=d*G 0 at e₀
  have e₂ := R43_signed_centered_deriv_rescale a (-q) 0 (k:=n+15) (j:=2) (by omega) hq₁ hG'
  rw [sub_neg_eq_add,mul_zero] at e₂
  change iteratedDeriv 2 g 0=d^3*iteratedDeriv 2 G 0 at e₂
  have hv := R43_signed_tilt_variance_rescale a (-q) hq₁
  rw [sub_neg_eq_add] at hv
  change d^2*tiltedVariance a (-q)=tiltedVariance b 0 at hv
  have hS₂ : S^2=T*(d^2*tiltedVariance a (-q)) := by
    rw [hv]
    exact tiltedStd_sq b 0 t (by norm_num)
  let U := |R41_errorConst 0|+|R41_errorConst 2|
  have h : |S^2*iteratedDeriv 2 G 0+G 0|≤U/(2*Real.pi*T*S) :=
    R43_zero_tilt_even_center b n ha
  have hS : τ≤S := R36_tube_standardDeviation_zero_lower b t
  have hT : 0<T := by unfold T t; positivity
  have hτ : 0<τ := Real.sqrt_pos.mpr hT
  have hU : 0≤U := by unfold U; positivity
  exact R43_signed_curvature_numeric T τ S d (tiltedVariance a (-q)) U
    (g 0) (iteratedDeriv 2 g 0) (G 0) (iteratedDeriv 2 G 0)
    hT hτ hS hd hd₂ hU e₀ e₂ hS₂ h

#print axioms R43_signed_tilt_variance_rescale
#print axioms R43_signed_tilt_even_center
end StrongMaximalEndpoint
