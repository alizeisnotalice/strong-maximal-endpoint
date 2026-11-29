import StrongMaximal.ChangedActionR43SignedMillsError

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff

set_option maxHeartbeats 2400000 in
theorem R43_signed_centered_bounds (a tilt : ℝ) (n : ℕ)
    (hθ : 0<tilt) (hSmall : tilt≤1/12) (hA : |(1+tilt)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let T := ((n+16:ℕ):ℝ)
    let g := actualCenteredTiltedDensity a (-tilt) (n+15)
    ContDiff ℝ 2 g ∧ halfNormalFloor/28/Real.sqrt T≤g 0 ∧
      |deriv g 0|≤(2*R41_centerConst 1)/(T*Real.sqrt T) ∧
      ∀ u, |iteratedDeriv 2 g u|≤(2*R41_densityConst 2)/(T*Real.sqrt T) := by
  intro T g
  let b := (1+tilt)*a
  let G := actualCenteredTiltedDensity b 0 (n+15)
  let S := tiltedStandardDeviation b 0 (n+16)
  let U := Real.sqrt T
  have hη : -tilt<1 := by linarith
  have hT : 0<T := by unfold T; positivity
  have hU : 0<U := Real.sqrt_pos.mpr hT
  have hS : 0<S := tiltedStandardDeviation_pos b 0 (by omega) (by norm_num)
  have hTS : T≤S^2 := by
    unfold S
    rw [tiltedStd_sq b 0 (n+16) (by norm_num)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (tiltedVariance_one_le b 0 le_rfl (by norm_num)) hT.le
  have hU2 : U^2=T := Real.sq_sqrt hT.le
  have hUS : U≤S := by nlinarith only [hU2,hTS,hU.le,hS.le]
  have hGap : T*U≤S^3 := by
    have H := mul_le_mul hTS hUS hU.le (sq_nonneg S)
    nlinarith only [H]
  have hb : |b|≤3 := hA
  have hK : ContDiff ℝ 2 G := by
    have H := (actualCenteredTiltedDensity_higher_bound b 0 (n+13) 2 (by omega)
      hb le_rfl (by norm_num)).1
    simpa only [Nat.cast_ofNat,G,show n+13+2=n+15 by omega] using H
  have hRes := R43_signed_centered_smooth a (-tilt) (k:=n+15) (j:=2)
    (by omega) hη (by simpa only [Nat.cast_ofNat,Nat.cast_one,sub_neg_eq_add,G,b] using hK)
  refine ⟨hRes,?_,?_,?_⟩
  · have hF := R41_actual_center_floor b 0 (n+2) hb le_rfl (by norm_num) (by omega)
      (by rwa [show n+2+14=n+16 by omega]) (by rwa [show n+2+14=n+16 by omega])
      (by rwa [show n+2+14=n+16 by omega])
    change halfNormalFloor/28/Real.sqrt ((n+2:ℕ):ℝ)≤G 0 at hF
    have hU' : Real.sqrt ((n+2:ℕ):ℝ)≤U := Real.sqrt_le_sqrt (by
      unfold T; exact_mod_cast (show n+2≤n+16 by omega))
    have hm : halfNormalFloor/28/U≤G 0 :=
      (div_le_div_of_nonneg_left (by positivity [halfNormalFloor_pos]) (by positivity) hU').trans hF
    unfold g
    rw [R43_signed_centered_density_rescale a (-tilt) 0 (by omega) hη,sub_neg_eq_add,mul_zero]
    change _≤(1+tilt)*G 0
    have hG0 : 0≤G 0 := (by positivity [halfNormalFloor_pos] : 0≤halfNormalFloor/28/U).trans hm
    exact hm.trans (by linarith only [mul_nonneg hθ.le hG0])
  · unfold g
    rw [← iteratedDeriv_one,R43_signed_centered_deriv_rescale a (-tilt) 0 (by omega) hη
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,sub_neg_eq_add,G,b] using hK.of_le (by norm_num : (1:WithTop ℕ∞)≤2)),
      sub_neg_eq_add,mul_zero,abs_mul,abs_of_nonneg (by positivity : 0≤(1+tilt)^(1+1))]
    have HH := R41_density_odd b 0 (p:=n+13) (by omega) hb le_rfl (by norm_num) 1 (Or.inl rfl)
    change |iteratedDeriv 1 G 0|≤R41_centerConst 1/S^3 at HH
    have hB : (1+tilt)^(1+1)≤2 := by
      have H := pow_le_pow_left₀ (show 0≤1+tilt by positivity)
        (show 1+tilt≤13/12 by linarith) 2
      norm_num at H ⊢
      linarith only [H]
    have hC : 0≤R41_centerConst 1 := by unfold R41_centerConst; positivity [Real.pi_pos]
    have hC' := (div_le_div_of_nonneg_left hC (show 0<T*U by positivity) hGap)
    calc
      _ ≤ 2*(R41_centerConst 1/S^3) := mul_le_mul hB HH (abs_nonneg _) (by norm_num)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hC' (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  · intro x
    unfold g
    rw [R43_signed_centered_deriv_rescale a (-tilt) x (by omega) hη
      (by simpa only [Nat.cast_ofNat,Nat.cast_one,sub_neg_eq_add,G,b] using hK),sub_neg_eq_add,
      abs_mul,abs_of_nonneg (by positivity : 0≤(1+tilt)^(2+1))]
    have HH := R41_density_uniform b 0 (p:=n+13) (by omega) hb le_rfl (by norm_num) 2 (by norm_num) ((1+tilt)*x)
    change |iteratedDeriv 2 G ((1+tilt)*x)|≤R41_densityConst 2/S^3 at HH
    have hB : (1+tilt)^(2+1)≤2 := by
      have H := pow_le_pow_left₀ (show 0≤1+tilt by positivity)
        (show 1+tilt≤13/12 by linarith) 3
      norm_num at H ⊢
      linarith only [H]
    have hC : 0≤R41_densityConst 2 := by unfold R41_densityConst; positivity [Real.pi_pos]
    have hC' := div_le_div_of_nonneg_left hC (show 0<T*U by positivity) hGap
    calc
      _ ≤ 2*(R41_densityConst 2/S^3) := mul_le_mul hB HH (abs_nonneg _) (by norm_num)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hC' (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

noncomputable def R43_earlyMillsConst : ℝ :=
  (6*R41_centerConst 1+8*R41_densityConst 2)/(halfNormalFloor/112)

set_option maxHeartbeats 2100000 in
theorem R43_earlyMills_relative (a tilt : ℝ) (n N : ℕ) (hN : 0<N)
    (hθ : 0<tilt) (hSmall : tilt≤1/12) (hA : |(1+tilt)*a|≤3)
    (hGate : 2*(1+tilt)≤(N:ℝ)*tilt)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let T := ((n+16:ℕ):ℝ)
    let g := actualCenteredTiltedDensity a (-tilt) (n+15)
    let h := R43_signedLeftMass N tilt
    |(∫ u : ℝ in Ioi 0,R43_signedLeftWeight N tilt u*g (-u))/(h*g 0)-1| ≤
      R43_earlyMillsConst/(T*tilt^2) := by
  intro T g h
  let U := Real.sqrt T
  let D := 2*R41_centerConst 1
  let E := 2*R41_densityConst 2
  let M := 3*D+4*E
  let f₀ := halfNormalFloor/112
  have hf₀ : 0<f₀ := by unfold f₀; positivity [halfNormalFloor_pos]
  have hT : 0<T := by unfold T; positivity
  have hU : 0<U := Real.sqrt_pos.mpr hT
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hD : 0≤D := by unfold D R41_centerConst; positivity [Real.pi_pos]
  have hE : 0≤E := by unfold E R41_densityConst; positivity [Real.pi_pos]
  obtain ⟨hG,hg0,hG1,hG2⟩ := R43_signed_centered_bounds a tilt n hθ hSmall hA hCut hSkew hErr
  have h₁ : tilt≤1 := by linarith
  have hNθ : 1≤(N:ℝ)*tilt := by linarith only [hGate,hθ]
  have hh := R43_signedLeftMass_floor hN hθ hGate
  have hm : 1/(4*tilt)≤h := by
    refine (one_div_le_one_div_of_le (by positivity : 0<2*tilt*(1+tilt)) ?_).trans hh
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hθ.le]
  have hm0 : 0<h := (by positivity : 0<1/(4*tilt)).trans_le hm
  have hg0' : 0<g 0 := (by positivity [halfNormalFloor_pos] : 0<halfNormalFloor/28/U).trans_le hg0
  have hlower : f₀/(tilt*U)≤h*g 0 := by
    have H := mul_le_mul hm hg0 (show 0≤halfNormalFloor/28/U by positivity [halfNormalFloor_pos]) hm0.le
    refine le_trans (le_of_eq ?_) H
    unfold f₀ U T
    field_simp [hθ.ne',hU.ne'] <;> ring
  have hpow {j : ℕ} : 1/((N:ℝ)*tilt^(j+1))≤1/tilt^j := by
    apply one_div_le_one_div_of_le (pow_pos hθ j)
    have H := mul_le_mul_of_nonneg_right hNθ (pow_nonneg hθ.le j)
    simpa only [one_mul,pow_succ] using H.trans_eq (by ring)
  have hP : 1/tilt^2≤1/tilt^3 := by
    apply one_div_le_one_div_of_le (pow_pos hθ 3)
    have H := mul_le_mul_of_nonneg_left h₁ (sq_nonneg tilt)
    nlinarith only [H]
  have hTerms₁ : 1/tilt^2+2/((N:ℝ)*tilt^3)≤3/tilt^3 := by
    have H := mul_le_mul_of_nonneg_left (hpow (j:=2)) (show 0≤(2:ℝ) by norm_num)
    simp only [div_eq_mul_inv,one_mul] at H hP ⊢
    linarith only [H,hP]
  have hTerms₂ : 2/tilt^3+6/((N:ℝ)*tilt^4)≤8/tilt^3 := by
    have H := mul_le_mul_of_nonneg_left (hpow (j:=3)) (show 0≤(6:ℝ) by norm_num)
    simp only [div_eq_mul_inv,one_mul] at H ⊢
    linarith only [H]
  let I := ∫ u : ℝ in Ioi 0,R43_signedLeftWeight N tilt u*g (-u)
  have hQ := R43_signed_mills_quadratic_error N hθ g hG hG1 (show 0≤E/(T*U) by positivity) hG2
  have hNmr : |I-h*g 0|≤M/(T*U*tilt^3) := by
    refine hQ.trans ?_
    have H₁ := mul_le_mul_of_nonneg_left hTerms₁ (show 0≤D/(T*U) by positivity)
    have H₂ := mul_le_mul_of_nonneg_left hTerms₂ (show 0≤E/(T*U)/2 by positivity)
    have Q := add_le_add H₁ H₂
    refine Q.trans_eq ?_
    unfold M
    field_simp [hθ.ne',hT.ne',hU.ne']
    <;> ring
  have hDen : 0<h*g 0 := mul_pos hm0 hg0'
  change |I/(h*g 0)-1|≤_
  rw [show I/(h*g 0)-1=(I-h*g 0)/(h*g 0) by field_simp [hDen.ne']]
  rw [abs_div,abs_of_pos hDen]
  calc
    _ ≤ (M/(T*U*tilt^3))/(h*g 0) := div_le_div_of_nonneg_right hNmr hDen.le
    _ ≤ (M/(T*U*tilt^3))/(f₀/(tilt*U)) :=
      div_le_div_of_nonneg_left (by unfold M; positivity) (by positivity) hlower
    _ = _ := by
      unfold R43_earlyMillsConst M D E f₀
      field_simp [hT.ne',hU.ne',hθ.ne',halfNormalFloor_pos.ne']
      <;> ring

#print axioms R43_signed_centered_bounds
#print axioms R43_earlyMills_relative
end StrongMaximalEndpoint
