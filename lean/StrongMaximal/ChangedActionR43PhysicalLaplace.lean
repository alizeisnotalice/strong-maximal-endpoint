import StrongMaximal.ChangedActionR43PositiveLaplace

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

theorem R43_primitive_as_left_shift (f : ℝ→ℝ) (r : ℝ) :
    R43_leftPrimitive f r=∫ u : ℝ in Ioi 0,f (r-u) := by
  have he : MeasurableEmbedding (fun u : ℝ => r-u) :=
    (Homeomorph.subLeft r).toMeasurableEquiv.measurableEmbedding
  have hi : (fun u : ℝ => r-u) ⁻¹' Iic r=Ici (0:ℝ) := by
    ext u; change r-u≤r ↔ 0≤u
    constructor <;> intro H <;> linarith only [H]
  have h := ((volume:Measure ℝ).measurePreserving_sub_left r).setIntegral_preimage_emb he f (Iic r)
  rw [hi,integral_Ici_eq_integral_Ioi] at h
  exact h.symm

theorem R43_backward_as_left_shift (f : ℝ→ℝ) (r : ℝ) :
    R36_exponentialBackward f r=∫ u : ℝ in Ioi 0,Real.exp (-u)*f (r-u) := by
  unfold R36_exponentialBackward
  rw [show (∫ z in Iic r,Real.exp z*f z)=R43_leftPrimitive (fun z => Real.exp z*f z) r from rfl,
    R43_primitive_as_left_shift,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [← mul_assoc,← Real.exp_add,show -r+(r-u)= -u by ring]

theorem R43_actual_left_density_shift (a tilt : ℝ) {k : ℕ} (hk : 0<k) (hθ : 0<tilt) (u : ℝ) :
    let t := k+1
    let r := (t:ℝ)*saddleMean a (-tilt)
    let H := (actionMGF a (-tilt)^t*weightExp (tilt*r)).toReal
    R41_referenceDensity a t (r-u)=
      H*Real.exp (-tilt*u)*actualCenteredTiltedDensity a (-tilt) k (-u) := by
  intro t r H
  have h0 : R41_referenceDensity a t=R41_physicalDensity a 0 k := by
    cases k with
    | zero => omega
    | succ k => rfl
  rw [h0,R41_physicalDensity_independent a 0 (-tilt) (by norm_num) (by linarith) hk]
  unfold R41_physicalDensity H
  have e0 : r-u-((k+1:ℕ):ℝ)*saddleMean a (-tilt)= -u := by dsimp [r,t]; ring
  have e1 : -(-tilt)*(r-u)=tilt*r+(-tilt*u) := by ring
  rw [e0,e1,← weightExp_mul,← mul_assoc,ENNReal.toReal_mul]
  rw [show (weightExp (-tilt*u)).toReal=Real.exp (-tilt*u) from
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

theorem R43_actual_CDF_and_exp_at_negative_saddle (a tilt : ℝ) {k : ℕ} (hk : 0<k) (hθ : 0<tilt) :
    let t := k+1
    let r := (t:ℝ)*saddleMean a (-tilt)
    let H := (actionMGF a (-tilt)^t*weightExp (tilt*r)).toReal
    let f := R41_referenceDensity a t
    let g := actualCenteredTiltedDensity a (-tilt) k
    R43_leftPrimitive f r=H*(∫ u : ℝ in Ioi 0,Real.exp (-tilt*u)*g (-u)) ∧
    R36_exponentialBackward f r=H*(∫ u : ℝ in Ioi 0,Real.exp (-(1+tilt)*u)*g (-u)) := by
  intro t r H f g
  have e (u : ℝ) : f (r-u)=H*Real.exp (-tilt*u)*g (-u) :=
    R43_actual_left_density_shift a tilt hk hθ u
  constructor
  · rw [R43_primitive_as_left_shift,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [e,mul_assoc]
  · rw [R43_backward_as_left_shift,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [e,show -(1+tilt)*u=-u+(-tilt*u) by ring,Real.exp_add]
    ring

noncomputable def R43_leftLaplaceConst : ℝ :=
  (2*R41_centerConst 1+2*R41_densityConst 2)/(halfNormalFloor/28)

set_option maxHeartbeats 1700000 in
theorem R43_left_laplace_at_negative_saddle (a tilt β : ℝ) (n : ℕ)
    (hθ : 0<tilt) (hSmall : tilt≤1/12) (hA : |(1+tilt)*a|≤3)
    (hβ : 0≤β)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let r := (t:ℝ)*saddleMean a (-tilt)
    let f := R41_referenceDensity a t
    |(∫ u : ℝ in Ioi 0,Real.exp (-β*u)*f (r-u))/f r-1/(β+tilt)|≤
      (R43_leftLaplaceConst/(t:ℝ))*(1/(β+tilt)^2+1/(β+tilt)^3) := by
  intro t r f
  let T := (t:ℝ)
  let S := Real.sqrt T
  let g := actualCenteredTiltedDensity a (-tilt) (n+15)
  let H := (actionMGF a (-tilt)^t*weightExp (tilt*r)).toReal
  let C := halfNormalFloor/28
  let D := 2*R41_centerConst 1
  let E := 2*R41_densityConst 2
  let q := β+tilt
  let B := ∫ u : ℝ in Ioi 0,Real.exp (-q*u)*g (-u)
  have hT : 0<T := by unfold T t; positivity
  have hS : 0<S := Real.sqrt_pos.mpr hT
  have hC : 0<C := by unfold C; positivity [halfNormalFloor_pos]
  have hD : 0≤D := by unfold D R41_centerConst; positivity [Real.pi_pos]
  have hE : 0≤E := by unfold E R41_densityConst; positivity [Real.pi_pos]
  have hq : 0<q := by unfold q; positivity
  have ht : -tilt<1 := by linarith
  have hH : 0<H := ENNReal.toReal_pos (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a (-tilt) ht).ne')
    (weightExp_pos _).ne') (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a (-tilt) ht)) (weightExp_ne_top _))
  have he (u : ℝ) : f (r-u)=H*Real.exp (-tilt*u)*g (-u) := by
    have H := R43_actual_left_density_shift a tilt (k:=n+15) (by omega) hθ u
    simpa only [show n+15+1=n+16 by omega,t,r,f,g] using H
  have hf : f r=H*g 0 := by simpa only [sub_zero,mul_zero,neg_zero,Real.exp_zero,mul_one] using he 0
  have hB : (∫ u : ℝ in Ioi 0,Real.exp (-β*u)*f (r-u))=H*B := by
    unfold B
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [he,show -q*u=-β*u+(-tilt*u) by unfold q; ring,Real.exp_add]
    ring
  rw [hB,hf,mul_div_mul_left _ _ hH.ne']
  obtain ⟨hDiff,hFloor,hFirst,hSecond⟩ := R43_signed_centered_bounds a tilt n hθ hSmall hA hCut hSkew hErr
  have hg : 0<g 0 := (div_pos hC hS).trans_le hFloor
  have hErr' := R43_laplace_quadratic_error hq g hDiff hFirst (show 0≤E/(T*S) by positivity) hSecond
  change |B-(1/q)*g 0|≤_ at hErr'
  change |B/g 0-1/q|≤_
  rw [show B/g 0-1/q=(B-(1/q)*g 0)/g 0 by field_simp [hg.ne',hq.ne']]
  rw [abs_div,abs_of_pos hg]
  let W := (D+E)/(T*S)*(1/q^2+1/q^3)
  have hNum : |B-(1/q)*g 0|≤W := by
    refine hErr'.trans ?_
    have hh1 : 0≤D/(T*S)*(1/q^3) := by positivity
    have hh2 : 0≤E/(T*S)*(1/q^2) := by positivity
    unfold W
    simp only [div_eq_mul_inv] at hh1 hh2 ⊢
    nlinarith only [hh1,hh2]
  have hW : 0≤W := by unfold W; positivity
  calc
    _ ≤ W/(g 0) := div_le_div_of_nonneg_right hNum hg.le
    _ ≤ W/(C/S) := div_le_div_of_nonneg_left hW (div_pos hC hS) hFloor
    _ = _ := by
      change W/(C/S)=(R43_leftLaplaceConst/T)*(1/q^2+1/q^3)
      unfold W R43_leftLaplaceConst D E C
      field_simp [hT.ne',hS.ne',hq.ne',halfNormalFloor_pos.ne']
      <;> ring

#print axioms R43_actual_CDF_and_exp_at_negative_saddle
#print axioms R43_left_laplace_at_negative_saddle
end StrongMaximalEndpoint
