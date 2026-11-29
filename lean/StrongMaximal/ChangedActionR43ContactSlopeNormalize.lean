import StrongMaximal.ChangedActionR43ContactSlopeError
import StrongMaximal.ChangedActionR43SignedCurvature

namespace StrongMaximalEndpoint
open MeasureTheory Set

/-- Exact algebraic normalization of the signed contact slope. Neither
an absolute first moment nor any unsigned approximation is substituted. -/
theorem R43_contact_normalize_numeric (V q d h h' j M M₁ D J H E : ℝ)
    (hV : 0<V) (hq : 0<q) (hd : 0<d) (hM : 0<M)
    (hD : 0≤D) (hJ : 0≤J) (hH : 0≤H) (hE : 0≤E) (hHalf : H≤1/2)
    (hDensity : |(-V*j)/d-1|≤D)
    (hMoment : |q*M₁/M-1|≤J) (hValue : |h/M-1|≤H)
    (hSlope : |d*h'+j*M₁|≤E) :
    0<h ∧ |V*q*h'/h-1|≤2*(D*(1+J)+J+H+(V*q)*E/(d*M)) := by
  let c := (-V*j)/d
  let m := q*M₁/M
  let u := h/M
  let x := V*q*h'/h
  let e := (V*q)*(d*h'+j*M₁)/(d*M)
  have hu : 1/2≤u := by
    have h := (abs_le.mp hValue).1
    change -H≤u-1 at h
    linarith only [h,hHalf]
  have hh : 0<h := by
    have h := (le_div_iff₀ hM).1 (show (1/2:ℝ)≤h/M from hu)
    exact (mul_pos (by norm_num : (0:ℝ)<1/2) hM).trans_le h
  have hpu : 0<u := (by norm_num : (0:ℝ)<1/2).trans_le hu
  have hprod : x*u=c*m+e := by
    unfold x u c m e
    field_simp [hh.ne',hM.ne',hd.ne'] <;> ring
  have he : |e|≤V*q*E/(d*M) := by
    unfold e
    rw [abs_div,abs_of_pos (mul_pos hd hM),abs_mul,abs_of_pos (mul_pos hV hq)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSlope (by positivity)) (by positivity)
  have hm : |m|≤1+J := by
    rw [show m=m-1+1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hMoment])
  have hdiff : (x-1)*u=(c-1)*m+(m-1)+e-(u-1) := by
    calc
      _ = x*u-u := by ring
      _ = c*m+e-u := by rw [hprod]
      _ = _ := by ring
  have hAbs := congrArg abs hdiff
  rw [abs_mul,abs_of_pos hpu] at hAbs
  have hB : |(c-1)*m+(m-1)+e-(u-1)|≤D*(1+J)+J+H+V*q*E/(d*M) := by
    refine (abs_sub _ _).trans ?_
    have hC : |(c-1)*m|≤D*(1+J) := by
      rw [abs_mul]
      exact mul_le_mul hDensity hm (abs_nonneg _) hD
    have H₁ := (abs_add_le ((c-1)*m) (m-1)).trans (add_le_add hC hMoment)
    have H₂ := (abs_add_le ((c-1)*m+(m-1)) e).trans (add_le_add H₁ he)
    exact (add_le_add H₂ hValue).trans_eq (by ring)
  have h := (mul_le_mul_of_nonneg_left hu (abs_nonneg (x-1))).trans (hAbs.le.trans hB)
  exact ⟨hh,by change |x-1|≤_; linarith only [h]⟩


set_option maxHeartbeats 7800000 in
/-- First relative-deficit slope with the actual Gaussian curvature
coefficient and an explicit finite-terminal error. -/
theorem R43_contact_relative_deficit_slope_normalized (a μ q : ℝ) (N n : ℕ)
    (hN : 0<N) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hGate : 2*(1+q)≤(N:ℝ)*q)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let τ := Real.sqrt T
    let V := T*tiltedVariance a (-q)
    let r := T*saddleMean a (-q)
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    let d := g 0
    let k := deriv g 0
    let f := R41_referenceDensity a t
    let h := fun x => R43_trueDeficit a N t (r+x)/f (r+x)
    let M := R43_signedLeftMass N q
    let D := (2*(|R41_errorConst 0|+|R41_errorConst 2|)/(2*Real.pi*T*τ))/d
    let J := 2*q+4/((N:ℝ)*q)
    let H := R43_earlyMillsConst/(T*q^2)
    let B₂ := 32*R41_densityConst 2/τ^3
    let B₃ := 32*R41_densityConst 3/τ^4
    let E := (|k|^2/d)*(1/q^2+2/((N:ℝ)*q^3))+
      (B₃+(|k|/d)*(B₂/2))*(2/q^3+6/((N:ℝ)*q^4))
    H≤1/2 → 0<h 0 ∧ |V*q*deriv h 0/h 0-1|≤2*(D*(1+J)+J+H+(V*q)*E/(d*M)) := by
  intro t T τ V r g d k f h M D J H B₂ B₃ E hHalf
  have hT : 0<T := by unfold T t; positivity
  have hτ : 0<τ := Real.sqrt_pos.mpr hT
  have hV : 0<V := mul_pos hT (tiltedVariance_pos a (-q) (by linarith only [hq]))
  have hd : 0<d := (by positivity [halfNormalFloor_pos] : 0<halfNormalFloor/28/τ).trans_le
    (R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr).2.1
  have hM : 0<M := (by positivity : 0<1/(2*q*(1+q))).trans_le
    (R43_signedLeftMass_floor hN hq hGate)
  have hN₀ : 0≤(N:ℝ) := Nat.cast_nonneg _
  have hD : 0≤D := by unfold D; positivity [Real.pi_pos]
  have hJ : 0≤J := by unfold J; positivity
  have hH : 0≤H := by
    unfold H R43_earlyMillsConst R41_centerConst R41_densityConst
    positivity [halfNormalFloor_pos, Real.pi_pos]
  have hB₂ : 0≤B₂ := by unfold B₂ R41_densityConst; positivity [Real.pi_pos]
  have hB₃ : 0≤B₃ := by unfold B₃ R41_densityConst; positivity [Real.pi_pos]
  have hE : 0≤E := by unfold E; positivity
  let j := iteratedDeriv 2 g 0
  let M₁ := ∫ u : ℝ in Ioi 0,u*R43_signedLeftWeight N q u
  have hD' : |(-V*j)/d-1|≤D := by
    have e : (-V*j)/d-1= -(V*j+d)/d := by field_simp [hd.ne'] <;> ring
    rw [e,abs_div,abs_neg,abs_of_pos hd]
    exact div_le_div_of_nonneg_right (R43_signed_tilt_even_center a q n hq.le hq' hscaled) hd.le
  have hJ' : |q*M₁/M-1|≤J := R43_signed_left_normalized_first_moment N hN hq (hq'.trans (by norm_num)) hGate
  have hH' : |h 0/M-1|≤H := by
    unfold h
    rw [add_zero,div_div,mul_comm (f r) M]
    exact R43_earlyMills_physical a μ q n N hN ha hμ hq hq' hscaled hGate hCut hSkew hErr
  have hE' : |d*deriv h 0+j*M₁|≤E := R43_contact_relative_deficit_slope_error a μ q N n
    hN ha hμ hq hq' hscaled hCut hSkew hErr
  exact R43_contact_normalize_numeric V q d (h 0) (deriv h 0) j M M₁ D J H E
    hV hq hd hM hD hJ hH hE hHalf hD' hJ' hH' hE'

#print axioms R43_contact_normalize_numeric
#print axioms R43_contact_relative_deficit_slope_normalized
end StrongMaximalEndpoint
