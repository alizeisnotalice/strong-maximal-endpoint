import StrongMaximal.ChangedActionR36SignedSaddleCalibration
import StrongMaximal.ChangedActionR36SmallReferenceThird

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

noncomputable def R36_predecessorCurvatureSize (a η : ℝ) (N n : ℕ) : ℝ :=
  let t := n+16
  let T := (t:ℝ)
  let S := tiltedStandardDeviation ((1-η)*a) 0 t
  let q := 1-η
  let F₀ := q*(R41_densityConst 0/S)
  8321*((|η|/q+1/(N:ℝ))*F₀+
    ((2*R41_centerConst 1+2*R41_densityConst 2)*(1/q^2)+2*R41_densityConst 2/q^3)/(T*Real.sqrt T))

noncomputable def R36_predecessorThirdSize (a η : ℝ) (N n : ℕ) : ℝ :=
  let t := n+16
  let T := (t:ℝ)
  let S := tiltedStandardDeviation ((1-η)*a) 0 t
  let q := 1-η
  let F₀ := q*(R41_densityConst 0/S)
  8321*((η^2/q+|η|/(N:ℝ))*F₀+
    ((2*R41_centerConst 1+2*R41_densityConst 2)*(1/q^2+1)+2*R41_densityConst 2/q^3)/(T*Real.sqrt T))

set_option maxHeartbeats 3800000 in
/-- Actual R35 leading action slope at the successor-layer signed saddle.
The bias b·Q/N is kept separately, instead of hidden in a density-scale error. -/
theorem R36_matched_reference_action_lead (a μ θ η : ℝ) (N n : ℕ)
    (ha : 0≤a) (ha' : a≤3) (hμ : μ=1+Real.exp (-μ)) (hN : 0<N) (hn : 0<n)
    (hθ : |θ|≤1/12) (hη : |η|≤1/12) (hηU : η≤3/64)
    (hscaled₀ : |(1-η)*a|≤3) (hscaled₁ : |(1-θ)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T₁ := ((t+1:ℕ):ℝ)
    let y := saddleMean a θ
    let r := T₁*y
    let f := R41_referenceDensity a (t+1) r
    let Q := 1-R43_leftPrimitive (R41_referenceDensity a (t+1)) r
    let b := actionMean a-a
    let v := tiltedVariance a 0+b^2
    let q := 1-θ
    let A := (actionMGF a η^t*weightExp (-η*r)).toReal
    let B₁ := A*R36_predecessorCurvatureSize a η N n
    let B₂ := A*R36_predecessorThirdSize a η N n
    let e₀ := (8*B₂*Real.exp (a/8)*R41_doobMomentPolyConst+(|b| *B₁+(v/2)*B₂)*
      (8*R41_doobMomentPolyConst+a*Real.exp (a/16)))/f
    let d := (R36_signedLaplaceConst/T₁)*(1/q^2+1/q^3)
    let e₁ := |θ|/q+d
    let e₂ := θ^2/q+1/(N:ℝ)+d
    let K := fun c => ∫ z,(referencePayoff a N t (r-z)).toReal ∂incrementLaw c
    r=(t:ℝ)*saddleMean a η →
    |deriv K a-actionP a*(f*(y-(2*a-actionMean a))/2+b*Q/N)|≤
      actionP a*f*(e₀+|b| *e₁+(v/2)*e₂+(43*θ^2+b^2*|θ|)/2) := by
  intro t T₁ y r f Q b v q A B₁ B₂ e₀ d e₁ e₂ K hr
  let pay₀ := fun x => (referencePayoff a N t x).toReal
  let pay₁ := fun x => (referencePayoff a N (t+1) x).toReal
  let R := R36_exponentialBackward (R41_referenceDensity a (t+1)) r
  have ha0 : |a|≤3 := by rwa [abs_of_nonneg ha]
  have hη1 : η<1 := by linarith only [(abs_le.mp hη).2]
  have hθ1 : θ<1 := by linarith only [(abs_le.mp hθ).2]
  have hq : 0 < q := sub_pos.mpr hθ1
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hV : 0≤v := by
    unfold v tiltedVariance
    have h := tiltedActionP_nonneg a 0
    have h' := sub_nonneg.mpr (tiltedActionP_le_one a 0)
    positivity
  have hov : (t:ℝ)≤T₁ := by unfold T₁; exact_mod_cast (show t≤t+1 by omega)
  have eT : n+1+16=t+1 := by unfold t; omega
  have hCut₁ : (16:ℝ)^6≤((n+1+16:ℕ):ℝ) := by rw [eT]; exact hCut.trans hov
  have hSkew₁ : (43:ℝ)^2≤((n+1+16:ℕ):ℝ) := by rw [eT]; exact hSkew.trans hov
  have hErr₁ : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+1+16:ℕ):ℝ) := by
    rw [eT]
    exact hErr.trans (mul_le_mul_of_nonneg_left hov (by positivity [Real.pi_pos,halfNormalFloor_pos]))
  obtain ⟨hf,hQ₀,hQ₁,hD,hdQ,hScore,hLap⟩ := R36_actual_reference_saddle_jets a μ θ N (n+1)
    ha hμ hN hθ hscaled₁ hCut₁ hSkew₁ hErr₁
  simp only [eT] at hf hD hLap
  change 0 < f at hf
  change -deriv pay₁ r=R+Q/(N:ℝ) at hD
  change |R/f-1/q|≤d at hLap
  have hR : |R-f/q|≤f*d := by
    have e : (R/f-1/q)*f=R-f/q := by field_simp [hf.ne',hq.ne'] <;> ring
    rw [← e,abs_mul,abs_of_pos hf]
    exact (mul_le_mul_of_nonneg_right hLap hf.le).trans_eq (mul_comm _ _)
  have hR₁ : |R-f|≤f*e₁ := by
    rw [show R-f=(R-f/q)+(θ/q)*f by unfold q; field_simp [sub_ne_zero.mpr hθ1.ne'] <;> ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_div,abs_of_pos hq,abs_of_pos hf]
    exact (add_le_add hR le_rfl).trans_eq (by unfold e₁; ring)
  have hSecond := (R36_reference_actual_derivatives a μ ha hμ hN (t:=t+1)
    (by unfold t; omega) r).2.deriv
  change deriv (deriv pay₁) r=R-(1-1/(N:ℝ))*f at hSecond
  have hR₂ : |deriv (deriv pay₁) r-θ*f|≤f*e₂ := by
    rw [hSecond,show R-(1-1/(N:ℝ))*f-θ*f=(R-f/q)+(θ^2/q+1/(N:ℝ))*f by
      unfold q; field_simp [sub_ne_zero.mpr hθ1.ne',hN'.ne'] <;> ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤θ^2/q+1/(N:ℝ)),abs_of_pos hf]
    exact (add_le_add hR le_rfl).trans_eq (by unfold e₂; ring)
  obtain ⟨hC, h₁⟩ := R36_small_reference_curvature a μ η N n ha hμ hN hn hη hηU hscaled₀ hCut hSkew hErr
  obtain ⟨hJ, h₂⟩ := R36_small_reference_third a μ η N n ha hμ hN hn hη hηU hscaled₀ hCut hSkew hErr
  have hC' : 0≤R36_predecessorCurvatureSize a η N n := hC
  have hJ' : 0≤R36_predecessorThirdSize a η N n := hJ
  have hB₁ : 0≤B₁ := mul_nonneg hA hC'
  have hB₂ : 0≤B₂ := mul_nonneg hA hJ'
  have HV (x : ℝ) (hx : x≤r) :
      |deriv (deriv pay₀) x|≤B₁*Real.exp ((1/16:ℝ)*(r-x)) := by
    have hh := h₁ (r-x) (sub_nonneg.mpr hx)
    change |deriv (deriv pay₀) ((t:ℝ)*saddleMean a η-(r-x))|≤
      R36_predecessorCurvatureSize a η N n*(actionMGF a η^t*weightExp (-η*((t:ℝ)*saddleMean a η))).toReal*
        Real.exp ((r-x)/16) at hh
    rw [← hr,sub_sub_cancel] at hh
    exact hh.trans_eq (by unfold B₁ A; rw [show (r-x)/16=(1/16:ℝ)*(r-x) by ring]; ring)
  have HT (x : ℝ) (hx : x≤r) : ∃ d, HasDerivAt (deriv (deriv pay₀)) d x ∧
      |d|≤B₂*Real.exp ((1/16:ℝ)*(r-x)) := by
    obtain ⟨dd,hd,hb⟩ := h₂ (r-x) (sub_nonneg.mpr hx)
    change HasDerivAt (deriv (deriv pay₀)) dd ((t:ℝ)*saddleMean a η-(r-x)) at hd
    rw [← hr,sub_sub_cancel] at hd
    change |dd|≤R36_predecessorThirdSize a η N n*
        (actionMGF a η^t*weightExp (-η*((t:ℝ)*saddleMean a η))).toReal*Real.exp ((r-x)/16) at hb
    rw [← hr] at hb
    exact ⟨dd,hd,hb.trans_eq (by unfold B₂ A; rw [show (r-x)/16=(1/16:ℝ)*(r-x) by ring]; ring)⟩
  have H := R36_reference_action_expansion_on_next_layer a μ ha ha' hμ hN (t:=t) (by unfold t; omega)
    r B₁ B₂ hB₁ hB₂ HV HT
  have hV' : |deriv K a-actionP a*(b*(-deriv pay₁ r)+(v/2)*deriv (deriv pay₁) r)|≤actionP a*f*e₀ := by
    have eq : -b*deriv pay₁ r=b*(-deriv pay₁ r) := by ring
    change |deriv K a-actionP a*(-b*deriv pay₁ r+(v/2)*deriv (deriv pay₁) r)|≤_ at H
    rw [eq] at H
    exact H.trans_eq (by unfold e₀ b v; field_simp [hf.ne'] <;> ring)
  exact R36_reference_action_leading_scalar (actionP_pos a) hf hV rfl rfl hD hR₁ hR₂
    (R36_signed_saddle_mean_linear_error a θ ha0 hθ) hV'

#print axioms R36_matched_reference_action_lead
end StrongMaximalEndpoint
