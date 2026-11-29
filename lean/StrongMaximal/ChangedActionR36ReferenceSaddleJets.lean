import StrongMaximal.ChangedActionR36SignedLaplace
import StrongMaximal.ChangedActionR36SpatialMultiplyJet

namespace StrongMaximalEndpoint
open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 2500000 in
/-- Quantitative signed-saddle input for R35: the density score and
exponential convolution are calibrated against the true finite density. -/
theorem R36_actual_reference_saddle_jets (a μ θ : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ)) (hN : 0<N)
    (hθ : |θ|≤1/12) (hscaled : |(1-θ)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a θ
    let f := R41_referenceDensity a t
    let v := fun x => (referencePayoff a N t x).toReal
    let Q := 1-R43_leftPrimitive f r
    let R := R36_exponentialBackward f r
    0 < f r ∧ 0 ≤ Q ∧ Q≤1 ∧
    -deriv v r=R+Q/(N:ℝ) ∧ Q/(N:ℝ)≤ -deriv v r ∧
    |deriv f r/f r+θ|≤((2*R41_centerConst 1)/(halfNormalFloor/56))/T ∧
    |R/f r-1/(1-θ)|≤(R36_signedLaplaceConst/T)*(1/(1-θ)^2+1/(1-θ)^3) := by
  intro t T r f v Q R
  let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
  let g := actualCenteredTiltedDensity a θ (n+15)
  let S := Real.sqrt T
  let C := halfNormalFloor/56
  let D := 2*R41_centerConst 1
  have ht : θ<1 := by linarith only [(abs_le.mp hθ).2]
  have hT : 0 < T := by unfold T t; positivity
  have hS : 0 < S := Real.sqrt_pos.mpr hT
  have hC : 0 < C := by unfold C; positivity [halfNormalFloor_pos]
  have hD : 0 ≤ D := by unfold D R41_centerConst; positivity [Real.pi_pos]
  obtain ⟨hg,hFloor,hCenter,_⟩ := R36_both_signed_centered_bounds a θ n hθ hscaled hCut hSkew hErr
  have hG : 0<g 0 := (div_pos hC hS).trans_le hFloor
  have hA : 0 < A := ENNReal.toReal_pos (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a θ ht).ne')
    (weightExp_pos _).ne') (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a θ ht)) (weightExp_ne_top _))
  have e (x : ℝ) : f x=R36_exponential_spatial_shift g A θ r x := by
    have h := R36_actual_density_shift_signed a θ (k:=n+15) (by omega) ht (r-x)
    simp only [show n+15+1=n+16 by omega] at h
    change f (r-(r-x))=A*Real.exp (θ*(r-x))*g (-(r-x)) at h
    unfold R36_exponential_spatial_shift
    rw [sub_sub_cancel,show θ*(r-x)= -θ*(x-r) by ring,show -(r-x)=x-r by ring] at h
    exact h
  have ef : f r=A*g 0 := by rw [e r]; unfold R36_exponential_spatial_shift; simp
  have hf : 0 < f r := ef.symm ▸ mul_pos hA hG
  have hv := (R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) r).1.deriv
  change deriv v r=-R-Q/(N:ℝ) at hv
  have hQ0 : 0 ≤ Q := (R36_survival_le_actual_payoff a ha hN (t:=t) (by unfold t; omega) r).1
  have hQ1 : Q≤1 := by
    unfold Q R43_leftPrimitive
    exact sub_le_self _ (setIntegral_nonneg measurableSet_Iic (fun x _ => (R41_referenceDensity_bounds ha t x).1))
  have hR : 0 ≤ R := by
    unfold R R36_exponentialBackward
    apply mul_nonneg (Real.exp_nonneg _)
    exact setIntegral_nonneg measurableSet_Iic (fun x _ => mul_nonneg (Real.exp_nonneg _)
      ((R41_referenceDensity_bounds ha t x).1))
  refine ⟨hf,hQ0,hQ1,by rw [hv]; ring,by rw [hv]; linarith only [hR],?_,?_⟩
  · have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
    have hG₁ : HasDerivAt g (deriv g 0) (r-r) := by simpa only [sub_self] using (hdiff 0).hasDerivAt
    have h := (R36_exponential_spatial_shift_first g A θ r r _ hG₁).deriv
    have efun : f=R36_exponential_spatial_shift g A θ r := funext e
    rw [← efun,sub_self,mul_zero,Real.exp_zero,mul_one] at h
    rw [h,ef,mul_div_mul_left _ _ hA.ne']
    have hh : (deriv g 0-θ*g 0)/g 0+θ=deriv g 0/g 0 := by field_simp [hG.ne']; ring
    rw [hh,abs_div,abs_of_pos hG]
    change |deriv g 0|≤D/(T*S) at hCenter
    have hB : 0≤D/(T*S) := by positivity
    calc
      _ ≤ (D/(T*S))/g 0 := div_le_div_of_nonneg_right hCenter hG.le
      _ ≤ (D/(T*S))/(C/S) := div_le_div_of_nonneg_left hB (div_pos hC hS) hFloor
      _ = _ := by
        unfold C D
        field_simp [hT.ne',hS.ne',halfNormalFloor_pos.ne']
        <;> ring
  · have H := R36_laplace_at_signed_saddle a θ 1 n hθ hscaled ht hCut hSkew hErr
    unfold R
    rw [R43_backward_as_left_shift]
    simpa only [neg_one_mul] using H

#print axioms R36_actual_reference_saddle_jets
end StrongMaximalEndpoint
