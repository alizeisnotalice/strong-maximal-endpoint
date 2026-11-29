import StrongMaximal.ChangedActionR36ReferenceSaddleJets

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ContDiff ENNReal

theorem R36_laplace_shifted_quadratic_error {q : ℝ} (hq : 0 < q)
    (g : ℝ→ℝ) (hg : ContDiff ℝ 2 g) {D E : ℝ}
    (hD : |deriv g 0|≤D) (hE : 0≤E)
    (h₂ : ∀ x, |iteratedDeriv 2 g x|≤E) (y : ℝ) :
    |(∫ u : ℝ in Ioi 0,Real.exp (-q*u)*g (y-u))-(1/q)*g y|≤
      (D+E*|y|)*(1/q^2)+(E/2)*(2/q^3) := by
  let G := fun x => g (x+y)
  have hG : ContDiff ℝ 2 G := hg.comp ((contDiff_id).add contDiff_const)
  have hgd := hg.differentiable_deriv_two
  have hL : |deriv g y-deriv g 0|≤E*|y| := by
    have H := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x (_:x∈(univ:Set ℝ)) => hgd x)
      (fun x (_:x∈(univ:Set ℝ)) => by
        rw [Real.norm_eq_abs]
        have h := h₂ x
        simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero,Function.comp_apply,
          show (2:ℕ)=1+1 by decide] using h)
      (convex_univ : Convex ℝ (univ:Set ℝ)) (mem_univ (0:ℝ)) (mem_univ y)
    simpa only [Real.norm_eq_abs,sub_zero] using H
  have e : |deriv G 0|≤D+E*|y| := by
    unfold G
    rw [deriv_comp_add_const,zero_add]
    refine (show |deriv g y|=|(deriv g y-deriv g 0)+deriv g 0| by rw [sub_add_cancel]).le.trans ?_
    exact (abs_add_le _ _).trans (by linarith only [hL,hD])
  have hG₂ (x : ℝ) : |iteratedDeriv 2 G x|≤E := by
    unfold G
    rw [iteratedDeriv_comp_add_const]
    exact h₂ (x+y)
  have H := R43_laplace_quadratic_error hq G hG e hE hG₂
  simpa only [G,zero_add,show ∀ u : ℝ,-u+y=y-u by intro u; ring] using H

set_option maxHeartbeats 2000000 in
theorem R36_actual_signed_shifted_laplace_error (a θ : ℝ) (n : ℕ)
    (hθ : |θ|≤1/12) (hscaled : |(1-θ)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) (z : ℝ) (hz : 0≤z) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a θ
    let f := R41_referenceDensity a t
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    let q := 1-θ
    |R36_exponentialBackward f (r-z)-f (r-z)/q| ≤
      A*Real.exp (θ*z)/(T*Real.sqrt T)*
        ((2*R41_centerConst 1+2*R41_densityConst 2*z)*(1/q^2)+2*R41_densityConst 2/q^3) := by
  intro t T r f A q
  let g := actualCenteredTiltedDensity a θ (n+15)
  let H := A*Real.exp (θ*z)
  let D := 2*R41_centerConst 1/(T*Real.sqrt T)
  let E := 2*R41_densityConst 2/(T*Real.sqrt T)
  have ht : θ<1 := by linarith only [(abs_le.mp hθ).2]
  have hq : 0 < q := sub_pos.mpr ht
  have hH : 0 ≤ H := mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
  have hE : 0≤E := by unfold E R41_densityConst T; positivity [Real.pi_pos]
  obtain ⟨hg,hFloor,h₁,h₂⟩ := R36_both_signed_centered_bounds a θ n hθ hscaled hCut hSkew hErr
  have e (u : ℝ) : f (r-u)=A*Real.exp (θ*u)*g (-u) := by
    have H := R36_actual_density_shift_signed a θ (k:=n+15) (by omega) ht u
    simpa only [show n+15+1=n+16 by omega,t,T,r,f,A,g] using H
  have ew : R36_exponentialBackward f (r-z)=H*(∫ u : ℝ in Ioi 0,Real.exp (-q*u)*g (-z-u)) := by
    rw [R43_backward_as_left_shift,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [show r-z-u=r-(z+u) by ring,e (z+u),show θ*(z+u)=θ*z+θ*u by ring,Real.exp_add]
    unfold H
    rw [show -q*u= -u+θ*u by unfold q; ring,Real.exp_add,show -(z+u)=-z-u by ring]
    ring
  rw [ew,e z]
  change |H*(∫ u : ℝ in Ioi 0,Real.exp (-q*u)*g (-z-u))-H*g (-z)/q|≤_
  rw [show H*(∫ u : ℝ in Ioi 0,Real.exp (-q*u)*g (-z-u))-H*g (-z)/q=
    H*((∫ u : ℝ in Ioi 0,Real.exp (-q*u)*g (-z-u))-(1/q)*g (-z)) by ring,abs_mul,abs_of_nonneg hH]
  have h := R36_laplace_shifted_quadratic_error hq g hg (D:=D) (E:=E) h₁ hE h₂ (-z)
  rw [abs_neg,abs_of_nonneg hz] at h
  exact (mul_le_mul_of_nonneg_left h hH).trans_eq (by unfold H D E; ring)

#print axioms R36_actual_signed_shifted_laplace_error
end StrongMaximalEndpoint
