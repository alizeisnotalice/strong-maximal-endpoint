import StrongMaximal.ChangedActionR36SmallReferenceCurvature

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

theorem R36_shifted_center_derivative_increment (g : ℝ→ℝ) (hg : ContDiff ℝ 2 g)
    {E : ℝ} (hb : ∀ x, |iteratedDeriv 2 g x|≤E) (x : ℝ) :
    |deriv g x-deriv g 0|≤E*|x| := by
  have hgd := hg.differentiable_deriv_two
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_:x∈(univ:Set ℝ)) => hgd x)
    (fun x (_:x∈(univ:Set ℝ)) => by
      rw [Real.norm_eq_abs]
      have h := hb x
      simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero,Function.comp_apply,
        show (2:ℕ)=1+1 by decide] using h)
    (convex_univ : Convex ℝ (univ:Set ℝ)) (mem_univ (0:ℝ)) (mem_univ x)
  simpa only [Real.norm_eq_abs,sub_zero] using H

set_option maxHeartbeats 1800000 in
theorem R36_signed_physical_score_shift (a θ : ℝ) (n : ℕ)
    (hθ : |θ|≤1/12) (hscaled : |(1-θ)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) (z : ℝ) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a θ
    let f := R41_referenceDensity a t
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    |deriv f (r-z)+θ*f (r-z)| ≤
      A*Real.exp (θ*z)/(T*Real.sqrt T)*(2*R41_centerConst 1+2*R41_densityConst 2*|z|) := by
  intro t T r f A
  let g := actualCenteredTiltedDensity a θ (n+15)
  let M := A*Real.exp (θ*z)
  let K := T*Real.sqrt T
  let D := 2*R41_centerConst 1
  let E := 2*R41_densityConst 2
  have ht : θ<1 := by linarith only [(abs_le.mp hθ).2]
  have hM : 0 ≤ M := mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
  obtain ⟨hg,hFloor,h₁,h₂⟩ := R36_both_signed_centered_bounds a θ n hθ hscaled hCut hSkew hErr
  have efun : f=R36_exponential_spatial_shift g A θ r := by
    funext x
    have h := R36_actual_density_shift_signed a θ (k:=n+15) (by omega) ht (r-x)
    simp only [show n+15+1=n+16 by omega] at h
    change f (r-(r-x))=A*Real.exp (θ*(r-x))*g (-(r-x)) at h
    unfold R36_exponential_spatial_shift
    rw [sub_sub_cancel,show θ*(r-x)= -θ*(x-r) by ring,show -(r-x)=x-r by ring] at h
    exact h
  have hx : r-z-r= -z := by ring
  have hg' : HasDerivAt g (deriv g (-z)) (r-z-r) := hx.symm ▸ (hg.differentiable (by norm_num) (-z)).hasDerivAt
  have h := (R36_exponential_spatial_shift_first g A θ r (r-z) _ hg').deriv
  rw [← efun,hx,show -θ*(-z)=θ*z by ring] at h
  have hh : f (r-z)=M*g (-z) := R36_actual_density_shift_signed a θ (k:=n+15) (by omega) ht z
  rw [h,hh]
  have e : M*(deriv g (-z)-θ*g (-z))+θ*(M*g (-z))=M*deriv g (-z) := by ring
  change |M*(deriv g (-z)-θ*g (-z))+θ*(M*g (-z))|≤_
  rw [e,abs_mul,abs_of_nonneg hM]
  have hdiff := R36_shifted_center_derivative_increment g hg h₂ (-z)
  rw [abs_neg] at hdiff
  have hd : |deriv g (-z)|≤D/K+(E/K)*|z| := by
    refine (show |deriv g (-z)|=|(deriv g (-z)-deriv g 0)+deriv g 0| by rw [sub_add_cancel]).le.trans ?_
    exact (abs_add_le _ _).trans ((add_le_add hdiff h₁).trans_eq (by unfold E D K; ring))
  exact (mul_le_mul_of_nonneg_left hd hM).trans_eq (by unfold E D K M; ring)

#print axioms R36_signed_physical_score_shift
end StrongMaximalEndpoint
