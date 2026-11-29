import StrongMaximal.ChangedActionR36SpatialMultiplyJet

namespace StrongMaximalEndpoint
open scoped ENNReal

theorem R36_signed_centered_spatial_bounds (a θ : ℝ) {p : ℕ} (hp : 9≤p)
    (ha : |(1-θ)*a|≤3) (ht : θ<1) (j : ℕ) (hj : j≤2) (x : ℝ) :
    let S := tiltedStandardDeviation ((1-θ)*a) 0 (p+3)
    let g := actualCenteredTiltedDensity a θ (p+2)
    ContDiff ℝ j g ∧ |iteratedDeriv j g x|≤(1-θ)^(j+1)*(R41_densityConst j/S^(j+1)) := by
  intro S g
  let b := (1-θ)*a
  let s := 1-θ
  let g₀ := actualCenteredTiltedDensity b 0 (p+2)
  have hG : ContDiff ℝ j g₀ :=
    (actualCenteredTiltedDensity_higher_bound b 0 p j (by omega) ha le_rfl (by norm_num)).1
  have hk : 0 < p+2 := by omega
  refine ⟨R43_signed_centered_smooth a θ hk ht hG,?_⟩
  have e := R43_signed_centered_deriv_rescale a θ x hk ht hG
  change iteratedDeriv j g x=_ at e
  rw [e,abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.le) _)]
  exact mul_le_mul_of_nonneg_left (R41_density_uniform b 0 hp ha le_rfl (by norm_num) j (by omega) (s*x))
    (pow_nonneg (sub_nonneg.mpr ht.le) _)

set_option maxHeartbeats 2200000 in
theorem R36_signed_physical_density_second (a θ : ℝ) {p : ℕ} (hp : 9≤p)
    (ha : |(1-θ)*a|≤3) (ht : θ<1) (w : ℝ) :
    let t := p+3
    let S := tiltedStandardDeviation ((1-θ)*a) 0 t
    let r := (t:ℝ)*saddleMean a θ
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    let f := R41_referenceDensity a t
    let b := 1-θ
    ∃ q, HasDerivAt (deriv f) q (r-w) ∧
      |q|≤A*Real.exp (θ*w)*(b^3*(R41_densityConst 2/S^3)+
        2*|θ| *(b^2*(R41_densityConst 1/S^2))+θ^2*(b*(R41_densityConst 0/S))) := by
  intro t S r A f b
  let g := actualCenteredTiltedDensity a θ (p+2)
  have hk : 0<p+2 := by omega
  have he : f=R41_physicalDensity a 0 (p+2) := by unfold f t; cases p <;> rfl
  rw [R41_physicalDensity_independent a 0 θ (by norm_num) ht hk] at he
  have e : f = R36_exponential_spatial_shift g A θ r := by
    rw [he]
    funext x
    unfold R41_physicalDensity R36_exponential_spatial_shift
    have hS : ((p+2+1:ℕ):ℝ)*saddleMean a θ=r := rfl
    rw [hS,show -θ*x = -θ*r+(-θ*(x-r)) by ring,← weightExp_mul,← mul_assoc,ENNReal.toReal_mul]
    rw [show (weightExp (-θ*(x-r))).toReal=Real.exp (-θ*(x-r)) from ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have h2 := R36_signed_centered_spatial_bounds a θ hp ha ht 2 (by decide) (-w)
  have hg : Differentiable ℝ g := h2.1.differentiable (by norm_num)
  have hg₂ := h2.1.differentiable_deriv_two
  have d := R36_exponential_spatial_shift_second g A θ r (r-w) _ hg (hg₂ (r-w-r)).hasDerivAt
  rw [← e,show r-w-r= -w by ring,show -θ*(-w)=θ*w by ring] at d
  refine ⟨_,d,?_⟩
  have hA : 0≤A*Real.exp (θ*w) := mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
  rw [abs_mul,abs_of_nonneg hA]
  apply mul_le_mul_of_nonneg_left _ hA
  have h₀ := (R36_signed_centered_spatial_bounds a θ hp ha ht 0 (by decide) (-w)).2
  have h₁ := (R36_signed_centered_spatial_bounds a θ hp ha ht 1 (by decide) (-w)).2
  have h₂ := h2.2
  simp only [iteratedDeriv_zero,iteratedDeriv_one,iteratedDeriv_succ,Function.comp_apply,
    show (2:ℕ)+1=3 by decide,show (1:ℕ)+1=2 by decide,zero_add,pow_one] at h₀ h₁ h₂
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  rw [abs_mul (2*θ),abs_mul (2:ℝ),abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul (θ^2),
    abs_of_nonneg (sq_nonneg θ)]
  exact add_le_add (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (mul_le_mul_of_nonneg_left h₀ (sq_nonneg θ))

#print axioms R36_signed_physical_density_second
end StrongMaximalEndpoint
