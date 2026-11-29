import StrongMaximal.ChangedActionR43PredecessorRelaxedSign

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ContDiff

theorem R43_shift_pair_quadratic (g : ℝ→ℝ) (B : ℝ) (hB : 0≤ B) (hg : ContDiff ℝ 2 g)
    (hb : ∀ x, |iteratedDeriv 2 g x|≤ B) (u x y : ℝ) :
    |g (x-u)-g (y-u)|≤(|deriv g 0|+B* |u|)*(|x|+ |y|)+(B/2)*(x^2+y^2) := by
  let D := deriv g
  have hD (z : ℝ) : HasDerivAt D (iteratedDeriv 2 g z) z := by
    have h := (hg.differentiable_iteratedDeriv 1 (by norm_num) z).hasDerivAt
    rw [← iteratedDeriv_succ] at h
    simpa only [iteratedDeriv_one] using h
  have HL := (convex_univ : Convex ℝ (univ:Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hD z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs]; exact hb z) (mem_univ (0:ℝ)) (mem_univ (-u))
  have hL : |deriv g (-u)-deriv g 0|≤ B* |u| := by
    simpa only [D,Real.norm_eq_abs,sub_zero,abs_neg] using HL
  have hD₀ : |deriv g (-u)|≤ |deriv g 0|+B* |u| := by
    have E := abs_add_le (deriv g (-u)-deriv g 0) (deriv g 0)
    rw [sub_add_cancel] at E
    linarith only [E,hL]
  let G := fun z : ℝ => g (z+(-u))
  have hGc : ContDiff ℝ 2 G := hg.comp (contDiff_id.add contDiff_const)
  have hGb (z : ℝ) : |iteratedDeriv 2 G z|≤ B := by
    unfold G
    rw [iteratedDeriv_comp_add_const]
    exact hb _
  have hDer : deriv G 0=deriv g (-u) := by
    rw [← iteratedDeriv_one,show G=(fun z : ℝ => g (z+(-u))) from rfl,iteratedDeriv_comp_add_const]
    simp only [iteratedDeriv_one,zero_add]
  have hshift (z : ℝ) : |g (z-u)-g (-u)|≤(|deriv g 0|+B* |u|)* |z|+(B/2)*z^2 := by
    have H := R41_quadratic_center_control hGc B hGb z
    rw [hDer,sq_abs] at H
    change |g (z+(-u))-g (0+(-u))|≤_ at H
    simp only [← sub_eq_add_neg,zero_sub] at H
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_right hD₀ (abs_nonneg z)) le_rfl)
  rw [show g (x-u)-g (y-u)=(g (x-u)-g (-u))-(g (y-u)-g (-u)) by ring]
  refine (abs_sub _ _).trans ((add_le_add (hshift x) (hshift y)).trans_eq (by ring))

/-- Exact integer-time convolution can be compared to a shifted previous
layer by using only two increment moments and spatial density bounds. -/
theorem R43_predecessor_density_expectation_shift (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g X : ℝ→ℝ) (B x u m₁ m₂ : ℝ) (hB : 0≤ B) (hg : ContDiff ℝ 2 g)
    (hb : ∀ y, |iteratedDeriv 2 g y|≤ B)
    (hgX : Integrable (fun z => g (X z-u)) μ)
    (hX₁ : Integrable (fun z => |X z|) μ) (hX₂ : Integrable (fun z => (X z)^2) μ)
    (hm₁ : (∫ z, |X z| ∂μ)≤ m₁) (hm₂ : (∫ z,(X z)^2 ∂μ)≤ m₂) :
    |g (x-u)-(∫ z,g (X z-u) ∂μ)|≤
      (|deriv g 0|+B* |u|)*(|x|+m₁)+(B/2)*(x^2+m₂) := by
  let D := |deriv g 0|+B* |u|
  let H := fun z : ℝ => D*(|x|+ |X z|)+(B/2)*(x^2+(X z)^2)
  let F := fun z : ℝ => g (x-u)-g (X z-u)
  have hF : Integrable F μ := (integrable_const _).sub hgX
  have hD : 0≤ D := by unfold D; positivity
  have hM : Integrable H μ :=
    (((integrable_const _).add hX₁).const_mul D).add (((integrable_const _).add hX₂).const_mul (B/2))
  have eqF : (∫ z,F z ∂μ)=g (x-u)-(∫ z,g (X z-u) ∂μ) := by
    unfold F
    rw [integral_sub (integrable_const _) hgX,integral_const,probReal_univ,one_smul]
  rw [← eqF,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hF.norm hM ?_).trans ?_)
  · filter_upwards with z
    rw [Real.norm_eq_abs]
    exact R43_shift_pair_quadratic g B hB hg hb u x (X z)
  have hI₁ : Integrable (fun z => D*(|x|+ |X z|)) μ :=
    ((integrable_const _).add hX₁).const_mul D
  have hI₂ : Integrable (fun z => (B/2)*(x^2+(X z)^2)) μ :=
    ((integrable_const _).add hX₂).const_mul (B/2)
  have hJ₁ : Integrable (fun z => |x|+ |X z|) μ := (integrable_const _).add hX₁
  have hJ₂ : Integrable (fun z => x^2+(X z)^2) μ := (integrable_const _).add hX₂
  unfold H
  rw [integral_add hI₁ hI₂,integral_const_mul,integral_const_mul,
    integral_add (f:=fun _ : ℝ => |x|) (integrable_const _) hX₁,
    integral_add (f:=fun _ : ℝ => x^2) (integrable_const _) hX₂,
    integral_const,integral_const,probReal_univ,one_smul,one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm₁) hD)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm₂) (by positivity))

#print axioms R43_shift_pair_quadratic
#print axioms R43_predecessor_density_expectation_shift
end StrongMaximalEndpoint
