import StrongMaximal.ChangedActionPhasePhysical

open MeasureTheory Set Filter
namespace StrongMaximalEndpoint
open scoped ENNReal

/-- The actual finite terminal mass, not an infinite-terminal surrogate,
has the inverse-mass error used in R41 (15). -/
theorem R41_terminal_inverse_mass_error {N : ℕ} (hN : 0 < N)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) :
    |(terminalTiltMoment N 0 θ)⁻¹-θ*(1-θ)| ≤ 1/(N:ℝ) := by
  let u := θ*(1-θ)
  let v := (N:ℝ)*θ^2
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hu : 0 < u := mul_pos hθ0 (sub_pos.mpr hθ)
  have hv : 0 < v := mul_pos hN' (sq_pos_of_ne_zero hθ0.ne')
  have hvu : 0 < v+u := add_pos hv hu
  rw [terminalTiltMass_exact N hθ0 hθ]
  change |(1/u+1/v)⁻¹-u| ≤ _
  have h : (1/u+1/v)⁻¹-u = -u^2/(v+u) := by
    have H : 1/u+1/v = (v+u)/(u*v) := by field_simp [hu.ne',hv.ne'] <;> ring
    rw [H,inv_div]
    field_simp [hvu.ne']
    <;> ring
  rw [h,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos hvu]
  apply (div_le_div_iff₀ hvu hN').2
  have hsq : (1-θ)^2 ≤ 1 := by
    have hf : 0 ≤ 1-θ := sub_nonneg.mpr hθ.le
    nlinarith only [mul_le_mul_of_nonneg_left (show 1-θ ≤ 1 by linarith) hf,hθ0]
  calc
    u^2*(N:ℝ) = v*(1-θ)^2 := by unfold u v <;> ring
    _ ≤ v*1 := mul_le_mul_of_nonneg_left hsq hv.le
    _ ≤ 1*(v+u) := by linarith [hu]

/-- Quadratic control around zero retaining the actual first derivative.
Replacing the center derivative by the spatial first-derivative supremum
would lose the half-power needed in the Mills value estimate. -/
theorem R41_quadratic_center_control {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (B : ℝ)
    (hB : ∀ u, |iteratedDeriv 2 f u| ≤ B) (x : ℝ) :
    |f x-f 0| ≤ |deriv f 0| *|x| + (B/2)*|x|^2 := by
  by_cases hx : x=0
  · subst x; simp
  have hp : taylorWithinEval f 1 (uIcc 0 x) 0 x = f 0+deriv f 0*x := by
    rw [taylorWithinEval_succ,taylor_within_zero_eval]
    have he : iteratedDerivWithin 1 f (uIcc 0 x) 0 = iteratedDeriv 1 f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx))
        (hf.of_le (by norm_num)).contDiffAt left_mem_uIcc
    rw [he,iteratedDeriv_one]
    norm_num [smul_eq_mul]
    ring
  obtain ⟨u,_,hU⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) (Ne.symm hx) hf.contDiffOn
  rw [hp] at hU
  have hRem : |f x-f 0-deriv f 0*x| ≤ (B/2)*|x|^2 := by
    rw [show f x-f 0-deriv f 0*x = f x-(f 0+deriv f 0*x) by ring, hU]
    norm_num [Nat.factorial,abs_div,abs_mul,abs_pow]
    calc
      _ ≤ (B*x^2)/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hB u) (sq_nonneg x)) (by norm_num)
      _ = _ := by ring
  have ht := abs_add_le (deriv f 0*x) (f x-f 0-deriv f 0*x)
  rw [show deriv f 0*x+(f x-f 0-deriv f 0*x) = f x-f 0 by ring,abs_mul] at ht
  exact ht.trans (add_le_add le_rfl hRem)

theorem R41_terminal_quadratic_center (N : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1)
    {f : ℝ → ℝ} (hf : Continuous f) {A B : ℝ}
    (hAB : ∀ u, |f (-u)-f 0| ≤ A*|u|+B*|u|^2) :
    |(∫ u : ℝ, (terminalTiltWeight N θ u).toReal * f (-u)) - terminalTiltMoment N 0 θ*f 0| ≤
      A*terminalTiltMoment N 1 θ+B*terminalTiltMoment N 2 θ := by
  let w := fun u : ℝ => (terminalTiltWeight N θ u).toReal
  let g := fun u : ℝ => w u*(f (-u)-f 0)
  let m₁ := fun u : ℝ => |u| *w u
  let m₂ := fun u : ℝ => |u|^2*w u
  have hW : Integrable w := terminalTiltWeight_toReal_integrable N hθ0 hθ
  have hM₁ : Integrable m₁ := by simpa only [pow_one] using terminalTiltMoment_integrable N 1 hθ0 hθ
  have hM₂ : Integrable m₂ := terminalTiltMoment_integrable N 2 hθ0 hθ
  have hA : Integrable (fun u => A*m₁ u) := hM₁.const_mul A
  have hB : Integrable (fun u => B*m₂ u) := hM₂.const_mul B
  have hDom (u : ℝ) : ‖g u‖ ≤ A*m₁ u+B*m₂ u := by
    unfold g m₁ m₂
    rw [norm_mul,Real.norm_eq_abs (w u),Real.norm_eq_abs (f (-u)-f 0),
      abs_of_nonneg (show 0 ≤ w u from ENNReal.toReal_nonneg)]
    exact (mul_le_mul_of_nonneg_left (hAB u) ENNReal.toReal_nonneg).trans_eq (by ring)
  have hG : Integrable g := (hA.add hB).mono'
    (hW.aestronglyMeasurable.mul (((hf.comp continuous_neg).sub continuous_const).aestronglyMeasurable))
    (Eventually.of_forall hDom)
  have hFInt : Integrable (fun u : ℝ => w u*f (-u)) := by
    refine (hG.add (hW.mul_const (f 0))).congr (Eventually.of_forall fun u => ?_)
    change w u*(f (-u)-f 0)+w u*f 0 = w u*f (-u)
    ring
  have hEq : (∫ u, g u) = (∫ u, w u*f (-u))-terminalTiltMoment N 0 θ*f 0 := by
    unfold g
    simp_rw [mul_sub]
    rw [integral_sub hFInt (hW.mul_const _),integral_mul_const]
    simp [terminalTiltMoment,w]
  rw [← hEq,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ u, A*m₁ u+B*m₂ u := integral_mono hG.norm (hA.add hB) hDom
    _ = _ := by rw [integral_add hA hB,integral_const_mul,integral_const_mul]; simp [m₁,m₂,terminalTiltMoment,w]

#print axioms R41_terminal_inverse_mass_error
#print axioms R41_quadratic_center_control
#print axioms R41_terminal_quadratic_center
end StrongMaximalEndpoint
