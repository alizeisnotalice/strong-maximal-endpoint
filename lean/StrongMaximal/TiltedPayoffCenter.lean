import StrongMaximal.TiltedPayoffConcreteDerivatives
import StrongMaximal.TiltedDensityCenterParity

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ENNReal

theorem terminal_weighted_center_approx (N : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : ℝ → ℝ} (hF : Continuous f) {M : ℝ} (hM : ∀ u, |f (-u)-f 0| ≤ M*|u|) :
    |(∫ u : ℝ, (terminalTiltWeight N θ u).toReal * f (-u)) - terminalTiltMoment N 0 θ * f 0| ≤
      M*terminalTiltMoment N 1 θ := by
  let w := fun u : ℝ => (terminalTiltWeight N θ u).toReal
  let g := fun u : ℝ => w u*(f (-u)-f 0)
  let h := fun u : ℝ => |u| *w u
  have hW : Integrable w := terminalTiltWeight_toReal_integrable N hθ0 hθ1
  have hH : Integrable h := by simpa only [pow_one] using terminalTiltMoment_integrable N 1 hθ0 hθ1
  have hGm : AEStronglyMeasurable g volume :=
    hW.aestronglyMeasurable.mul (((hF.comp continuous_neg).sub continuous_const).aestronglyMeasurable)
  have hDom (u : ℝ) : ‖g u‖ ≤ M*h u := by
    unfold g h
    rw [norm_mul, Real.norm_eq_abs (w u), Real.norm_eq_abs (f (-u)-f 0),
      abs_of_nonneg (show 0 ≤ w u from ENNReal.toReal_nonneg)]
    exact (mul_le_mul_of_nonneg_left (hM u) ENNReal.toReal_nonneg).trans_eq (by ring)
  have hG : Integrable g := (hH.const_mul M).mono' hGm (Eventually.of_forall hDom)
  have hFInt : Integrable (fun u : ℝ => w u*f (-u)) := by
    refine (hG.add (hW.mul_const (f 0))).congr (Eventually.of_forall fun u => ?_)
    change w u*(f (-u)-f 0)+w u*f 0 = w u*f (-u)
    ring
  have hEq : (∫ u, g u) = (∫ u, w u*f (-u))-terminalTiltMoment N 0 θ*f 0 := by
    unfold g
    simp_rw [mul_sub]
    rw [integral_sub hFInt (hW.mul_const _), integral_mul_const]
    simp [terminalTiltMoment,w]
  rw [← hEq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ u, M*h u := integral_mono hG.norm (hH.const_mul M) hDom
    _ = _ := by rw [integral_const_mul]; simp [h,terminalTiltMoment,w]

theorem normalizedTiltedPayoff_center_shift_error (a θ : ℝ) {N k : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hθ0 : 0 < θ) (hθ : θ < 1) (n j : ℕ)
    (hj : j+1 ≤ n) (hd : ContDiff ℝ n (actualCenteredTiltedDensity a θ k)) (B : ℕ → ℝ)
    (hB : ∀ i ≤ n, ∀ x, |iteratedDeriv i (actualCenteredTiltedDensity a θ k) x| ≤ B i) :
    let D := (centeredWeightedPayoff a θ N (k+2) 0).toReal
    |iteratedDeriv j (normalizedTiltedPayoff a θ N (k+1)) 0 -
      terminalTiltMoment N 0 θ * iteratedDeriv j (actualCenteredTiltedDensity a θ k) 0/D| ≤
        B (j+1)*terminalTiltMoment N 1 θ/D := by
  let f := iteratedDeriv j (actualCenteredTiltedDensity a θ k)
  let D := (centeredWeightedPayoff a θ N (k+2) 0).toReal
  have hj' : j ≤ n := by omega
  have hF : Continuous f := hd.continuous_iteratedDeriv j (by exact_mod_cast hj')
  have hfd : Differentiable ℝ f := hd.differentiable_iteratedDeriv j (by exact_mod_cast (show j < n by omega))
  have hL (u : ℝ) : |f (-u)-f 0| ≤ B (j+1)*|u| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s:=(univ:Set ℝ))
      (fun x _ => hfd x) (fun x _ => show ‖deriv f x‖ ≤ B (j+1) by
        rw [← iteratedDeriv_succ, Real.norm_eq_abs]; exact hB (j+1) hj x)
      convex_univ (mem_univ 0) (mem_univ (-u))
    simpa [Real.norm_eq_abs] using h
  have hC := terminal_weighted_center_approx N hθ0 hθ hF hL
  have he := (normalizedTiltedPayoff_spatial_deriv a θ N hk hθ0 hθ n hd B hB).2 j hj' 0
  simp only [zero_sub] at he
  change |_ - terminalTiltMoment N 0 θ * f 0/D| ≤ _
  rw [he, ← sub_div,abs_div,abs_of_nonneg ENNReal.toReal_nonneg]
  exact div_le_div_of_nonneg_right hC ENNReal.toReal_nonneg

#print axioms terminal_weighted_center_approx
#print axioms normalizedTiltedPayoff_center_shift_error

/-- First Taylor coefficient after Gaussian parity cancellation. The
explicit shift penalty is the actual first absolute terminal moment. -/
theorem normalizedTiltedPayoff_first_center_parity (a θ : ℝ) {N : ℕ}
    (hN : 0 < N) (p : ℕ) (hp : 1 ≤ p)
    (ha : |a| ≤ 3) (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) :
    let n := p+3
    let s := tiltedStandardDeviation a θ n
    let h := terminalTiltMoment N 0 θ
    let D := (centeredWeightedPayoff a θ N (p+4) 0).toReal
    let A := deriv (normalizedTiltedPayoff a θ N n) 0
    |A + h/D * (tiltedSkewness a θ n * edgeG 0/(2*s^2))| ≤
      ((actualTiltedOrderBudget a θ (p-1) 2/(2*Real.pi*s^3))*terminalTiltMoment N 1 θ
        + h*(tiltedOrderBudget a θ p 1/(2*Real.pi*s^2)))/D := by
  let s := tiltedStandardDeviation a θ (p+3)
  let D := (centeredWeightedPayoff a θ N (p+4) 0).toReal
  let h := terminalTiltMoment N 0 θ
  let a₀ := tiltedSkewness a θ (p+3) * edgeG 0/(2*s^2)
  let g := actualCenteredTiltedDensity a θ (p+2)
  let A := deriv (normalizedTiltedPayoff a θ N (p+3)) 0
  let B := fun j : ℕ => actualTiltedOrderBudget a θ (p+3-(j+2)) j/(2*Real.pi*s^(j+1))
  have hθ1 : θ < 1 := by linarith
  have hd := (actualCenteredTiltedDensity_higher_bound a θ p 2 (by omega) ha hθ0.le hθ).1
  have hBs : ∀ i ≤ 2, ∀ x, |iteratedDeriv i g x| ≤ B i := by
    intro i hi
    exact (actualCenteredTiltedDensity_higher_bound a θ p i (by omega) ha hθ0.le hθ).2
  have hC := normalizedTiltedPayoff_center_shift_error a θ hN (show 0 < p+2 by omega) hθ0 hθ1
    2 1 le_rfl hd B hBs
  simp only [iteratedDeriv_one] at hC
  have hParity := actualCenteredTiltedDensity_center_first a θ p ha hθ0.le hθ
  have hmass : 0 ≤ h := by
    unfold h
    rw [terminalTiltMass_exact N hθ0 hθ1]
    positivity
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hC' : |A-h*deriv g 0/D| ≤ B 2*terminalTiltMoment N 1 θ/D := hC
  change |A+h/D*a₀| ≤ _
  have hDecomp : A+h/D*a₀ = (A-h*deriv g 0/D)+(h/D)*(deriv g 0+a₀) := by ring
  rw [hDecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (div_nonneg hmass hD0)]
  have H := add_le_add hC' (mul_le_mul_of_nonneg_left hParity (div_nonneg hmass hD0))
  refine H.trans_eq ?_
  have hp' : p+3-(2+2)=p-1 := by omega
  simp only [B,hp']
  ring

#print axioms normalizedTiltedPayoff_first_center_parity
end StrongMaximalEndpoint
