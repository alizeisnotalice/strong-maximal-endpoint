import Mathlib.Analysis.Calculus.Taylor
import StrongMaximal.TiltedPayoffDerivativeBounds
import StrongMaximal.TiltedDensityDerivativeBounds

namespace StrongMaximalEndpoint
open scoped ENNReal

/-- Explicit, genuine derivatives of the finite payoff profile. Odd-order
bounds here do not yet use reference parity at the center. -/
theorem normalizedTiltedPayoff_actual_spatial_bounds (a θ : ℝ) {N : ℕ}
    (hN : 0 < N) (p n : ℕ) (hn : n+2 ≤ p+3)
    (ha : |a| ≤ 3) (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff (p+4))
    (hκ : |tiltedSkewness a θ (p+4)| ≤ 1)
    (hb : tiltedZeroBudget a θ (p+1) ≤ Real.pi*halfNormalFloor)
    (hwidth : θ⁻¹ ≤ tiltedStandardDeviation a θ (p+4)/2) :
    let s := tiltedStandardDeviation a θ (p+3)
    let d := Real.exp (-1)*halfNormalFloor / (2*θ*tiltedStandardDeviation a θ (p+4))
    ContDiff ℝ n (normalizedTiltedPayoff a θ N (p+3)) ∧
      ∀ j ≤ n, ∀ x,
        |iteratedDeriv j (normalizedTiltedPayoff a θ N (p+3)) x| ≤
          (1/(θ*(1-θ))+1/(N*θ^2))*
          (actualTiltedOrderBudget a θ (p+3-(j+2)) j/(2*Real.pi*s^(j+1)))/d := by
  let s := tiltedStandardDeviation a θ (p+3)
  let d := Real.exp (-1)*halfNormalFloor / (2*θ*tiltedStandardDeviation a θ (p+4))
  let B := fun j : ℕ => actualTiltedOrderBudget a θ (p+3-(j+2)) j/(2*Real.pi*s^(j+1))
  have hθ1 : θ < 1 := by linarith
  have hD : 0 < d := by
    unfold d halfNormalFloor
    have H := tiltedStandardDeviation_pos a θ (show 0 < p+4 by omega) hθ1
    positivity
  have hFloor : ENNReal.ofReal d ≤ centeredWeightedPayoff a θ N ((p+2)+2) 0 := by
    simpa [d, Nat.add_assoc] using centeredWeightedPayoff_normalization_floor a θ N (p+1) ha hθ0 hθ hL hκ hb hwidth
  have hbound : ∀ j ≤ n, ∀ x,
      |iteratedDeriv j (actualCenteredTiltedDensity a θ (p+2)) x| ≤ B j := by
    intro j hj
    exact (actualCenteredTiltedDensity_higher_bound a θ p j (by omega) ha hθ0.le hθ).2
  have hsmooth := (actualCenteredTiltedDensity_higher_bound a θ p n hn ha hθ0.le hθ).1
  exact ⟨(normalizedTiltedPayoff_spatial_deriv a θ N (by omega) hθ0 hθ1 n hsmooth B hbound).1,
    normalizedTiltedPayoff_spatial_deriv_le a θ hN (by omega) hθ0 hθ1 n hsmooth B hbound hD hFloor⟩

#print axioms normalizedTiltedPayoff_actual_spatial_bounds

open Set in
theorem uniform_cubic_taylor_remainder {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (C : ℝ) (hC : ∀ x, |iteratedDeriv 4 f x| ≤ C) (x : ℝ) :
    |f x-f 0-iteratedDeriv 1 f 0*x-iteratedDeriv 2 f 0/2*x^2-
      iteratedDeriv 3 f 0/6*x^3| ≤ C*|x|^4/24 := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : taylorWithinEval f 3 (uIcc 0 x) 0 x =
      f 0 + iteratedDeriv 1 f 0*x + iteratedDeriv 2 f 0/2*x^2 +
      iteratedDeriv 3 f 0/6*x^3 := by
    have he (j : ℕ) (hj : j ≤ 3) :
        iteratedDerivWithin j f (uIcc 0 x) 0 = iteratedDeriv j f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx))
        (hf.of_le (by exact_mod_cast (show j ≤ 4 by omega))).contDiffAt left_mem_uIcc
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval,he 1 (by omega),he 2 (by omega),he 3 (by omega)]
    norm_num [smul_eq_mul]
    ring
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=3) (Ne.symm hx) hf.contDiffOn
  rw [hp] at hz
  rw [show f x-f 0-iteratedDeriv 1 f 0*x-iteratedDeriv 2 f 0/2*x^2-
      iteratedDeriv 3 f 0/6*x^3 = f x-(f 0 + iteratedDeriv 1 f 0*x +
      iteratedDeriv 2 f 0/2*x^2 + iteratedDeriv 3 f 0/6*x^3) by ring, hz]
  norm_num [Nat.factorial, abs_div, abs_mul, abs_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC z) (by positivity)) (by norm_num)

theorem normalizedTiltedPayoff_actual_fourth_remainder (a θ : ℝ) {N : ℕ}
    (hN : 0 < N) (p : ℕ) (hn : 6 ≤ p+3)
    (ha : |a| ≤ 3) (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff (p+4))
    (hκ : |tiltedSkewness a θ (p+4)| ≤ 1)
    (hb : tiltedZeroBudget a θ (p+1) ≤ Real.pi*halfNormalFloor)
    (hwidth : θ⁻¹ ≤ tiltedStandardDeviation a θ (p+4)/2) :
    let t := p+3
    let H := normalizedTiltedPayoff a θ N t
    let s := tiltedStandardDeviation a θ t
    let d := Real.exp (-1)*halfNormalFloor / (2*θ*tiltedStandardDeviation a θ (p+4))
    let C := (1/(θ*(1-θ))+1/(N*θ^2))*
      (actualTiltedOrderBudget a θ (t-6) 4/(2*Real.pi*s^5))/d
    ∀ x, |tiltedPayoffThirdRemainder a θ N t
        (iteratedDeriv 1 H 0) (iteratedDeriv 2 H 0) (iteratedDeriv 3 H 0) x| ≤ C*|x|^4/24 := by
  dsimp only
  obtain ⟨hS,hB⟩ := normalizedTiltedPayoff_actual_spatial_bounds a θ hN p 4 hn ha hθ0 hθ hL hκ hb hwidth
  exact uniform_cubic_taylor_remainder hS _ (hB 4 le_rfl)

#print axioms normalizedTiltedPayoff_actual_fourth_remainder
end StrongMaximalEndpoint
