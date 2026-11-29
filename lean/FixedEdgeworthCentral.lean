import FixedProductLog

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped BigOperators

noncomputable def fourierP (a : ℝ) : ℝ := (1+Real.exp a)⁻¹
noncomputable def fourierMean (a : ℝ) : ℝ := 1+a*fourierP a
noncomputable def fourierVar (a : ℝ) : ℝ := 1+a^2*fourierP a*(1-fourierP a)
noncomputable def fourierK3 (a : ℝ) : ℝ := 2+a^3*fourierP a*(1-fourierP a)*(1-2*fourierP a)

theorem incrementCubic_eq (a t : ℝ) :
    let w := (t : ℂ)*Complex.I
    incrementCubic a t = (fourierMean a : ℂ)*w+(fourierVar a : ℂ)*w^2/2+
      (fourierK3 a : ℂ)*w^3/6 := by rfl

private theorem exp_linear_with_remainder {q r : ℂ}
    (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1) (him : q.re = 0) :
    ‖Complex.exp (q+r)-(1+q)‖ ≤ 2*‖r‖+‖q‖^2 := by
  rw [show Complex.exp (q+r)-(1+q) =
    Complex.exp q*(Complex.exp r-1)+(Complex.exp q-1-q) by
      rw [Complex.exp_add]
      ring]
  have hunit : ‖Complex.exp q‖ = 1 := by rw [Complex.norm_exp, him, Real.exp_zero]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hunit, one_mul]
  exact add_le_add (Complex.norm_exp_sub_one_le hr) (Complex.norm_exp_sub_one_sub_id_le hq)

theorem fixedSum_cubic_collected {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    let w := (t : ℂ)*Complex.I
    (∑ i, incrementCubic (a i) t) =
      Complex.ofReal (∑ i, fourierMean (a i))*w+
      Complex.ofReal (∑ i, fourierVar (a i))*w^2/2+
      Complex.ofReal (∑ i, fourierK3 (a i))*w^3/6 := by
  dsimp only
  simp_rw [incrementCubic_eq]
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div]

/-- Pointwise integrand comparison on the actual fixed-action characteristic
function, centered by its first-order coefficient and scaled by the variance. -/
theorem fixedCentral_fourier_remainder {n : ℕ} (a : Fin n → ℝ) (u : ℝ) :
    let M := ∑ i, fourierMean (a i)
    let V := ∑ i, fourierVar (a i)
    let K := ∑ i, fourierK3 (a i)
    let s := Real.sqrt V
    let t := u/s
    let w := (t : ℂ)*Complex.I
    let Q := (K : ℂ)*w^3/6
    let R := ∑ i, (|t|^4/2+13*|a i*t|^4)
    0 < V → |t| ≤ 1/2 → (∀ i, |a i*t| ≤ 1/4) →
    ‖Q‖ ≤ 1 → R ≤ 1 →
    ‖charFun (centeredScaledFixedLaw a M s) u -
      Complex.ofReal (Real.exp (-(u^2/2)))*(1+Q)‖ ≤
      Real.exp (-(u^2/2))*(2*R+‖Q‖^2) := by
  dsimp only
  let M := ∑ i, fourierMean (a i)
  let V := ∑ i, fourierVar (a i)
  let K := ∑ i, fourierK3 (a i)
  let s := Real.sqrt V
  let t := u/s
  let w := (t : ℂ)*Complex.I
  let Q := (K : ℂ)*w^3/6
  let R := ∑ i, (|t|^4/2+13*|a i*t|^4)
  change 0 < V → |t| ≤ 1/2 → (∀ i, |a i*t| ≤ 1/4) → ‖Q‖ ≤ 1 → R ≤ 1 →
    ‖charFun (centeredScaledFixedLaw a M s) u -
      Complex.ofReal (Real.exp (-(u^2/2)))*(1+Q)‖ ≤
      Real.exp (-(u^2/2))*(2*R+‖Q‖^2)
  intro hv ht ha hQ hR
  let r := (∑ i, incrementLog (a i) t)-(∑ i, incrementCubic (a i) t)
  have hRr : ‖r‖ ≤ R := fixedSumLog_cubic a ht ha
  have hsq : (s:ℂ)^2 = (V:ℂ) := by
    exact_mod_cast Real.sq_sqrt hv.le
  have hvar : (V:ℂ)*w^2/2 = Complex.ofReal (-(u^2/2)) := by
    rw [← hsq]
    unfold w t
    push_cast
    rw [mul_pow, Complex.I_sq]
    have hs : (s:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hv).ne'
    field_simp [hs]
    <;> ring
  have hQre : Q.re = 0 := by
    unfold Q w
    rw [mul_pow, show Complex.I^3 = -Complex.I by
      rw [pow_succ, Complex.I_sq]; ring]
    have hi : ((t:ℂ)^3).im = 0 := by rw [← Complex.ofReal_pow]; rfl
    simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, hi]
  have hsum := fixedSum_cubic_collected a t
  change (∑ i, incrementCubic (a i) t) = (M:ℂ)*w + (V:ℂ)*w^2/2 + Q at hsum
  rw [hvar] at hsum
  rw [centeredScaledFixedChar_exp_log a M s u ha]
  change ‖Complex.exp ((∑ i, incrementLog (a i) t) - (M:ℂ)*(t:ℂ)*Complex.I) -
    Complex.ofReal (Real.exp (-(u^2/2)))*(1+Q)‖ ≤ _
  rw [show (∑ i, incrementLog (a i) t) - (M:ℂ)*(t:ℂ)*Complex.I =
    Complex.ofReal (-(u^2/2)) + (Q+r) by unfold r w at *; rw [hsum]; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← mul_sub, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    ((exp_linear_with_remainder hQ (hRr.trans hR) hQre).trans
      (by nlinarith)) (Real.exp_nonneg _)

#print axioms fixedCentral_fourier_remainder
#print axioms fixedSum_cubic_collected
#print axioms exp_linear_with_remainder
end StrongMaximalEndpoint
