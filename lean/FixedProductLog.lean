import ActualIncrementLog

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped BigOperators

theorem fixedSumLog_cubic {n : ℕ} (a : Fin n → ℝ) {t : ℝ}
    (ht : |t| ≤ 1/2) (ha : ∀ i, |a i*t| ≤ 1/4) :
    ‖(∑ i, incrementLog (a i) t)-(∑ i, incrementCubic (a i) t)‖ ≤
      ∑ i, (|t|^4/2+13*|a i*t|^4) := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => incrementLog_cubic (a i) t ht (ha i)))

theorem fixedSumChar_exp_log {n : ℕ} (a : Fin n → ℝ) {t : ℝ}
    (ha : ∀ i, |a i*t| ≤ 1/4) :
    charFun (fixedIncrementSumLaw a) t = Complex.exp (∑ i, incrementLog (a i) t) := by
  rw [fixedIncrementSum_charFun, Complex.exp_sum]
  exact Finset.prod_congr rfl (fun i _ => (incrementLog_exp (a i) t (ha i)).symm)

theorem centeredScaledFixedChar_exp_log {n : ℕ} (a : Fin n → ℝ) (c s u : ℝ)
    (ha : ∀ i, |a i*(u/s)| ≤ 1/4) :
    charFun (centeredScaledFixedLaw a c s) u =
      Complex.exp ((∑ i, incrementLog (a i) (u/s)) -
        (c : ℂ)*(Complex.ofReal (u/s))*Complex.I) := by
  unfold centeredScaledFixedLaw
  rw [charFun_map_mul, show (fun x : ℝ => x-c) = (fun x : ℝ => x+(-c)) by
    funext x; ring, charFun_map_add_const]
  rw [show s⁻¹*u = u/s by ring, fixedSumChar_exp_log a ha, Complex.exp_sub]
  simp only [div_eq_mul_inv, ← Complex.exp_neg]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_neg]
  congr 1
  congr 1
  ring

#print axioms fixedSumLog_cubic
#print axioms fixedSumChar_exp_log
#print axioms centeredScaledFixedChar_exp_log
end StrongMaximalEndpoint
