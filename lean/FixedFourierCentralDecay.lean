import FixedFourierFarTail

namespace StrongMaximalEndpoint
open MeasureTheory Set

theorem fixedIncrementSum_small_frequency {n : ℕ} (a : Fin n → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    ‖charFun (fixedIncrementSumLaw a) t‖ ≤ Real.exp (-(n : ℝ) * t^2 / 4) := by
  have hsq : t^2 ≤ 1 := by
    rcases abs_le.mp ht with ⟨hl, hu⟩
    nlinarith [mul_nonneg (show 0 ≤ t+1 by linarith) (show 0 ≤ 1-t by linarith)]
  have hp : 0 < 1+t^2 := by positivity
  have hlog : t^2/2 ≤ Real.log (1+t^2) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (sq_nonneg t))
    apply (le_div_iff₀ (by positivity : 0 < t^2+2)).2
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hsq)]
  have heq : 1 / Real.sqrt (1+t^2) = Real.exp (-Real.log (1+t^2)/2) := by
    rw [neg_div, Real.exp_neg]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]
    congr 1
    ring
  refine (fixedIncrementSum_charFun_norm_le a t).trans ?_
  rw [heq, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)])

noncomputable def centeredScaledFixedLaw {n : ℕ} (a : Fin n → ℝ) (c s : ℝ) : Measure ℝ :=
  ((fixedIncrementSumLaw a).map (fun x : ℝ => x-c)).map (fun x : ℝ => s⁻¹*x)

theorem centeredScaledFixedLaw_charFun_norm {n : ℕ} (a : Fin n → ℝ) (c s u : ℝ) :
    ‖charFun (centeredScaledFixedLaw a c s) u‖ =
      ‖charFun (fixedIncrementSumLaw a) (u/s)‖ := by
  unfold centeredScaledFixedLaw
  rw [charFun_map_mul, show (fun x : ℝ => x-c) = (fun x : ℝ => x+(-c)) by
    funext x; ring, charFun_map_add_const, norm_mul]
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im, div_eq_mul_inv, mul_comm]

#print axioms fixedIncrementSum_small_frequency
#print axioms centeredScaledFixedLaw_charFun_norm
end StrongMaximalEndpoint
