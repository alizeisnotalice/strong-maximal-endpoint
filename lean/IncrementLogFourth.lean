import FixedFourierCentralDecay
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory

/-- Third-order Taylor polynomial of the principal logarithm at one. -/
theorem log_one_add_cubic {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.log (1+z) - (z-z^2/2+z^3/3)‖ ≤ ‖z‖^4/2 := by
  have hz' : ‖z‖ < 1 := by linarith
  have hInv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖z‖) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have heq : Complex.logTaylor 4 z = z-z^2/2+z^3/3 := by
    norm_num [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  have hb := Complex.norm_log_sub_logTaylor_le 3 hz'
  rw [show 3+1=4 by decide, heq] at hb
  refine hb.trans ?_
  norm_num
  linarith [mul_le_mul_of_nonneg_left hInv (show 0 ≤ ‖z‖ ^ 4 by positivity)]

/-- The rate-one exponential component of the actual increment, represented
on the branch near zero, with a dimension-free fourth-order bound. -/
theorem exponential_characteristic_log_cubic {t : ℝ} (ht : |t| ≤ 1/2) :
    let w := (t : ℂ)*Complex.I
    ‖-Complex.log (1-w) - (w+w^2/2+w^3/3)‖ ≤ |t|^4/2 := by
  let w := (t : ℂ)*Complex.I
  change ‖-Complex.log (1-w) - (w+w^2/2+w^3/3)‖ ≤ |t|^4/2
  have hw : ‖-w‖ = |t| := by simp [w, norm_mul, Real.norm_eq_abs]
  have hb := log_one_add_cubic (z := -w) (hw ▸ ht)
  rw [hw] at hb
  rw [show -Complex.log (1-w) - (w+w^2/2+w^3/3) =
      -(Complex.log (1 + -w) - (-w-(-w)^2/2+(-w)^3/3)) by
    rw [sub_eq_add_neg (1 : ℂ) w]
    ring, norm_neg]
  exact hb

/-- The split principal logarithms exponentiate to the actual increment
characteristic function on this explicit nonvanishing region. -/
theorem incrementLaw_charFun_exp_split (a t : ℝ)
    (hsmall : ‖Complex.exp ((t : ℂ)*(a : ℂ)*Complex.I)-1‖ ≤ 1) :
    let p : ℝ := (1 + Real.exp a)⁻¹
    let w := (t : ℂ)*Complex.I
    Complex.exp (Complex.log (1+(p : ℂ)*(Complex.exp ((t : ℂ)*(a : ℂ)*Complex.I)-1))
      - Complex.log (1-w)) = charFun (incrementLaw a) t := by
  let p : ℝ := (1 + Real.exp a)⁻¹
  let w := (t : ℂ)*Complex.I
  let z : ℂ := Complex.exp ((t : ℂ)*(a : ℂ)*Complex.I)-1
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos a])
  have hx : ‖(p : ℂ)*z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hp.le]
    exact (mul_le_of_le_one_right hp.le hsmall).trans_lt hp1
  have hleft : 1+(p : ℂ)*z ≠ 0 := by
    intro he
    have heq : (p : ℂ)*z = -1 := by linear_combination he
    rw [heq] at hx
    simpa using hx
  have hright : 1-w ≠ 0 := by
    intro H
    have hreal := congrArg Complex.re H
    simp [w, Complex.mul_re] at hreal
  change Complex.exp (Complex.log (1+(p : ℂ)*z) - Complex.log (1-w)) =
    charFun (incrementLaw a) t
  rw [Complex.exp_sub, Complex.exp_log hleft, Complex.exp_log hright,
      incrementLaw_charFun]
  change (1 + (p : ℂ)*z) / (1 - w) =
    (((1-p : ℝ) : ℂ) + (p : ℂ)*Complex.exp ((t : ℂ)*(a : ℂ)*Complex.I))/(1-w)
  congr 1
  push_cast
  unfold z
  ring

theorem complex_exp_cubic_bound {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z^2/2 + z^3/6)‖ ≤ (5/96)*‖z‖^4 := by
  have h := Complex.exp_bound (n := 4) hz (by norm_num)
  convert h using 1 <;> norm_num [Finset.sum_range_succ] <;> ring

#print axioms complex_exp_cubic_bound
#print axioms incrementLaw_charFun_exp_split
#print axioms log_one_add_cubic
#print axioms exponential_characteristic_log_cubic
end StrongMaximalEndpoint
