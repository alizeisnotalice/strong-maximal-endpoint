import BernoulliLogCubic

namespace StrongMaximalEndpoint
open MeasureTheory

noncomputable def incrementLog (a t : ℝ) : ℂ :=
  let p : ℝ := (1 + Real.exp a)⁻¹
  let w := (t : ℂ)*Complex.I
  Complex.log (1+(p : ℂ)*(Complex.exp ((t : ℂ)*(a : ℂ)*Complex.I)-1)) -
    Complex.log (1-w)

noncomputable def incrementCubic (a t : ℝ) : ℂ :=
  let p : ℝ := (1 + Real.exp a)⁻¹
  let w := (t : ℂ)*Complex.I
  (Complex.ofReal (1+a*p))*w + (Complex.ofReal (1+a^2*p*(1-p)))*w^2/2 +
    (Complex.ofReal (2+a^3*p*(1-p)*(1-2*p)))*w^3/6

theorem incrementLog_cubic (a t : ℝ) (ht : |t| ≤ 1/2) (hat : |a*t| ≤ 1/4) :
    ‖incrementLog a t-incrementCubic a t‖ ≤ |t|^4/2+13*|a*t|^4 := by
  let p : ℝ := (1+Real.exp a)⁻¹
  let w := (t : ℂ)*Complex.I
  let z := (t : ℂ)*(a : ℂ)*Complex.I
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : ‖(p : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg hp0]
    exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a])
  have hz : ‖z‖ = |a*t| := by
    simp [z, norm_mul, Real.norm_eq_abs, abs_mul, mul_comm]
  have he := exponential_characteristic_log_cubic ht
  have hb := bernoulli_log_cubic hp1 (hz ▸ hat)
  rw [hz] at hb
  change ‖-Complex.log (1-w) - (w+w^2/2+w^3/3)‖ ≤ _ at he
  change ‖(Complex.log (1+(p : ℂ)*(Complex.exp z-1))-Complex.log (1-w)) -
    ((Complex.ofReal (1+a*p))*w + (Complex.ofReal (1+a^2*p*(1-p)))*w^2/2 +
      (Complex.ofReal (2+a^3*p*(1-p)*(1-2*p)))*w^3/6)‖ ≤ _
  have hx : (Complex.log (1+(p : ℂ)*(Complex.exp z-1))-Complex.log (1-w)) -
    ((Complex.ofReal (1+a*p))*w + (Complex.ofReal (1+a^2*p*(1-p)))*w^2/2 + (Complex.ofReal (2+a^3*p*(1-p)*(1-2*p)))*w^3/6) =
    (-Complex.log (1-w)-(w+w^2/2+w^3/3)) +
      (Complex.log (1+(p : ℂ)*(Complex.exp z-1)) -
        ((p : ℂ)*z+(p : ℂ)*(1-(p : ℂ))*z^2/2+(p : ℂ)*(1-(p : ℂ))*(1-2*(p : ℂ))*z^3/6)) := by
    push_cast
    unfold w z
    ring
  rw [hx]
  exact (norm_add_le _ _).trans (add_le_add he hb)

theorem incrementLog_exp (a t : ℝ) (hat : |a*t| ≤ 1/4) :
    Complex.exp (incrementLog a t) = charFun (incrementLaw a) t := by
  apply incrementLaw_charFun_exp_split
  let z := (t : ℂ)*(a : ℂ)*Complex.I
  have hz : ‖z‖ = |a*t| := by simp [z, norm_mul, Real.norm_eq_abs, abs_mul, mul_comm]
  change ‖Complex.exp z-1‖ ≤ 1
  have h : ‖z‖ ≤ 1 := by rw [hz]; linarith
  exact (Complex.norm_exp_sub_one_le h).trans (by rw [hz]; linarith)

#print axioms incrementLog_cubic
#print axioms incrementLog_exp
end StrongMaximalEndpoint
