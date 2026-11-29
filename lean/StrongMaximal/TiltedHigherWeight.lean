import StrongMaximal.TiltedDensityZero

namespace StrongMaximalEndpoint
open MeasureTheory Set

noncomputable def gaussianPowerMoment (b : ℝ) (j : ℕ) : ℝ :=
  ∫ u : ℝ, |u|^j * Real.exp (-b*u^2)

theorem integrable_abs_pow_gaussian_at (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => |x|^k*Real.exp (-b*x^2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s:=(k:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  simp only [Real.rpow_natCast] at h
  refine h.mono (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |x|^k*Real.exp (-b*x^2)),
    Real.norm_eq_abs (x^k*Real.exp (-b*x^2)), abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

noncomputable def tiltedOrderError (a θ : ℝ) (n j : ℕ) (u : ℝ) : ℝ :=
  |u|^j * tiltedFourierError a θ n u

theorem tiltedOrderActual_outer (a θ u : ℝ) (m j : ℕ) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hu : tiltedStandardDeviation a θ (m+(j+2)) < |u|) :
    |u|^j * ‖charFun (standardizedTiltedSum a θ (m+(j+2))) u‖ ≤
      (1/Real.sqrt 2)^m*(tiltedStandardDeviation a θ (m+(j+2)))^(j+2)*|u|^(-2:ℝ) := by
  let n := m+(j+2)
  let s := tiltedStandardDeviation a θ n
  let t := u/s
  have hn : 0 < n := by unfold n; omega
  have hs : 0 < s := tiltedStandardDeviation_pos a θ hn hθ
  have hu0 : 0 < |u| := hs.trans hu
  have hT : 1 < |t| := by
    change 1 < |u/s|
    rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs, one_mul]
    exact hu
  have ha : |t| ≤ Real.sqrt (1+t^2) := by
    have he := Real.sqrt_le_sqrt (show t^2 ≤ 1+t^2 by linarith)
    rwa [Real.sqrt_sq_eq_abs] at he
  have hb : Real.sqrt 2 ≤ Real.sqrt (1+t^2) := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hT.le 2
    rw [one_pow,sq_abs] at he
    exact Real.sqrt_le_sqrt (by linarith only [he])
  have ha' := one_div_le_one_div_of_le (zero_lt_one.trans hT) ha
  have hb' := one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)) hb
  have hpost := centeredTiltedSum_charFun_norm_le a θ t hθ0 hθ (m+(j+2))
  rw [pow_add] at hpost
  have he : ‖charFun (centeredTiltedSum a θ n) t‖ ≤
      (1/Real.sqrt 2)^m*(1 / |t|)^(j+2) :=
    hpost.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hb' m)
      (pow_le_pow_left₀ (by positivity) ha' (j+2)) (by positivity) (by positivity))
  rw [standardizedTiltedSum_charFun_nat]
  change |u|^j * ‖charFun (centeredTiltedSum a θ n) t‖ ≤ _
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg _) _)).trans_eq ?_
  unfold t
  rw [abs_div, abs_of_pos hs, show (-2:ℝ)=((-2:ℤ):ℝ) by norm_num,
    Real.rpow_intCast, zpow_neg]
  change |u|^j * ((1/Real.sqrt 2)^m*(1/(|u|/s))^(j+2)) =
    (1/Real.sqrt 2)^m*s^(j+2)*(|u|^2)⁻¹
  rw [one_div_div, div_pow s (|u|) (j+2), pow_add |u| j 2]
  field_simp [hu0.ne', hs.ne']

theorem tiltedOrderActual_mid (a θ u : ℝ) {n : ℕ} (j : ℕ) (hn : 0 < n)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    {L : ℝ} (hL : 0 ≤ L) (hLu : L ≤ |u|)
    (hu : |u| ≤ tiltedStandardDeviation a θ n) :
    |u|^j * ‖charFun (standardizedTiltedSum a θ n) u‖ ≤
      Real.exp (-L^2/104)*(|u|^j*Real.exp (-u^2/104)) := by
  let s := tiltedStandardDeviation a θ n
  have hθ1 : θ < 1 := by linarith
  have hs : 0 < s := tiltedStandardDeviation_pos a θ hn hθ1
  have hi : |u/s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]; exact hu
  have hb := centeredTiltedSum_small_frequency a θ hθ0 hθ1 n hi
  have hs2 : s^2 = (n:ℝ)*tiltedVariance a θ :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (tiltedVariance_pos a θ hθ1).le)
  have hE : -(n:ℝ)*(u/s)^2/4 ≤ -u^2/52 := by
    rw [div_pow]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 52)).2
    rw [show -(n:ℝ)*(u^2/s^2)/4*52 = (-13*(n:ℝ)*u^2)/s^2 by ring]
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    rw [hs2]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mul_nonneg
      (sq_nonneg u) (sub_nonneg.mpr (tiltedVariance_le_thirteen a θ ha hθ)))]
  have hLu2 := pow_le_pow_left₀ hL hLu 2
  rw [sq_abs] at hLu2
  have hE2 : Real.exp (-u^2/52) ≤ Real.exp (-L^2/104)*Real.exp (-u^2/104) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hLu2])
  rw [standardizedTiltedSum_charFun_nat]
  exact (mul_le_mul_of_nonneg_left ((hb.trans (Real.exp_le_exp.mpr hE)).trans hE2)
    (pow_nonneg (abs_nonneg _) _)).trans_eq (by ring)

#print axioms tiltedOrderActual_outer
#print axioms tiltedOrderActual_mid
end StrongMaximalEndpoint
