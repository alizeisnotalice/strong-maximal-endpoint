import StrongMaximal.ChangedActionR36SmallTiltFloor

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

theorem R36_upper_payoff_exp_shift {N : ℕ} (hN : 0<N) (x d : ℝ) (hd : 0 ≤ d) :
    weightExp (-d)*upperPayoffModel N x≤upperPayoffModel N (x+d) := by
  let Q := (N:ℝ)
  have hQ : 0 < Q := by unfold Q; exact_mod_cast hN
  have hQ1 : 1≤Q := by unfold Q; exact_mod_cast (show 1≤N by omega)
  have hE : 1+d/Q≤Real.exp d := by
    have hD : d/Q≤d := div_le_self hd hQ1
    linarith only [hD,Real.add_one_le_exp d]
  have hL (u : ℝ) (hu : u≤0) : 1-u/Q≤Real.exp (-u) := by
    have hD : (-u)/Q≤ -u := div_le_self (neg_nonneg.mpr hu) hQ1
    rw [neg_div] at hD
    linarith only [hD,Real.add_one_le_exp (-u)]
  unfold weightExp upperPayoffModel
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change Real.exp (-d)*(if 0<x then Real.exp (-x) else 1-x/Q)≤
    if 0<x+d then Real.exp (-(x+d)) else 1-(x+d)/Q
  by_cases hx : 0<x
  · rw [if_pos hx,if_pos (add_pos_of_pos_of_nonneg hx hd),← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  · have hx' := le_of_not_gt hx
    rw [if_neg hx]
    by_cases hy : 0<x+d
    · rw [if_pos hy,show -(x+d)= -d+(-x) by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_left (hL x hx') (Real.exp_nonneg _)
    · rw [if_neg hy]
      have hy' := le_of_not_gt hy
      have hb : 1≤1-(x+d)/Q := by
        linarith only [div_nonpos_of_nonpos_of_nonneg hy' hQ.le]
      have hh := mul_le_mul_of_nonneg_left hE (show 0≤1-(x+d)/Q by linarith)
      have hj := mul_nonneg (sub_nonneg.mpr hb) (div_nonneg hd hQ.le)
      have hMain : 1-x/Q≤ (1-(x+d)/Q)*Real.exp d := by
        rw [add_div] at hh hj ⊢
        nlinarith only [hh,hj]
      have H := mul_le_mul_of_nonneg_left hMain (Real.exp_nonneg (-d))
      convert H using 1
      rw [show Real.exp (-d)*((1-(x+d)/Q)*Real.exp d)=
        (1-(x+d)/Q)*(Real.exp (-d)*Real.exp d) by ring, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero,mul_one]

theorem R36_reference_exp_shift {N : ℕ} (hN : 0<N) (a : ℝ) (t : ℕ) (x d : ℝ) (hd : 0 ≤ d) :
    weightExp (-d)*referencePayoff a N t x≤referencePayoff a N t (x+d) := by
  induction t generalizing x with
  | zero => exact R36_upper_payoff_exp_shift hN x d hd
  | succ t ih =>
    change weightExp (-d)*(∫⁻ z, referencePayoff a N t (x-z) ∂incrementLaw a)≤
      ∫⁻ z, referencePayoff a N t ((x+d)-z) ∂incrementLaw a
    have hm : Measurable (fun z : ℝ => referencePayoff a N t (x-z)) :=
      (measurable_referencePayoff a N t).comp (measurable_const.sub measurable_id)
    rw [← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro z
    change weightExp (-d)*referencePayoff a N t (x-z) ≤ referencePayoff a N t (x+d-z)

    rw [show x+d-z=x-z+d by ring]
    exact ih (x-z)

theorem R36_reference_exp_shift_toReal {N : ℕ} (hN : 0<N) (a : ℝ) (t : ℕ) (x d : ℝ) (hd : 0 ≤ d) :
    Real.exp (-d)*(referencePayoff a N t x).toReal≤(referencePayoff a N t (x+d)).toReal := by
  have H := ENNReal.toReal_mono (R36_reference_toReal_finite a hN t (x+d)).2
    (R36_reference_exp_shift hN a t x d hd)
  simpa only [ENNReal.toReal_mul,weightExp,ENNReal.toReal_ofReal (Real.exp_nonneg _)] using H

#print axioms R36_reference_exp_shift_toReal
end StrongMaximalEndpoint
