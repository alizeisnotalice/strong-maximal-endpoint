import StrongMaximal.ChangedActionZeroTiltFloor

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

theorem R41_closed_tilt_payoff_finite (a θ : ℝ) {N : ℕ} (hN : 0 < N)
    (t : ℕ) (hθ : θ < 1) :
    centeredWeightedPayoff a θ N t 0 ≠ ⊤ := by
  let r := (t:ℝ)*saddleMean a θ
  have hV := (R41_referencePayoff_finite_pos a (1/2) hN t r (by norm_num) (by norm_num)).2
  rw [referencePayoff_centeredTilt a θ N t hθ, sub_self] at hV
  intro hf
  rw [hf, ENNReal.mul_top (mul_ne_zero
    (pow_ne_zero _ (actionMGF_pos a θ hθ).ne') (weightExp_pos _).ne')] at hV
  exact hV rfl

/-- At a true physical saddle, bound f/v down to zero tilt;
no artificial width condition t θ²≥4 is needed. -/
theorem R41_true_density_payoff_closed_tilt (a θ : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p) (ha : |a| ≤ 3)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hCut : (16:ℝ)^6 ≤ ((p+3:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    R41_referenceDensity a t r/(referencePayoff a N t r).toReal ≤
      (R41_densityConst 0/R41_zeroTiltFloorConst)*(θ+2/Real.sqrt (t:ℝ)) := by
  let t := p+3
  let r := (t:ℝ)*saddleMean a θ
  let s := tiltedStandardDeviation a θ t
  let V := (centeredWeightedPayoff a θ N t 0).toReal
  have hθ1 : θ < 1 := by linarith
  have ht : 0 < t := by unfold t; omega
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hs : 0 < s := tiltedStandardDeviation_pos a θ ht hθ1
  have hD : 0 < 2+s*θ := by positivity
  have hc := R41_zeroTiltFloorConst_pos
  have hF := R41_closed_tilt_payoff_floor a θ N (p:=p) (by omega) ha hθ0 hθ hCut hSkew hErr
  change ENNReal.ofReal (R41_zeroTiltFloorConst/(2+s*θ)) ≤ centeredWeightedPayoff a θ N t 0 at hF
  have hv : R41_zeroTiltFloorConst/(2+s*θ) ≤ V := by
    have hx := ENNReal.toReal_mono (R41_closed_tilt_payoff_finite a θ hN t hθ1) hF
    simpa only [ENNReal.toReal_ofReal (div_nonneg hc.le hD.le)] using hx
  have hvp : 0 < V := (div_pos hc hD).trans_le hv
  have hg := R41_density_uniform a θ hp ha hθ0 hθ 0 (by decide) 0
  have hg1 : actualCenteredTiltedDensity a θ (p+2) 0 ≤ R41_densityConst 0/s :=
    (le_abs_self _).trans (by simpa only [iteratedDeriv_zero,Nat.zero_add,pow_one] using hg)
  have hK : 0 ≤ R41_densityConst 0 := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hst : Real.sqrt (t:ℝ) ≤ s := by
    apply (Real.sqrt_le_iff).mpr ⟨hs.le, ?_⟩
    rw [tiltedStd_sq a θ t hθ1]
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (tiltedVariance_one_le a θ hθ0 hθ1) htR.le)
  change R41_physicalDensity a 0 (p+2) r/(referencePayoff a N t r).toReal ≤ _
  rw [R41_true_saddle_ratio a θ N hθ1 (k:=p+2) (by omega) (rfl : r=(t:ℝ)*saddleMean a θ)]
  change actualCenteredTiltedDensity a θ (p+2) 0/V ≤ _
  calc
    _ ≤ (R41_densityConst 0/s)/V := div_le_div_of_nonneg_right hg1 hvp.le
    _ ≤ (R41_densityConst 0/s)/(R41_zeroTiltFloorConst/(2+s*θ)) :=
      div_le_div_of_nonneg_left (div_nonneg hK hs.le) (div_pos hc hD) hv
    _ = (R41_densityConst 0/R41_zeroTiltFloorConst)*(θ+2/s) := by
      field_simp [hc.ne',hs.ne',hD.ne']; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hK hc.le)
      gcongr

theorem R41_upperPayoff_antitone (N : ℕ) : Antitone (upperPayoffModel N) := by
  intro x y hxy
  unfold upperPayoffModel
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, ite_eq_left (hx.trans_le hxy)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  · rw [ite_eq_right hx]
    by_cases hy : 0 < y
    · rw [ite_eq_left hy]
      apply ENNReal.ofReal_le_ofReal
      have h1 := Real.exp_le_one_iff.mpr (by linarith : -y ≤ 0)
      have h2 : x/(N:ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) (by positivity)
      linarith
    · rw [ite_eq_right hy]
      exact ENNReal.ofReal_le_ofReal (by
        have ht := div_le_div_of_nonneg_right hxy (show 0 ≤ (N:ℝ) by positivity)
        linarith)

theorem R41_referencePayoff_antitone (a : ℝ) (N t : ℕ) : Antitone (referencePayoff a N t) := by
  induction t with
  | zero => exact R41_upperPayoff_antitone N
  | succ t ih =>
    intro r x hr
    exact lintegral_mono fun z => ih (sub_le_sub_right hr z)

theorem R41_true_payoff_below_mean (a : ℝ) (N : ℕ) {p : ℕ}
    (hp : 3 ≤ p) (ha : |a| ≤ 3)
    (hCut : (16:ℝ)^6 ≤ ((p+3:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    {r : ℝ} (hr : r ≤ ((p+3:ℕ):ℝ)*saddleMean a 0) :
    ENNReal.ofReal (R41_zeroTiltFloorConst/2) ≤ referencePayoff a N (p+3) r := by
  let m := ((p+3:ℕ):ℝ)*saddleMean a 0
  refine le_trans (b := referencePayoff a N (p+3) m) ?_
    (R41_referencePayoff_antitone a N (p+3) (show r ≤ m from hr))
  have hM : actionMGF a 0 = 1 := by simp [actionMGF, weightExp]
  rw [referencePayoff_centeredTilt a 0 N (p+3) (by norm_num) m]
  change _ ≤ actionMGF a 0^(p+3)*weightExp (-0*m)*centeredWeightedPayoff a 0 N (p+3) (m-m)
  simp only [hM, one_pow, one_mul,neg_zero,zero_mul,weightExp,Real.exp_zero,ENNReal.ofReal_one,sub_self]
  simpa only [mul_zero,add_zero] using
    R41_closed_tilt_payoff_floor a 0 N hp ha (by norm_num) (by norm_num) hCut hSkew hErr

#print axioms R41_true_density_payoff_closed_tilt
#print axioms R41_true_payoff_below_mean
end StrongMaximalEndpoint
