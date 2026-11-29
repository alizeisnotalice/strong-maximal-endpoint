import StrongMaximal.ChangedActionPoissonCubic

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

theorem R41_terminal_negative_floor_closed (N : ℕ) {θ z : ℝ}
    (hz : 0 ≤ z) (hprod : θ*z ≤ 1) :
    ENNReal.ofReal (Real.exp (-1)) ≤ terminalTiltWeight N θ (-z) := by
  have hE : Real.exp (-1) ≤ Real.exp (θ*(-z)) :=
    Real.exp_le_exp.mpr (by linarith only [hprod, show θ*(-z) = -(θ*z) by ring])
  have hP : 1 ≤ upperPayoffModel N (-z) := by
    unfold upperPayoffModel
    rw [ite_eq_right (not_lt_of_ge (neg_nonpos.mpr hz)), ← ENNReal.ofReal_one]
    have hd : (-z)/(N:ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (by positivity)
    exact ENNReal.ofReal_le_ofReal (by linarith only [hd])
  unfold terminalTiltWeight weightExp
  calc
    _ ≤ ENNReal.ofReal (Real.exp (θ*(-z))) := ENNReal.ofReal_le_ofReal hE
    _ = ENNReal.ofReal (Real.exp (θ*(-z)))*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)

noncomputable def R41_zeroTiltFloorConst : ℝ := Real.exp (-1)*halfNormalFloor/2

theorem R41_zeroTiltFloorConst_pos : 0 < R41_zeroTiltFloorConst := by
  unfold R41_zeroTiltFloorConst
  positivity [halfNormalFloor_pos]

/-- A genuine finite terminal floor at every nonnegative tilt, including zero.
The interval shortens continuously from half a standard deviation. -/
theorem R41_closed_tilt_payoff_floor (a θ : ℝ) (N : ℕ) {p : ℕ}
    (hp : 3 ≤ p) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hCut : (16:ℝ)^6 ≤ ((p+3:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) :
    let s := tiltedStandardDeviation a θ (p+3)
    ENNReal.ofReal (R41_zeroTiltFloorConst/(2+s*θ)) ≤
      centeredWeightedPayoff a θ N (p+3) 0 := by
  let t := p+3
  let s := tiltedStandardDeviation a θ t
  have ht : 0 < t := by dsimp [t]; omega
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast ht
  have hθ1 : θ < 1 := by linarith
  have hs : 0 < s := tiltedStandardDeviation_pos a θ ht hθ1
  have hst : (t:ℝ) ≤ s^2 := by
    rw [tiltedStd_sq a θ t hθ1]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (tiltedVariance_one_le a θ hθ0 hθ1) ht0.le
  have h43 : 43 ≤ s := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < 43+s by positivity)
    exact (by nlinarith only [hprod,hSkew,hst] : False)
  have hk : |tiltedSkewness a θ t| ≤ 1 :=
    (tiltedSkewness_abs_le_invStd a θ ht ha hθ0 hθ).trans
      ((div_le_iff₀ hs).mpr (by simpa using h43))
  have hb : tiltedZeroBudget a θ p ≤ Real.pi*halfNormalFloor :=
    (R41_tiltedZeroBudget_le a θ p hp ha hθ).trans ((div_le_iff₀ ht0).mpr hErr)
  have hc := R41_tail_cutoff_one_le hCut
  let L := s/(2+s*θ)
  have hD : 0 < 2+s*θ := by positivity
  have hL0 : 0 ≤ L := div_nonneg hs.le hD.le
  have hL : L ≤ s/2 := by
    unfold L
    apply div_le_div_of_nonneg_left hs.le (by norm_num)
    linarith [mul_nonneg hs.le hθ0]
  have hLθ : θ*L ≤ 1 := by
    rw [show θ*L = θ*s/(2+s*θ) by unfold L; ring]
    apply (div_le_iff₀ hD).mpr
    linarith only [mul_comm θ s]
  let T := Icc (0:ℝ) L
  let d := halfNormalFloor/(2*s)
  let G := fun z : ℝ => ENNReal.ofReal (actualCenteredTiltedDensity a θ (p+2) z) *
    terminalTiltWeight N θ (0-z)
  have hd : 0 ≤ d := div_nonneg halfNormalFloor_pos.le (by positivity)
  have hpoint : ∀ᵐ z ∂(volume:Measure ℝ).restrict T,
      ENNReal.ofReal (d*Real.exp (-1)) ≤ G z := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=(0:ℝ)) (b:=L))] with z hz
    have hza : |z| ≤ s/2 := by rw [abs_of_nonneg hz.1]; exact hz.2.trans hL
    have hdf := actualCenteredTiltedDensity_mid_floor a θ p ha hθ0 hθ hc hk hb hza
    rw [ENNReal.ofReal_mul hd]
    unfold G
    rw [zero_sub]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hdf)
      (R41_terminal_negative_floor_closed N hz.1 ((mul_le_mul_of_nonneg_left hz.2 hθ0).trans hLθ))
      (by positivity) (by positivity)
  change ENNReal.ofReal (R41_zeroTiltFloorConst/(2+s*θ)) ≤ _
  rw [centeredWeightedPayoff_eq_density a θ N (k:=p+2) (by omega) hθ1 0]
  calc
    _ = ∫⁻ _ : ℝ in T, ENNReal.ofReal (d*Real.exp (-1)) := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (mul_nonneg hd (Real.exp_nonneg _))]
      congr 1
      unfold R41_zeroTiltFloorConst d L
      field_simp [hs.ne', hD.ne']
    _ ≤ ∫⁻ z in T, G z := lintegral_mono_ae hpoint
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

#print axioms R41_closed_tilt_payoff_floor
end StrongMaximalEndpoint
