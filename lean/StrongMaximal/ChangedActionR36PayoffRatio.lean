import StrongMaximal.ChangedActionR36LeftSaddle
import StrongMaximal.ChangedActionTiltTerminalBounds

namespace StrongMaximalEndpoint
open MeasureTheory Filter
open scoped ENNReal

theorem R36_centered_payoff_all_locations_upper (a θ : ℝ) (N : ℕ) {p : ℕ}
    (hp : 9≤p) (ha : |a|≤3) (hθ : 0 < θ) (hθ1 : θ≤1/12) (x : ℝ) :
    let t := p+3
    let S := tiltedStandardDeviation a θ t
    (centeredWeightedPayoff a θ N t x).toReal≤
      (R41_densityConst 0/S)*terminalTiltMoment N 0 θ := by
  intro t S
  let w := R41_terminalW N θ
  let g := actualCenteredTiltedDensity a θ (p+2)
  let C := R41_densityConst 0/S
  have ht : θ<1 := by linarith
  have hWi : Integrable w := terminalTiltWeight_toReal_integrable N hθ ht
  have e : (centeredWeightedPayoff a θ N t x).toReal =
      ∫ u : ℝ,w u*g (x-u) := by
    exact centeredWeightedPayoff_toReal_eq_shifted_convolution a θ N (k:=p+2) (by omega) ht x
  have hw : (∫ u : ℝ,w u)=terminalTiltMoment N 0 θ := by
    simp only [w,R41_terminalW,terminalTiltMoment,pow_zero,one_mul]
  have hB (u : ℝ) : g (x-u)≤C := by
    have h := R41_density_uniform a θ hp ha hθ.le hθ1 0 (by decide) (x-u)
    refine (le_abs_self _).trans ?_
    simpa only [iteratedDeriv_zero,zero_add,pow_one] using h
  rw [e,← hw,← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun u => mul_nonneg (R41_terminalW_nonneg N θ u)
      (R41_actualCenteredDensity_nonneg a θ (p+2) ht (x-u))
  · exact hWi.const_mul C
  · exact Eventually.of_forall fun u => (mul_le_mul_of_nonneg_left (hB u)
      (R41_terminalW_nonneg N θ u)).trans_eq (mul_comm _ _)

theorem R36_terminal_mass_le_four_div (N : ℕ) (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ≤1/12) (h : 1≤(N:ℝ)*θ) :
    terminalTiltMoment N 0 θ≤4/θ := by
  have H : 0 < 1-θ := by linarith
  rw [terminalTiltMass_exact N hθ (by linarith)]
  have h₁ : 1/(θ*(1-θ))≤2/θ := by
    have leD : θ≤2*(θ*(1-θ)) := by
      have P := mul_le_mul_of_nonneg_left (show (1:ℝ)≤2*(1-θ) by linarith) hθ.le
      nlinarith only [P]
    exact (div_le_div_iff₀ (mul_pos hθ H) hθ).mpr (by simpa only [one_mul] using leD)
  have h₂ : 1/((N:ℝ)*θ^2)≤1/θ := by
    have p := mul_le_mul_of_nonneg_right h hθ.le
    apply div_le_div_of_nonneg_left zero_le_one hθ
    nlinarith only [p]
  simp only [div_eq_mul_inv,one_mul] at h₁ h₂ ⊢
  linarith only [h₁,h₂, inv_nonneg.mpr hθ.le]

theorem R36_positive_payoff_ratio_large_tilt (a θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (htN : p+3≤N) (ha : |a|≤3)
    (hθ : 0 < θ) (hθ1 : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hW : 1≤((p+3:ℕ):ℝ)*θ^2) (w : ℝ) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    let v := fun x => (referencePayoff a N t x).toReal
    v (r-w)≤(12*R41_densityConst 0/R41_zeroTiltFloorConst)*v r*Real.exp (θ*w) := by
  intro t r v
  let S := tiltedStandardDeviation a θ t
  let J := R41_zeroTiltFloorConst
  let D := R41_densityConst 0
  let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
  let Q := fun x => (centeredWeightedPayoff a θ N t x).toReal
  have ht : θ<1 := by linarith
  have hS : 0 < S := tiltedStandardDeviation_pos a θ (by unfold t; omega) ht
  have hJ : 0 < J := R41_zeroTiltFloorConst_pos
  have hD : 0 ≤ D := by unfold D R41_densityConst; positivity
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hT : 0 < (t:ℝ) := by unfold t; positivity
  have hTN : (t:ℝ)≤N := by exact_mod_cast htN
  have hNθ : 1≤(N:ℝ)*θ := by
    refine hW.trans ?_
    have h := mul_le_mul_of_nonneg_left (show θ^2≤θ by nlinarith only [mul_le_mul_of_nonneg_left ht.le hθ.le]) hT.le
    exact h.trans (mul_le_mul_of_nonneg_right hTN hθ.le)
  have hS₂ : (t:ℝ)≤S^2 := by
    unfold S
    rw [tiltedStd_sq a θ t ht]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (tiltedVariance_one_le a θ hθ.le ht) hT.le
  have hSθ : 1≤S*θ := by
    have h := hW.trans (mul_le_mul_of_nonneg_right hS₂ (sq_nonneg θ))
    by_contra! hb
    have b := pow_lt_pow_left₀ hb (mul_nonneg hS.le hθ.le) (by decide : (2:ℕ)≠0)
    nlinarith only [h,b]
  have hq := R36_centered_payoff_all_locations_upper a θ N hp ha hθ hθ1 (-w)
  have hmass := R36_terminal_mass_le_four_div N θ hθ hθ1 hNθ
  have hQ : Q (-w)≤D/S*(4/θ) := hq.trans (mul_le_mul_of_nonneg_left hmass (div_nonneg hD hS.le))
  have hFloor := R41_closed_tilt_payoff_floor a θ N (p:=p) (by omega) ha hθ.le hθ1 hCut hSkew hErr
  have hF : J/(2+S*θ)≤Q 0 := by
    have H := ENNReal.toReal_mono (R41_closed_tilt_payoff_finite a θ hN t ht) hFloor
    rw [ENNReal.toReal_ofReal (by positivity [hJ])] at H
    exact H
  have hq₀ : J/(3*(S*θ))≤Q 0 := by
    apply le_trans _ hF
    exact div_le_div_of_nonneg_left hJ.le (by positivity) (by linarith only [hSθ])
  have hQ' : Q (-w)≤(12*D/J)*Q 0 := by
    refine hQ.trans ?_
    have hK : 0≤12*D/J := by positivity
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq₀ hK)
    field_simp [hS.ne',hθ.ne',hJ.ne']
    <;> ring
  have e (w : ℝ) : v (r-w)=A*Real.exp (θ*w)*Q (-w) := by
    unfold v A Q
    rw [referencePayoff_centeredTilt a θ N t ht (r-w),
      show r-w-(t:ℝ)*saddleMean a θ=-w by unfold r; ring,
      show -θ*(r-w)= -θ*r+θ*w by ring,← weightExp_mul,← mul_assoc,ENNReal.toReal_mul,
      ENNReal.toReal_mul]
    change _* (weightExp (θ*w)).toReal *_ = _
    rw [show (weightExp (θ*w)).toReal=Real.exp (θ*w) from ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have e₀ : v r=A*Q 0 := by simpa only [sub_zero,mul_zero,Real.exp_zero,mul_one,neg_zero] using e 0
  rw [e w,e₀]
  exact (mul_le_mul_of_nonneg_left hQ' (mul_nonneg hA (Real.exp_nonneg _))).trans_eq (by unfold D J; ring)

#print axioms R36_positive_payoff_ratio_large_tilt
end StrongMaximalEndpoint
