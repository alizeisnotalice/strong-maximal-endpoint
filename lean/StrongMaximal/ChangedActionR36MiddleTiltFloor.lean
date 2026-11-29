import StrongMaximal.ChangedActionR36ShiftFloor

namespace StrongMaximalEndpoint
open scoped ENNReal

noncomputable def R36_middleTiltFloor : ℝ := Real.exp (-52)*R41_zeroTiltFloorConst/10

theorem R36_middleTiltFloor_pos : 0<R36_middleTiltFloor := by
  unfold R36_middleTiltFloor
  positivity [R41_zeroTiltFloorConst_pos]

theorem R36_middle_tilt_actual_payoff_floor (a θ : ℝ) (N : ℕ) (hN : 0<N) {p : ℕ}
    (hp : 3≤p) (ha : |a|≤3) (hθ : 0≤θ) (hθ1 : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hWidth : ((p+3:ℕ):ℝ)*θ^2≤4) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    R36_middleTiltFloor≤(referencePayoff a N t r).toReal := by
  intro t r
  let T := (t:ℝ)
  let S := tiltedStandardDeviation a θ t
  have hT : 0<T := by unfold T t; positivity
  have hS : 0<S := tiltedStandardDeviation_pos a θ (by unfold t; omega) (by linarith)
  have hP : 0<(actionMGF a θ).toReal :=
    ENNReal.toReal_pos (actionMGF_pos a θ (by linarith)).ne' (actionMGF_ne_top a θ (by linarith))
  have hE : Real.exp (actionLogMGF a θ)=(actionMGF a θ).toReal := Real.exp_log hP
  have hSd : S*θ≤8 := by
    have hσ := tiltedStd_sq a θ t (by linarith)
    have hV := mul_le_mul_of_nonneg_left (tiltedVariance_le_thirteen a θ ha hθ1) hT.le
    change S^2=T*tiltedVariance a θ at hσ
    have Q := (le_of_eq hσ).trans hV
    have Q' := mul_le_mul_of_nonneg_right Q (sq_nonneg θ)
    have hs : (S*θ)^2≤52 := by nlinarith only [Q',hWidth]
    by_contra! h
    have H := pow_lt_pow_left₀ h (show (0:ℝ)≤8 by norm_num) (by decide : 2≠0)
    nlinarith only [H,hs]
  let A := actionMGF a θ^t*weightExp (-θ*r)
  let B := centeredWeightedPayoff a θ N t 0
  have hf : referencePayoff a N t r=A*B := by
    rw [referencePayoff_centeredTilt a θ N t (by linarith) r,
      show r-(t:ℝ)*saddleMean a θ=0 by unfold r; ring]
  have hA0 : A≠0 := mul_ne_zero (pow_ne_zero _ (actionMGF_pos a θ (by linarith)).ne')
    (weightExp_pos _).ne'
  have hFB := (R36_reference_toReal_finite a hN t r).2
  have hBtop : B≠⊤ := by
    intro hTop
    rw [hf,hTop,ENNReal.mul_top hA0] at hFB
    exact hFB rfl
  have hG := R41_closed_tilt_payoff_floor a θ N hp ha hθ hθ1 hCut hSkew hErr
  change ENNReal.ofReal (R41_zeroTiltFloorConst/(2+S*θ))≤B at hG
  have hGt := ENNReal.toReal_mono hBtop hG
  rw [ENNReal.toReal_ofReal (by positivity [R41_zeroTiltFloorConst_pos])] at hGt
  have hCF : R41_zeroTiltFloorConst/10≤B.toReal :=
    (div_le_div_of_nonneg_left R41_zeroTiltFloorConst_pos.le (show 0<2+S*θ by positivity)
      (by linarith only [hSd] : (2+S*θ)≤10)).trans hGt
  have hLog := R41_actionLogMGF_global_lower a θ hθ (by linarith)
  have hy := (R41_saddleMean_window a 0 θ ha le_rfl hθ hθ1).2
  have hy0 : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
  rw [hy0,sub_zero] at hy
  have hRate : -(52:ℝ)≤T*actionLogMGF a θ-θ*r := by
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hθ) hT.le
    have K := mul_le_mul_of_nonneg_left hLog hT.le
    unfold r
    nlinarith only [H,K,hWidth]
  have hRealA : A.toReal=Real.exp (T*actionLogMGF a θ-θ*r) := by
    unfold A weightExp
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.exp_nonneg _),← hE,
      ← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    unfold T
    ring
  have hExp : Real.exp (-52)≤A.toReal := by rw [hRealA]; exact Real.exp_le_exp.mpr hRate
  rw [hf,ENNReal.toReal_mul]
  unfold R36_middleTiltFloor
  refine le_trans (le_of_eq ?_) (mul_le_mul hExp hCF (by positivity [R41_zeroTiltFloorConst_pos]) ENNReal.toReal_nonneg)
  ring

theorem R36_middle_tilt_predecessor_floor (a θ : ℝ) (N : ℕ) (hN : 0<N) {p : ℕ}
    (hp : 3≤p) (ha0 : 0≤a) (ha : a≤3) (hθ : 0≤θ) (hθ1 : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hWidth : ((p+4:ℕ):ℝ)*θ^2≤4) :
    let t := p+3
    let r := ((t+1:ℕ):ℝ)*saddleMean a θ
    Real.exp (-5)*R36_middleTiltFloor≤(referencePayoff a N t r).toReal := by
  intro t r
  let y := saddleMean a θ
  have hy := saddleMean_abs_le_five a θ ha0 ha hθ1
  have hPos : 0 ≤ y := (R41_saddleMean_positive a θ ha0 (by linarith)).le
  have hy5 : y≤5 := (le_abs_self _).trans hy
  have hwidth' : ((p+3:ℕ):ℝ)*θ^2≤4 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show p+3≤p+4 by omega)) (sq_nonneg θ)).trans hWidth
  have h := R36_middle_tilt_actual_payoff_floor a θ N hN hp
    (by rwa [abs_of_nonneg ha0]) hθ hθ1 hCut hSkew hErr hwidth'
  have H := R36_reference_exp_shift_toReal hN a t ((t:ℝ)*y) y hPos
  have e : (t:ℝ)*y+y=r := by unfold r y; push_cast; ring
  rw [e] at H
  exact (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hy5)) h R36_middleTiltFloor_pos.le
    (Real.exp_nonneg _)).trans H

#print axioms R36_middle_tilt_actual_payoff_floor
#print axioms R36_middle_tilt_predecessor_floor
end StrongMaximalEndpoint
