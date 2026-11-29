import StrongMaximal.ChangedActionR36PositiveSlope
import StrongMaximal.ChangedActionR36MgfReal

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

theorem R36_saddle_mean_mono : ∀ a : ℝ, MonotoneOn (saddleMean a) (Iio 1) := by
  intro a
  apply monotoneOn_of_deriv_nonneg (convex_Iio (1:ℝ))
  · exact fun x hx => (R41_saddleMean_hasDerivAt_variance a x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Iio] at hx
    exact (R41_saddleMean_hasDerivAt_variance a x hx).differentiableAt.differentiableWithinAt
  intro x hx
  rw [interior_Iio] at hx
  rw [(R41_saddleMean_hasDerivAt_variance a x hx).deriv]
  unfold tiltedVariance
  have hp := tiltedActionP_nonneg a x
  have hq := sub_nonneg.mpr (tiltedActionP_le_one a x)
  positivity

theorem R36_negative_saddle_prefactor_le_one (a θ : ℝ) (hθ : θ≤0) (t : ℕ) :
    let r := (t:ℝ)*saddleMean a θ
    (actionMGF a θ^t*weightExp (-θ*r)).toReal≤1 := by
  intro r
  let F := fun x => actionLogMGF a x-x*saddleMean a x
  have hA : θ<1 := hθ.trans_lt zero_lt_one
  have hD (x : ℝ) (hx : x<1) : HasDerivAt F (-x*tiltedVariance a x) x := by
    have H := (saddleMean_hasDerivAt a x hx).sub ((hasDerivAt_id x).mul (R41_saddleMean_hasDerivAt_variance a x hx))
    convert H using 1
    · rfl
    · simp only [id_eq]; ring
  have hM : MonotoneOn F (Icc θ 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hD x (hx.2.trans_lt zero_lt_one)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hD x (hx.2.trans zero_lt_one)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    rw [(hD x (hx.2.trans zero_lt_one)).deriv]
    apply mul_nonneg (neg_nonneg.mpr hx.2.le)
    unfold tiltedVariance
    have hp := tiltedActionP_nonneg a x
    have hq := sub_nonneg.mpr (tiltedActionP_le_one a x)
    positivity
  have hE : F 0=0 := by
    unfold F
    rw [actionLogMGF_split a 0 (by norm_num)]
    simp
  have hF : F θ≤0 := (hM (show θ∈Icc θ 0 from ⟨le_rfl,hθ⟩)
    (show 0∈Icc θ 0 from ⟨hθ,le_rfl⟩) hθ).trans_eq hE
  have hP : 0 < (actionMGF a θ).toReal :=
    ENNReal.toReal_pos (actionMGF_pos a θ hA).ne' (actionMGF_ne_top a θ hA)
  have ho : (actionMGF a θ).toReal=Real.exp (actionLogMGF a θ) := (Real.exp_log hP).symm
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ho,← Real.exp_nat_mul]
  unfold weightExp
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),← Real.exp_add,Real.exp_le_one_iff]
  have H := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) t) hF
  convert H using 1
  unfold r F
  ring

theorem R36_left_saddle_ratio_prefactor (a θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 3≤p) (ha : |a|≤3) (hθ : θ≤0)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    A/(referencePayoff a N t r).toReal ≤ 2/R41_zeroTiltFloorConst := by
  intro t r A
  have hθ' : θ<1 := hθ.trans_lt zero_lt_one
  have hm := R36_saddle_mean_mono a (show θ∈Iio 1 from hθ') (show (0:ℝ)∈Iio 1 from (zero_lt_one : (0:ℝ)<1)) hθ
  have hr : r≤(t:ℝ)*saddleMean a 0 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  have floor := R36_left_of_mean_reference_floor a N hp hN ha r hr hCut hSkew hErr
  have hp' := (R36_reference_toReal_finite a hN t r).1
  calc
    _ ≤ 1/(referencePayoff a N t r).toReal :=
      div_le_div_of_nonneg_right (R36_negative_saddle_prefactor_le_one a θ hθ t) hp'.le
    _ ≤ 1/(R41_zeroTiltFloorConst/2) := div_le_div_of_nonneg_left zero_le_one
      (by positivity [R41_zeroTiltFloorConst_pos]) floor
    _ = _ := by ring

theorem R36_central_saddle_prefactor_relative (a θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 3≤p) (ha : |a|≤3) (hθ : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    A/(referencePayoff a N t r).toReal ≤
      (2+tiltedStandardDeviation a θ t*max 0 θ)/R41_zeroTiltFloorConst := by
  intro t r A
  by_cases h : θ≤0
  · simpa only [max_eq_left h,mul_zero,add_zero] using
      R36_left_saddle_ratio_prefactor a θ hN hp ha h hCut hSkew hErr
  have hPos : 0≤θ := (lt_of_not_ge h).le
  have ht : θ<1 := by linarith
  let S := tiltedStandardDeviation a θ t
  let B := centeredWeightedPayoff a θ N t 0
  have hS : 0 < S := tiltedStandardDeviation_pos a θ (by unfold t; omega) ht
  have hA : 0 < A := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a θ ht).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a θ ht)) (weightExp_ne_top _))
  have hB : B≠⊤ := R41_closed_tilt_payoff_finite a θ hN t ht
  have hF : 0 < R41_zeroTiltFloorConst/(2+S*θ) := by positivity [R41_zeroTiltFloorConst_pos]
  have h := ENNReal.toReal_mono hB (R41_closed_tilt_payoff_floor a θ N hp ha hPos hθ hCut hSkew hErr)
  rw [ENNReal.toReal_ofReal hF.le] at h
  have he : (referencePayoff a N t r).toReal=A*B.toReal := by
    unfold A B
    rw [referencePayoff_centeredTilt a θ N t ht r,show r-(t:ℝ)*saddleMean a θ=0 by unfold r; ring,ENNReal.toReal_mul]
  have hz : A/(A*B.toReal)=1/B.toReal :=
    by simpa only [mul_one] using (mul_div_mul_left (1:ℝ) B.toReal hA.ne')
  rw [he,hz,max_eq_right hPos]
  calc
    _ ≤ 1/(R41_zeroTiltFloorConst/(2+S*θ)) := div_le_div_of_nonneg_left zero_le_one hF h
    _ = _ := by rw [one_div_div]

#print axioms R36_negative_saddle_prefactor_le_one
#print axioms R36_left_saddle_ratio_prefactor
#print axioms R36_central_saddle_prefactor_relative
end StrongMaximalEndpoint
