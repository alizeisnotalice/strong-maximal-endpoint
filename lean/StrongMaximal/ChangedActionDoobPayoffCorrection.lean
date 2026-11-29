import StrongMaximal.ChangedActionDoobPayoffEnvelope

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R41_normalized_payoff_measurable (a θ : ℝ) (N t : ℕ) (hθ : θ<1) :
    Measurable (normalizedTiltedPayoff a θ N t) := by
  unfold normalizedTiltedPayoff
  simp_rw [div_eq_mul_inv]
  exact ((measurable_centeredWeightedPayoff a θ N t hθ).mul measurable_const).ennreal_toReal

theorem R41_normalized_payoff_minus_one_exp8 (a θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ha0 : 0≤a) (ha : a≤3) (hθ : 0<θ) (hθ1 : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+4:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4≤((p+4:ℕ):ℝ)*θ^2) {z : ℝ} (hz : 0≤z) :
    let t := p+3
    let H := normalizedTiltedPayoff a θ N t
    let B := 36*(R41_payoffConst/((t:ℝ)*θ))*R41_doobMomentPolyConst
    |H (saddleMean a θ-z)-1| ≤ B*Real.exp (z/8) := by
  intro t H B
  let y := saddleMean a θ
  let V := fun z => H (y-z)-H 0
  let L := R41_payoffConst/((t:ℝ)*θ)
  let P := R41_doobMomentPolyConst
  let C := 4*L*P
  have hθ' : θ<1 := by linarith
  letI := tiltedIncrement_probability a θ hθ'
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha0]
  have hL : 0≤L := by unfold L t; positivity [R41_payoffConst_nonneg]
  have hP : 0≤P := R41_doobMomentPolyConst_pos.le
  have hC : 0≤C := by unfold C; positivity
  have hy : |y|≤5 := saddleMean_abs_le_five a θ ha0 ha hθ1
  have hV (z : ℝ) (hz : 0≤z) : |V z|≤C*Real.exp (z/8) := by
    have H := R41_normalized_payoff_center_poly a θ hN hp ha' hθ hθ1 hCut hSkew hErr hWidth (y-z)
    have h (i : ℕ) (hi : i≤6) := R41_centered_pow_exp8 hy hz i hi
    have he : |y-z|+|y-z|^2+|y-z|^3+|y-z|^4≤4*(P*Real.exp (z/8)) := by
      have h1 := h 1 (by decide)
      simp only [pow_one] at h1
      linarith only [h1,h 2 (by decide),h 3 (by decide),h 4 (by decide)]
    refine H.trans ?_
    exact (mul_le_mul_of_nonneg_left he hL).trans_eq (by unfold C; ring)
  have hV' (z : ℝ) (hz : 0≤z) : |V z|≤C*Real.exp ((1/4:ℝ)*z) :=
    (hV z hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC)
  have hVm : Measurable V :=
    ((R41_normalized_payoff_measurable a θ N t hθ').comp (measurable_const.sub measurable_id)).sub_const _
  have hVI := tiltedIncrement_expGrowth_integrable a θ C ha0 hθ.le hθ1 hC V hVm hV'
  have hb := tiltedIncrement_expGrowth_integral_abs_le a θ C ha0 hθ.le hθ1 hC V hVm hV'
  have he : (fun z => H (y-z)) = (fun z => V z+H 0) := by funext z; unfold V; ring
  have h := normalizedTiltedPayoff_mean a θ hN t hθ hθ'
  change (∫ z, H (y-z) ∂tiltedIncrement a θ)=1 at h
  rw [he,integral_add hVI (integrable_const (H 0)),integral_const] at h
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
  have hH : |H 0-1|≤8*C := by
    rw [show H 0-1=-(∫ z, V z ∂tiltedIncrement a θ) by linarith,abs_neg]
    exact hb
  have hex : 1≤Real.exp (z/8) := Real.one_le_exp (by positivity)
  have hE := mul_le_mul_of_nonneg_left hex (show 0≤8*C by positivity)
  rw [show H (y-z)-1=V z+(H 0-1) by unfold V; ring]
  refine (abs_add_le _ _).trans ?_
  have hb' := add_le_add (hV z hz) (hH.trans (by simpa only [mul_one] using hE))
  exact hb'.trans_eq (by unfold C B; ring)

#print axioms R41_normalized_payoff_minus_one_exp8
end StrongMaximalEndpoint
