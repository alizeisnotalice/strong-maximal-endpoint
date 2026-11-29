import StrongMaximal.ChangedActionDoobPayoffCorrection

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 900000 in
theorem R41_actual_doob_moment_transport (a c θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ha0 : 0≤a) (ha : a≤3) (hc : 0≤c) (hθ : 0<θ) (hθ1 : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+4:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4≤((p+4:ℕ):ℝ)*θ^2)
    (hsize : 96*R41_payoffConst*changedActionMomentConst≤((p+3:ℕ):ℝ)*θ)
    (k : ℕ) (hk : k≤2) (U : ℝ) :
    let t := p+3
    let y := saddleMean a θ
    let r := ((t+1:ℕ):ℝ)*y
    let V := fun z : ℝ => (y-z)^k
    let B := 36*(R41_payoffConst/((t:ℝ)*θ))*R41_doobMomentPolyConst
    let P := R41_doobMomentPolyConst
    let M := R41_densityConst 0/R41_floorConst
    |(∫ z,V z ∂tiltedIncrement c θ) - ∫ z,V z ∂tiltedIncrement a θ|≤U →
    |(∫ z,V z ∂R41_payoffDoob a c N t r) - ∫ z,V z ∂R41_payoffDoob a a N t r|≤
      2*(U+9*B*P*|c-a|+(9*B*|c-a|)*(8*M*P)) := by
  intro t y r V B P M hMu
  let H := fun z => normalizedTiltedPayoff a θ N t (y-z)
  let W := fun z => H z-1
  let E := fun z => W z*V z
  let Qa := tiltedIncrement a θ
  let Qc := tiltedIncrement c θ
  let D := ∫ z,H z ∂Qc
  let N₀ := ∫ z,H z*V z ∂Qa
  let N₁ := ∫ z,H z*V z ∂Qc
  have hθ' : θ<1 := by linarith
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha0]
  have ht : 0<(t:ℝ) := by unfold t; positivity
  have hP : 0≤P := R41_doobMomentPolyConst_pos.le
  have hB : 0≤B := by dsimp [B]; positivity [R41_payoffConst_nonneg,R41_doobMomentPolyConst_pos]
  have hM : 0≤M := by dsimp [M]; unfold R41_densityConst; positivity [R41_floorConst_pos]
  have hy : |y|≤5 := saddleMean_abs_le_five a θ ha0 ha hθ1
  have hHm : Measurable H :=
    (R41_normalized_payoff_measurable a θ N t hθ').comp (measurable_const.sub measurable_id)
  have hWm : Measurable W := hHm.sub_const 1
  have hVm : Measurable V := by dsimp [V]; fun_prop
  have hEm : Measurable E := hWm.mul hVm
  have hV (z : ℝ) (hz : 0≤z) : |V z|≤P*Real.exp (z/8) := by
    dsimp [V]
    rw [abs_pow]
    exact R41_centered_pow_exp8 hy hz k (by omega)
  have hW (z : ℝ) (hz : 0≤z) : |W z|≤B*Real.exp (z/8) :=
    R41_normalized_payoff_minus_one_exp8 a θ hN hp ha0 ha hθ hθ1 hCut hSkew hErr hWidth hz
  have hVz (z : ℝ) (hz : 0≤z) : |V z|≤P*Real.exp ((1/4:ℝ)*z) :=
    (hV z hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hP)
  have hWz (z : ℝ) (hz : 0≤z) : |W z|≤B*Real.exp ((1/4:ℝ)*z) :=
    (hW z hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hB)
  have hEz (z : ℝ) (hz : 0≤z) : |E z|≤(B*P)*Real.exp ((1/4:ℝ)*z) := by
    unfold E
    rw [abs_mul]
    refine (mul_le_mul (hW z hz) (hV z hz) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show (1/4:ℝ)*z=z/8+z/8 by ring,Real.exp_add]
    ring
  have hiV (d : ℝ) (hd : 0≤d) : Integrable V (tiltedIncrement d θ) :=
    tiltedIncrement_expGrowth_integrable d θ P hd hθ.le hθ1 hP V hVm hVz
  have hiE (d : ℝ) (hd : 0≤d) : Integrable E (tiltedIncrement d θ) :=
    tiltedIncrement_expGrowth_integrable d θ (B*P) hd hθ.le hθ1 (mul_nonneg hB hP) E hEm hEz
  have hiH (d : ℝ) (hd : 0≤d) : Integrable H (tiltedIncrement d θ) := by
    letI := tiltedIncrement_probability d θ hθ'
    exact (integrable_const M).mono' hHm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact R41_actual_payoff_uniform a θ hN hp ha' hθ hθ1 hCut hSkew hErr hWidth (y-z))
  letI := tiltedIncrement_probability a θ hθ'
  letI := tiltedIncrement_probability c θ hθ'
  have haA : (∫ z,H z ∂Qa)=1 := normalizedTiltedPayoff_mean a θ hN t hθ hθ'
  have hZ := changedAction_actual_expGrowth_le a c θ B ha0 hc hθ.le hθ1 hB W hWm hWz
  have int_W (d : ℝ) (hd : 0≤d) : (∫ z,W z ∂tiltedIncrement d θ) =
      (∫ z,H z ∂tiltedIncrement d θ)-1 := by
    letI := tiltedIncrement_probability d θ hθ'
    unfold W
    rw [integral_sub (hiH d hd) (integrable_const _),integral_const]
    simp
  rw [int_W c hc,int_W a ha0,haA,sub_self,sub_zero] at hZ
  have hE := changedAction_actual_expGrowth_le a c θ (B*P) ha0 hc hθ.le hθ1
    (mul_nonneg hB hP) E hEm hEz
  have hN₀ : |N₀|≤8*M*P := by
    have h := tiltedIncrement_expGrowth_integral_abs_le a θ (M*P) ha0 hθ.le hθ1
      (mul_nonneg hM hP) (fun z => H z*V z) (hHm.mul hVm) (fun z hz => by
        rw [abs_mul]
        have H' := R41_actual_payoff_uniform a θ hN hp ha' hθ hθ1 hCut hSkew hErr hWidth (y-z)
        exact (mul_le_mul H' (hVz z hz) (abs_nonneg _) hM).trans_eq (by ring))
    exact h.trans_eq (by ring)
  have hD : 1/2≤D := by
    have H := R41_all_action_normalized_payoff a c θ hN hp hθ hθ1 ha0 ha hc hCut hSkew hErr hWidth
    change |D-1| ≤ 48*R41_payoffConst*changedActionMomentConst/((t:ℝ)*θ) at H
    have hpos : 0<(t:ℝ)*θ := mul_pos ht hθ
    have hgate : 48*R41_payoffConst*changedActionMomentConst/((t:ℝ)*θ)≤1/2 :=
      (div_le_iff₀ hpos).mpr (by nlinarith only [hsize])
    linarith only [(abs_le.mp (H.trans hgate)).1]
  rw [R41_doob_normalized_real a c θ hN t hθ hθ' V,
    R41_doob_normalized_real a a θ hN t hθ hθ' V]
  change |N₁/D-N₀/(∫ z,H z ∂Qa)|≤_
  rw [haA,div_one]
  apply R41_doob_moment_algebra hD
    (R41_doob_product_split H V (hiV a ha0) (hiE a ha0))
    (R41_doob_product_split H V (hiV c hc) (hiE c hc))
    hMu _ hZ hN₀
  exact hE.trans_eq (by ring)

#print axioms R41_actual_doob_moment_transport
end StrongMaximalEndpoint
