import StrongMaximal.ChangedActionDoobMomentTransport

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def R41_doobMomentTransportConst : ℝ :=
  648*R41_payoffConst*R41_doobMomentPolyConst^2*(1+8*(R41_densityConst 0/R41_floorConst))

theorem R41_doobMomentTransportConst_nonneg : 0≤R41_doobMomentTransportConst := by
  unfold R41_doobMomentTransportConst R41_densityConst
  positivity [R41_payoffConst_nonneg,R41_floorConst_pos]

/-- Actual first and second changed-action moments. The first retains
the stationarity gain D before the perturbation of the weighting. -/
theorem R41_doob_moment_rates (a c θ μ D : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ha0 : 0≤a) (ha : a≤3) (hc : 0≤c) (hθ : 0<θ) (hθ1 : θ≤1/12)
    (hμ : 0≤μ) (hroot : μ=1+Real.exp (-μ))
    (haD : |(1-θ)*a-μ|≤D) (hcD : |(1-θ)*c-μ|≤D)
    (hCut : (16:ℝ)^6≤((p+4:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4≤((p+4:ℕ):ℝ)*θ^2)
    (hsize : 96*R41_payoffConst*changedActionMomentConst≤((p+3:ℕ):ℝ)*θ)
    (hTθ : 1≤((p+3:ℕ):ℝ)*θ) :
    let t := p+3
    let y := saddleMean a θ
    let r := ((t+1:ℕ):ℝ)*y
    let X := fun z => y-z
    let Dlaw := fun d => R41_payoffDoob a d N t r
    let A := R41_doobMomentTransportConst
    |(∫ z, X z ∂Dlaw c)-(∫ z, X z ∂Dlaw a)| ≤
      (4*D+A/((t:ℝ)*θ))*|c-a| ∧
    |(∫ z, (X z)^2 ∂Dlaw c)-(∫ z, (X z)^2 ∂Dlaw a)| ≤
      (18*R41_doobMomentPolyConst+A)*|c-a| := by
  intro t y r X Dlaw A
  let T := (t:ℝ)
  let P := R41_doobMomentPolyConst
  let B := 36*(R41_payoffConst/(T*θ))*P
  let M := R41_densityConst 0/R41_floorConst
  have hP : 0≤P := R41_doobMomentPolyConst_pos.le
  have hA : 0≤A := R41_doobMomentTransportConst_nonneg
  have hy : |y|≤5 := saddleMean_abs_le_five a θ ha0 ha hθ1
  have hθ' : θ<1 := by linarith
  have hb₁ : |(∫ z, X z ∂tiltedIncrement c θ)-(∫ z, X z ∂tiltedIncrement a θ)|≤2*D*|c-a| := by
    have e := actualTiltedCenteredMoment_one a θ hθ'
    unfold actualTiltedCenteredMoment at e
    simp only [pow_one] at e
    change (∫ z, X z ∂tiltedIncrement a θ)=0 at e
    rw [e,sub_zero]
    exact changedAction_actual_first_center_le a c θ hθ' ha0 hc μ D hμ hroot haD hcD
  have hb₂ : |(∫ z, (X z)^2 ∂tiltedIncrement c θ)-(∫ z, (X z)^2 ∂tiltedIncrement a θ)|≤9*P*|c-a| := by
    apply changedAction_actual_expGrowth_le a c θ P ha0 hc hθ.le hθ1 hP
    · unfold X; fun_prop
    · intro z hz
      rw [abs_pow]
      exact (R41_centered_pow_exp8 hy hz 2 (by decide)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hP)
  have H (U : ℝ) : 2*(U+9*B*P*|c-a|+(9*B*|c-a|)*(8*M*P)) =
      2*U+(A/(T*θ))*|c-a| := by
    dsimp [A,B,P,M,R41_doobMomentTransportConst]
    ring
  constructor
  · have h := R41_actual_doob_moment_transport a c θ hN hp ha0 ha hc hθ hθ1
      hCut hSkew hErr hWidth hsize 1 (by decide) (2*D*|c-a|) (by simpa only [pow_one] using hb₁)
    simp only [pow_one] at h
    refine h.trans_eq ?_
    change 2*(2*D*|c-a|+9*B*P*|c-a|+(9*B*|c-a|)*(8*M*P)) = _
    rw [H]
    ring
  · have h := R41_actual_doob_moment_transport a c θ hN hp ha0 ha hc hθ hθ1
      hCut hSkew hErr hWidth hsize 2 (by decide) (9*P*|c-a|) hb₂
    refine h.trans ?_
    change 2*(9*P*|c-a|+9*B*P*|c-a|+(9*B*|c-a|)*(8*M*P)) ≤ _
    rw [H  (9*P*|c-a|)]
    have hn : A/(T*θ)≤A := div_le_self hA hTθ
    have h := mul_le_mul_of_nonneg_right hn (abs_nonneg (c-a))
    nlinarith only [h]

#print axioms R41_doob_moment_rates
end StrongMaximalEndpoint
