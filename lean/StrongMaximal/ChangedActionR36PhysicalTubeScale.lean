import StrongMaximal.ChangedActionR36PotentialNumeric
import StrongMaximal.ChangedActionR36SignedSaddleCalibration
import StrongMaximal.ChangedActionR36SignedLaplace

namespace StrongMaximalEndpoint
open scoped ENNReal

/-- Upper variance and lower untilted variance bounds for the actual family. -/
theorem R36_tube_variance_band (a θ : ℝ) (ha : |a|≤3) (hθ : |θ|≤1/12) :
    (1/4:ℝ)≤tiltedVariance a θ ∧ tiltedVariance a θ≤13 := by
  have h := abs_le.mp hθ
  have hd : 0<1-θ := by linarith only [h.2]
  have hi₀ : (1/2:ℝ)≤(1-θ)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hd).2 (by linarith only [h.1])
  have hi₁ : (1-θ)⁻¹≤2 := by
    rw [← one_div]
    exact (div_le_iff₀ hd).2 (by linarith only [h.2])
  let q := tiltedActionP a θ
  have hq₀ : 0≤q := tiltedActionP_nonneg a θ
  have hq₁ : q≤1 := tiltedActionP_le_one a θ
  have hq₂ : 0≤1-q := sub_nonneg.mpr hq₁
  have hA₀ : 0≤a^2 := sq_nonneg _
  have hA₁ : a^2≤9 := by
    have H := pow_le_pow_left₀ (abs_nonneg a) ha (2:ℕ)
    rw [sq_abs] at H
    norm_num at H
    exact H
  have hs₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hi₀ (2:ℕ)
  have hs₁ := pow_le_pow_left₀ (by positivity : 0≤(1-θ)⁻¹) hi₁ (2:ℕ)
  have hp : a^2*q*(1-q)≤9 := by
    have hQ : q*(1-q)≤1 := by
      simpa using (mul_le_mul hq₁ (show 1-q≤1 by linarith only [hq₀]) hq₂
        (by norm_num : (0:ℝ)≤1))
    have H := mul_le_mul hA₁ hQ (mul_nonneg hq₀ hq₂) (by norm_num : (0:ℝ)≤9)
    nlinarith only [H]
  change _≤(1-θ)⁻¹^2+a^2*q*(1-q) ∧ (1-θ)⁻¹^2+a^2*q*(1-q)≤_
  exact ⟨by nlinarith only [hs₀,mul_nonneg (mul_nonneg hA₀ hq₀) hq₂],
    by nlinarith only [hs₁,hp]⟩

theorem R36_tube_standardDeviation_upper (a θ : ℝ) (n : ℕ) (ha : |a|≤3) (hθ : |θ|≤1/12) :
    tiltedStandardDeviation a θ n≤4*Real.sqrt (n:ℝ) := by
  have hv := R36_tube_variance_band a θ ha hθ
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
  have H := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hv.2 hn).trans
    (mul_le_mul_of_nonneg_left (show (13:ℝ)≤16 by norm_num) hn))
  unfold tiltedStandardDeviation
  refine H.trans_eq ?_
  rw [mul_comm (n:ℝ) 16, Real.sqrt_mul (by norm_num : (0:ℝ)≤16)]
  rw [show Real.sqrt 16=4 by norm_num]

theorem R36_tube_standardDeviation_zero_lower (a : ℝ) (n : ℕ) :
    Real.sqrt (n:ℝ)≤tiltedStandardDeviation a 0 n := by
  have H := tiltedVariance_one_le a 0 le_rfl (by norm_num)
  unfold tiltedStandardDeviation
  apply Real.sqrt_le_sqrt
  simpa only [mul_one] using mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) n)

theorem R36_tube_actual_likelihood_density (a θ : ℝ) (n : ℕ)
    (hθ : |θ|≤1/12) (hscaled : |(1-θ)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let r := (t:ℝ)*saddleMean a θ
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    (halfNormalFloor/56)*A≤Real.sqrt (t:ℝ)*R41_referenceDensity a t r := by
  intro t r A
  have hF := (R36_both_signed_centered_bounds a θ n hθ hscaled hCut hSkew hErr).2.1
  have ht : 0 < Real.sqrt (t:ℝ) := Real.sqrt_pos.mpr (by unfold t; positivity)
  have h := (div_le_iff₀ ht).mp hF
  have hA : 0≤A := ENNReal.toReal_nonneg
  have he := R36_actual_density_shift_signed a θ (k:=n+15) (by omega)
    (by have hh := (abs_le.mp hθ).2; linarith only [hh]) 0
  change R41_referenceDensity a t (r-0)=A*Real.exp (θ*0)*actualCenteredTiltedDensity a θ (n+15) (-0) at he
  simp only [sub_zero,mul_zero,Real.exp_zero,mul_one,neg_zero] at he
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left h hA]

set_option maxHeartbeats 1800000 in
theorem R36_tube_actual_likelihood_payoff (a θ ρ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 3≤p) (ha : |a|≤3) (hθ : |θ|≤1/12)
    (hρ : |θ|≤ρ) (hτρ : 1≤Real.sqrt ((p+3:ℕ):ℝ)*ρ)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ)) :
    let t := p+3
    let r := (t:ℝ)*saddleMean a θ
    let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
    A/(referencePayoff a N t r).toReal ≤ (6/R41_zeroTiltFloorConst)*Real.sqrt (t:ℝ)*ρ := by
  intro t r A
  let τ := Real.sqrt (t:ℝ)
  have hi := R36_central_saddle_prefactor_relative a θ hN hp ha
    ((le_abs_self θ).trans hθ) hCut hSkew hErr
  have hS := R36_tube_standardDeviation_upper a θ t ha hθ
  have hmax : max 0 θ≤ρ := max_le ((abs_nonneg θ).trans hρ) ((le_abs_self θ).trans hρ)
  have h : tiltedStandardDeviation a θ t*max 0 θ≤(4*τ)*ρ :=
    mul_le_mul hS hmax (le_max_left _ _) (by unfold τ; positivity)
  refine hi.trans ?_
  rw [show (6/R41_zeroTiltFloorConst)*Real.sqrt (t:ℝ)*ρ=(6*τ*ρ)/R41_zeroTiltFloorConst by unfold τ; ring]
  exact div_le_div_of_nonneg_right (by nlinarith only [h,hτρ]) R41_zeroTiltFloorConst_pos.le

set_option maxHeartbeats 1800000 in
theorem R36_tube_predecessor_likelihood_next_density (a θ η : ℝ) (n : ℕ)
    (ha : 0≤a) (ha3 : a≤3) (hθ : |θ|≤1/12) (hscaled : |(1-θ)*a|≤3)
    (hθη : θ≤η) (hη : η<1)
    (hCut : (16:ℝ)^6≤((n+17:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+17:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+17:ℕ):ℝ)) :
    let t := n+16
    let r := ((t+1:ℕ):ℝ)*saddleMean a θ
    let A := (actionMGF a η^t*weightExp (-η*r)).toReal
    r=(t:ℝ)*saddleMean a η →
    A≤(224/halfNormalFloor)*Real.sqrt (t:ℝ)*R41_referenceDensity a (t+1) r := by
  intro t r A hr
  have h := R36_predecessor_saddle_likelihood a θ η r t ha ha3 hθ hθη hη hr
  have eq : n+1+16=t+1 := by unfold t; omega
  have hs := R36_tube_actual_likelihood_density a θ (n+1) hθ hscaled
    (by simpa only [eq] using hCut) (by simpa only [eq] using hSkew) (by simpa only [eq] using hErr)
  simp only [eq] at hs
  have hT : 1≤(t:ℝ) := by unfold t; exact_mod_cast (show 1≤n+16 by omega)
  have hT₀ : 0≤(t:ℝ) := Nat.cast_nonneg _
  have hS : Real.sqrt ((t+1:ℕ):ℝ)≤2*Real.sqrt (t:ℝ) := by
    refine (Real.sqrt_le_sqrt (show ((t+1:ℕ):ℝ)≤4*(t:ℝ) by push_cast; linarith only [hT])).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num]
  let f := R41_referenceDensity a (t+1) r
  have hf : 0≤f := (R41_referenceDensity_bounds ha (t+1) r).1
  have hF : 0<halfNormalFloor := halfNormalFloor_pos
  have hD := (mul_le_mul_of_nonneg_left h (show 0≤halfNormalFloor/56 by positivity)).trans
    (show halfNormalFloor/56*(2*(actionMGF a θ^(t+1)*weightExp (-θ*r)).toReal)≤
      2*(Real.sqrt ((t+1:ℕ):ℝ)*f) by nlinarith only [hs])
  have hi := hD.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS hf) (by norm_num : (0:ℝ)≤2))
  rw [show (224/halfNormalFloor)*Real.sqrt (t:ℝ)*f=
    (4*Real.sqrt (t:ℝ)*f)/(halfNormalFloor/56) by field_simp [hF.ne'] <;> ring]
  exact (le_div_iff₀ (by positivity)).2 (by nlinarith only [hi])

#print axioms R36_tube_variance_band
#print axioms R36_tube_standardDeviation_upper
#print axioms R36_tube_standardDeviation_zero_lower
#print axioms R36_tube_actual_likelihood_density
#print axioms R36_tube_actual_likelihood_payoff
#print axioms R36_tube_predecessor_likelihood_next_density
end StrongMaximalEndpoint
