import StrongMaximal.TiltedPayoffConvolution
import StrongMaximal.TiltedOrderZeroInversion

namespace StrongMaximalEndpoint
open MeasureTheory Set
open scoped ENNReal

noncomputable def halfNormalFloor : ℝ := Real.exp (-1/8)/(2*Real.sqrt (2*Real.pi))

theorem halfNormalFloor_pos : 0 < halfNormalFloor := by
  unfold halfNormalFloor
  positivity

theorem signedEdgeworth_halfNormalFloor {κ v : ℝ} (hκ : |κ| ≤ 1) (hv : |v| ≤ 1/2) :
    halfNormalFloor ≤ edgeRef κ v := by
  have hv2 : v^2 ≤ (1/2:ℝ)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rwa [sq_abs] at h
  have hv3 : |v|^3 ≤ (1/2:ℝ)^3 := pow_le_pow_left₀ (abs_nonneg v) hv 3
  have hpoly : |3*v-v^3| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_pow, (show |(3:ℝ)|=3 by norm_num)]
    linarith only [hv,hv3]
  have hp : κ*(3*v-v^3) ≤ 2 := by
    have h := mul_le_mul hκ hpoly (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    rw [one_mul, ← abs_mul] at h
    exact (le_abs_self _).trans h
  have hf : 1/2 ≤ 1-κ/6*(3*v-v^3) := by linarith only [hp]
  have he : Real.exp (-1/8) ≤ Real.exp (-(v^2/2)) := Real.exp_le_exp.mpr (by linarith only [hv2])
  unfold halfNormalFloor edgeRef edgeG3
  rw [edgeG_closed]
  calc
    _ = ((Real.sqrt (2*Real.pi))⁻¹*Real.exp (-1/8))*(1/2) := by ring
    _ ≤ ((Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(v^2/2)))*
        (1-κ/6*(3*v-v^3)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hf (by norm_num) (by positivity)
    _ = _ := by ring

noncomputable def tiltedZeroBudget (a θ : ℝ) (m : ℕ) : ℝ :=
  let n := m+3
  let L := numericTiltedCutoff n
  let s := tiltedStandardDeviation a θ n
  90000/(n:ℝ)+52*Real.exp (-L^2/52)+2*(1/Real.sqrt 2)^m*s^2+1156*Real.exp (-L^2/4)

theorem actualCenteredTiltedDensity_mid_floor (a θ : ℝ) (m : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff (m+3))
    (hκ : |tiltedSkewness a θ (m+3)| ≤ 1)
    (hb : tiltedZeroBudget a θ m ≤ Real.pi*halfNormalFloor)
    {z : ℝ} (hz : |z| ≤ tiltedStandardDeviation a θ (m+3)/2) :
    halfNormalFloor/(2*tiltedStandardDeviation a θ (m+3)) ≤ actualCenteredTiltedDensity a θ (m+2) z := by
  let s := tiltedStandardDeviation a θ (m+3)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) (by linarith)
  have hz' : |z/s| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    simpa [div_eq_mul_inv, mul_comm] using hz
  have hRef := signedEdgeworth_halfNormalFloor hκ hz'
  have hRef' := mul_le_mul_of_nonneg_left hRef (inv_pos.mpr hs).le
  have hh := actualCenteredTiltedDensity_value_error a θ m ha hθ0 hθ hL z
  change |actualCenteredTiltedDensity a θ (m+2) z-
    s⁻¹*edgeRef (tiltedSkewness a θ (m+3)) (z/s)| ≤ tiltedZeroBudget a θ m/(2*Real.pi*s) at hh
  have hbound : tiltedZeroBudget a θ m/(2*Real.pi*s) ≤ halfNormalFloor/(2*s) := by
    calc
      _ ≤ Real.pi*halfNormalFloor/(2*Real.pi*s) :=
        div_le_div_of_nonneg_right hb (by positivity)
      _ = _ := by field_simp [Real.pi_ne_zero, hs.ne']
  have hminus := (abs_le.mp (hh.trans hbound)).1
  change halfNormalFloor/(2*s) ≤ _
  have he : s⁻¹*halfNormalFloor = 2*(halfNormalFloor/(2*s)) := by field_simp [hs.ne']
  rw [he] at hRef'
  linarith only [hminus,hRef']

theorem terminalTiltWeight_negative_floor (N : ℕ) {θ z : ℝ}
    (hθ : 0 < θ) (hz : z ∈ Icc 0 θ⁻¹) :
    ENNReal.ofReal (Real.exp (-1)) ≤ terminalTiltWeight N θ (-z) := by
  have hE : Real.exp (-1) ≤ Real.exp (θ*(-z)) := by
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_left hz.2 hθ.le
    rw [mul_inv_cancel₀ hθ.ne'] at he
    linarith
  have hP : 1 ≤ upperPayoffModel N (-z) := by
    unfold upperPayoffModel
    rw [ite_eq_right (not_lt_of_ge (neg_nonpos.mpr hz.1)), ← ENNReal.ofReal_one]
    have hd : (-z)/(N:ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.1) (by positivity)
    exact ENNReal.ofReal_le_ofReal (by linarith only [hd])
  unfold terminalTiltWeight weightExp
  calc
    _ ≤ ENNReal.ofReal (Real.exp (θ*(-z))) := ENNReal.ofReal_le_ofReal hE
    _ = ENNReal.ofReal (Real.exp (θ*(-z)))*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)

/-- A genuine finite denominator floor for the actual tilted payoff,
on the numerical moderate-deviation region where the density comparison
certifies a positive floor over the whole terminal window. -/
theorem centeredWeightedPayoff_normalization_floor (a θ : ℝ) (N m : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff (m+3))
    (hκ : |tiltedSkewness a θ (m+3)| ≤ 1)
    (hb : tiltedZeroBudget a θ m ≤ Real.pi*halfNormalFloor)
    (hwidth : θ⁻¹ ≤ tiltedStandardDeviation a θ (m+3)/2) :
    ENNReal.ofReal (Real.exp (-1)*halfNormalFloor/
      (2*θ*tiltedStandardDeviation a θ (m+3))) ≤ centeredWeightedPayoff a θ N (m+3) 0 := by
  let s := tiltedStandardDeviation a θ (m+3)
  let T := Icc (0:ℝ) θ⁻¹
  let d := halfNormalFloor/(2*s)
  let g := fun z : ℝ => ENNReal.ofReal (actualCenteredTiltedDensity a θ (m+2) z)*
    terminalTiltWeight N θ (0-z)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) (by linarith)
  have hd : 0 ≤ d := div_nonneg halfNormalFloor_pos.le (by positivity)
  have hG : centeredWeightedPayoff a θ N (m+3) 0 = ∫⁻ z, g z :=
    centeredWeightedPayoff_eq_density a θ N (k:=m+2) (by omega) (by linarith) 0
  rw [hG]
  have hpt : ∀ᵐ z ∂((volume:Measure ℝ).restrict T),
      ENNReal.ofReal (d*Real.exp (-1)) ≤ g z := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=(0:ℝ)) (b:=θ⁻¹))] with z hz
    have hza : |z| ≤ s/2 := by
      rw [abs_of_nonneg hz.1]
      exact hz.2.trans hwidth
    have hD := actualCenteredTiltedDensity_mid_floor a θ m ha hθ0.le hθ hL hκ hb hza
    rw [ENNReal.ofReal_mul hd]
    unfold g
    rw [zero_sub]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hD)
      (terminalTiltWeight_negative_floor N hθ0 hz) (by positivity) (by positivity)
  calc
    _ = ∫⁻ _ : ℝ in T, ENNReal.ofReal (d*Real.exp (-1)) := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (mul_nonneg hd (Real.exp_nonneg _))]
      congr 1
      change Real.exp (-1)*halfNormalFloor/(2*θ*s) = (d*Real.exp (-1))*θ⁻¹
      unfold d
      field_simp [hθ0.ne',hs.ne'] <;> ring
    _ ≤ ∫⁻ z in T, g z := lintegral_mono_ae hpt
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

#print axioms signedEdgeworth_halfNormalFloor
#print axioms actualCenteredTiltedDensity_mid_floor
#print axioms centeredWeightedPayoff_normalization_floor
end StrongMaximalEndpoint
