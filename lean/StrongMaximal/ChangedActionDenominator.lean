import StrongMaximal.ChangedActionSpectralRates
import StrongMaximal.TiltedPayoffUniformFloor

open MeasureTheory
open scoped ENNReal
namespace StrongMaximalEndpoint

noncomputable def R41_zeroConst : ℝ :=
  90000 + 52*(6*16^6*52^3) + R41_geomConst 1 + 1156*(6*16^6*4^3)

theorem R41_tiltedZeroBudget_le (a θ : ℝ) (m : ℕ) (hm : 3 ≤ m)
    (ha : |a| ≤ 3) (hθ : θ ≤ 1/12) :
    tiltedZeroBudget a θ m ≤ R41_zeroConst / ((m+3:ℕ):ℝ) := by
  let t := m+3
  have ht : 0 < t := by unfold t; omega
  have h52 := mul_le_mul_of_nonneg_left (R41_cutoff_exp_inverse t ht (A:=52) (by norm_num))
    (show 0 ≤ (52:ℝ) by norm_num)
  have h4 := mul_le_mul_of_nonneg_left (R41_cutoff_exp_inverse t ht (A:=4) (by norm_num))
    (show 0 ≤ (1156:ℝ) by norm_num)
  have hg := R41_geometric_spectral_tail a θ m 1 (by omega) ha hθ
  unfold tiltedZeroBudget
  dsimp only
  refine (add_le_add (add_le_add (add_le_add le_rfl h52) hg) h4).trans_eq ?_
  unfold R41_zeroConst
  ring

noncomputable def R41_floorConst : ℝ := Real.exp (-1)*halfNormalFloor/16

theorem R41_floorConst_pos : 0 < R41_floorConst := by
  unfold R41_floorConst
  positivity [halfNormalFloor_pos]

theorem R41_moment_denominator_floor (a θ : ℝ) {N : ℕ} (hN : 0 < N)
    (m : ℕ) (hm : 3 ≤ m)
    (ha : |a| ≤ 3) (hθ0 : 0 < θ) (hθ : θ ≤ 1/12)
    (hL : 1 ≤ numericTiltedCutoff (m+3))
    (hκ : |tiltedSkewness a θ (m+3)| ≤ 1)
    (hb : R41_zeroConst / ((m+3:ℕ):ℝ) ≤ Real.pi*halfNormalFloor)
    (hwidth : θ⁻¹ ≤ tiltedStandardDeviation a θ (m+3)/2) :
    R41_floorConst*terminalTiltMoment N 0 θ/tiltedStandardDeviation a θ (m+2) ≤
      (centeredWeightedPayoff a θ N (m+3) 0).toReal := by
  have hθ1 : θ < 1 := by linarith
  let M := terminalTiltMoment N 0 θ
  let s := tiltedStandardDeviation a θ (m+2)
  let u := tiltedStandardDeviation a θ (m+3)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) hθ1
  have hu : 0 < u := tiltedStandardDeviation_pos a θ (by omega) hθ1
  have hM : 0 < M := by unfold M; rw [terminalTiltMass_exact N hθ0 hθ1]; positivity
  have hsu : u ≤ 2*s := by
    simpa [u,s,Nat.add_assoc] using
      (tiltedStd_succ_le_two a θ (t:=m+2) (by omega) hθ1)
  have hD := centeredWeightedPayoff_terminal_mass_floor a θ hN m ha hθ0 hθ hL hκ
    ((R41_tiltedZeroBudget_le a θ m hm ha hθ).trans hb) hwidth
  have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (centeredPayoff_le a θ hN (m+3) hθ0 hθ1 0)
  have hD' := ENNReal.toReal_mono hfinite hD
  rw [ENNReal.toReal_ofReal (by positivity [halfNormalFloor_pos])] at hD'
  change Real.exp (-1)*halfNormalFloor*M/(8*u) ≤ _ at hD'
  change R41_floorConst*M/s ≤ _
  refine le_trans ?_ hD'
  unfold R41_floorConst
  rw [show Real.exp (-1)*halfNormalFloor/16*M/s =
    Real.exp (-1)*halfNormalFloor*M/(16*s) by ring]
  exact div_le_div_of_nonneg_left (by positivity [halfNormalFloor_pos]) (by positivity) (by linarith)

#print axioms R41_tiltedZeroBudget_le
#print axioms R41_moment_denominator_floor
end StrongMaximalEndpoint
