import StrongMaximal.ChangedActionReferenceMills

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

noncomputable def R40_prefactor : ℝ := halfNormalFloor/16

theorem R40_prefactor_pos : 0<R40_prefactor := by unfold R40_prefactor; positivity [halfNormalFloor_pos]

theorem R40_centered_payoff_prefactor (a θ : ℝ) {N p : ℕ} (hN : 0<N) (hp : 9≤p) (ha : |a|≤3)
    (hθ : 0<θ) (hθ1 : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+3:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+3:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+3:ℕ):ℝ))
    (hWidth : 4≤((p+3:ℕ):ℝ)*θ^2) (hSmall : 2*R41_millsValueConst≤((p+3:ℕ):ℝ)*θ^2) :
    R40_prefactor/((p+3:ℕ):ℝ) ≤ (centeredWeightedPayoff a θ N (p+3) 0).toReal := by
  let T := ((p+3:ℕ):ℝ)
  let S := tiltedStandardDeviation a θ (p+3)
  let M := terminalTiltMoment N 0 θ
  let g := actualCenteredTiltedDensity a θ (p+2) 0
  let V := (centeredWeightedPayoff a θ N (p+3) 0).toReal
  have ht : θ<1 := by linarith
  have hT : 0<T := by unfold T; positivity
  have hT1 : 1≤T := by unfold T; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) p]
  have hS : 0<S := tiltedStandardDeviation_pos a θ (by omega) ht
  have hS2 : S^2≤13*T := by
    unfold S
    rw [tiltedStd_sq a θ (p+3) ht]
    exact (mul_le_mul_of_nonneg_left (tiltedVariance_le_thirteen a θ ha hθ1) hT.le).trans_eq (by ring)
  have hS' : S≤4*T := by
    have H := mul_le_mul_of_nonneg_left hT1 hT.le
    by_contra! hh
    have W := pow_lt_pow_left₀ hh (show 0≤4*T by positivity) (by decide : 2≠0)
    nlinarith only [hS2,H,W]
  have hM : 1≤M := by
    unfold M
    rw [terminalTiltMass_exact N hθ ht]
    have hD : 0<θ*(1-θ) := mul_pos hθ (sub_pos.mpr ht)
    have hD1 : θ*(1-θ)≤1 := by nlinarith only [sq_nonneg θ,hθ1]
    have hI : 1≤1/(θ*(1-θ)) := (le_div_iff₀ hD).mpr (by simpa)
    exact hI.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hc,hk,he,_⟩ := R41_denominator_gate a θ (m:=p) (by omega) ha hθ hθ1 hCut hSkew hErr hWidth
  have hg : halfNormalFloor/(2*S)≤g :=
    actualCenteredTiltedDensity_mid_floor a θ p ha hθ.le hθ1 hc hk
      ((R41_tiltedZeroBudget_le a θ p (by omega) ha hθ1).trans he)
      (by rw [abs_zero]; positivity)
  have hG : 0<g := (show 0<halfNormalFloor/(2*S) by positivity [halfNormalFloor_pos]).trans_le hg
  have hm := R41_mills_value_actual a θ hN hp ha hθ hθ1 hCut hSkew hErr hWidth
  change |V/(M*g)-1|≤R41_millsValueConst/(T*θ^2) at hm
  have hms : R41_millsValueConst/(T*θ^2)≤1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hV : (1/2:ℝ)*(M*g)≤V := by
    apply (le_div_iff₀ (mul_pos (zero_lt_one.trans_le hM) hG)).mp
    linarith only [(abs_le.mp hm).1,hms]
  have hVS : halfNormalFloor/(8*T)≤g :=
    (div_le_div_of_nonneg_left halfNormalFloor_pos.le (show 0<2*S by positivity)
      (by nlinarith only [hS'] : 2*S≤8*T)).trans hg
  have hM' := mul_le_mul_of_nonneg_right hM hG.le
  have hh := mul_le_mul_of_nonneg_left hVS (by norm_num : (0:ℝ)≤1/2)
  have hj := mul_le_mul_of_nonneg_left hM' (by norm_num : (0:ℝ)≤1/2)
  change R40_prefactor/T≤V
  unfold R40_prefactor
  rw [show halfNormalFloor/16/T=(1/2)*(halfNormalFloor/(8*T)) by field_simp <;> ring]
  exact hh.trans (by simpa only [one_mul] using hj.trans hV)

#print axioms R40_centered_payoff_prefactor
end StrongMaximalEndpoint
