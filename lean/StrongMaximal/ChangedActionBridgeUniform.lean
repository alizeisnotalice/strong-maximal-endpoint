import StrongMaximal.ChangedActionBellmanNearRate
import StrongMaximal.ChangedActionAllPayoff

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

theorem R41_bridge_log_uniform (a c θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (hθ : 0<θ) (hθ1 : θ≤1/12)
    (ha0 : 0≤a) (ha : a≤3) (hc : 0≤c)
    (hCut : (16:ℝ)^6≤((p+4:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4≤((p+4:ℕ):ℝ)*θ^2) :
    let t := p+3
    let r := ((t+1:ℕ):ℝ)*saddleMean a θ
    Real.log (((∫⁻ z,referencePayoff a N t (r-z) ∂incrementLaw c)/
      referencePayoff a N (t+1) r).toReal) ≤
      Real.log (actionMGF c θ/actionMGF a θ).toReal +
        48*R41_payoffConst*changedActionMomentConst/((t:ℝ)*θ) := by
  intro t r
  let J := ∫⁻ z,referencePayoff a N t (r-z) ∂incrementLaw c
  let V := referencePayoff a N (t+1) r
  let M := (actionMGF c θ/actionMGF a θ).toReal
  let H := ∫ z, normalizedTiltedPayoff a θ N t (saddleMean a θ-z) ∂tiltedIncrement c θ
  have hη : θ<1 := by linarith
  have hH := R41_all_action_normalized_payoff a c θ hN hp hθ hθ1 ha0 ha hc hCut hSkew hErr hWidth
  have hM (d : ℝ) : 0<(actionMGF d θ).toReal :=
    ENNReal.toReal_pos (actionMGF_pos d θ hη).ne' (actionMGF_ne_top d θ hη)
  have hMp : 0<M := by unfold M; rw [ENNReal.toReal_div]; exact div_pos (hM c) (hM a)
  obtain ⟨hJ0,hJt⟩ := R41_payoff_kernel_finite_pos a c θ hN t r hθ hη
  obtain ⟨hV0,hVt⟩ := R41_referencePayoff_finite_pos a θ hN (t+1) r hθ hη
  have hPos : 0<(J/V).toReal := by
    rw [ENNReal.toReal_div]
    exact div_pos (ENNReal.toReal_pos hJ0 hJt) (ENNReal.toReal_pos hV0 hVt)
  have heq : (J/V).toReal=M*H := normalizedPayoffBridge_real a c θ hN t hθ hη
  rw [heq] at hPos
  have hHp : 0<H := pos_of_mul_pos_right hPos hMp.le
  change Real.log (J/V).toReal ≤ Real.log M+_
  rw [heq,Real.log_mul hMp.ne' hHp.ne']
  have h := Real.log_le_sub_one_of_pos hHp
  have h' := (le_abs_self (H-1)).trans hH
  linarith only [h,h']

#print axioms R41_bridge_log_uniform
end StrongMaximalEndpoint
