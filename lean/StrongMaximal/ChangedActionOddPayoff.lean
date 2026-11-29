import StrongMaximal.TiltedPayoffCenter
import StrongMaximal.ChangedActionSpectralRates

open MeasureTheory
open scoped ENNReal
namespace StrongMaximalEndpoint

/-- Retaining the cancellation of the center value at odd orders saves one
power of the standard deviation compared with the uniform spatial bound. -/
theorem normalizedTiltedPayoff_odd_coefficient_le (a θ : ℝ) {N k : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (j : ℕ)
    (S lam G B : ℝ) (hS : 0 < S) (hlam : 0 < lam) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hFloor : lam * terminalTiltMoment N 0 θ / S ≤
      (centeredWeightedPayoff a θ N (k+2) 0).toReal)
    (hd : ContDiff ℝ (j+1) (actualCenteredTiltedDensity a θ k))
    (levels : ℕ → ℝ)
    (hlevels : ∀ i ≤ j+1, ∀ x,
      |iteratedDeriv i (actualCenteredTiltedDensity a θ k) x| ≤ levels i)
    (hLp : levels (j+1) ≤ B/S^(j+2))
    (hcenter : |iteratedDeriv j (actualCenteredTiltedDensity a θ k) 0| ≤ G/S^(j+2)) :
    |iteratedDeriv j (normalizedTiltedPayoff a θ N (k+1)) 0| ≤
      (G+2*B)/(lam*θ*S^(j+1)) := by
  let D := (centeredWeightedPayoff a θ N (k+2) 0).toReal
  let M := terminalTiltMoment N 0 θ
  let M₁ := terminalTiltMoment N 1 θ
  let A := iteratedDeriv j (normalizedTiltedPayoff a θ N (k+1)) 0
  let U := iteratedDeriv j (actualCenteredTiltedDensity a θ k) 0
  have hθ1 : θ < 1 := by linarith
  have hM : 0 < M := by unfold M; rw [terminalTiltMass_exact N hθ0 hθ1]; positivity
  have hM₁ : 0 ≤ M₁ := by unfold M₁; rw [terminalTiltMoment_exact N 1 hθ0 hθ1]; positivity
  have hD : 0 < D := (show 0 < lam*M/S by positivity).trans_le hFloor
  have hM1 : M₁ ≤ (2/θ)*M := by
    apply (div_le_iff₀ hM).mp
    have h := terminalTiltMoment_normalized_le hN 1 hθ0 (by linarith)
    simpa [M₁,M,div_eq_mul_inv] using h
  have hE : |A-M*U/D| ≤ levels (j+1)*M₁/D :=
    normalizedTiltedPayoff_center_shift_error a θ hN hk hθ0 hθ1 _ _ le_rfl hd levels hlevels
  have hnum : levels (j+1)*M₁+M*|U| ≤
      (M/S^(j+2))*(G+2*B/θ) := by
    have hx := mul_le_mul hLp hM1 hM₁ (by positivity : 0 ≤ B/S^(j+2))
    have hy := mul_le_mul_of_nonneg_left hcenter hM.le
    refine (add_le_add hx hy).trans_eq ?_
    ring
  have h0 : 0 ≤ (M/S^(j+2))*(G+2*B/θ) := by positivity
  have hsmall : G+2*B/θ ≤ (G+2*B)/θ := by
    apply (le_div_iff₀ hθ0).2
    rw [add_mul,div_mul_cancel₀ _ hθ0.ne']
    linarith [mul_le_mul_of_nonneg_left (show θ ≤ 1 by linarith) hG]
  calc
    |A| ≤ |A-M*U/D|+|M*U/D| := by
      have h := abs_add_le (A-M*U/D) (M*U/D)
      rw [sub_add_cancel] at h
      exact h
    _ ≤ (levels (j+1)*M₁+M*|U|)/D := by
      rw [abs_div,abs_mul,abs_of_nonneg hD.le,abs_of_nonneg hM.le,add_div]
      exact add_le_add hE le_rfl
    _ ≤ (M/S^(j+2))*(G+2*B/θ)/D := div_le_div_of_nonneg_right hnum hD.le
    _ ≤ (M/S^(j+2))*(G+2*B/θ)/(lam*M/S) :=
      div_le_div_of_nonneg_left h0 (by positivity) hFloor
    _ = (G+2*B/θ)/(lam*S^(j+1)) := by
      rw [show S^(j+2)=S^(j+1)*S by rw [← pow_succ]]
      field_simp [hS.ne',hlam.ne',hM.ne']
      <;> ring
    _ ≤ ((G+2*B)/θ)/(lam*S^(j+1)) :=
      div_le_div_of_nonneg_right hsmall (by positivity)
    _ = _ := by ring

theorem normalizedTiltedPayoff_uniform_coefficient_sized (a θ : ℝ) {N k : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hθ0 : 0 < θ) (hθ : θ < 1) (j n : ℕ) (hj : j ≤ n)
    (S lam B : ℝ) (hS : 0 < S) (hlam : 0 < lam)
    (hFloor : lam*terminalTiltMoment N 0 θ/S ≤
      (centeredWeightedPayoff a θ N (k+2) 0).toReal)
    (hd : ContDiff ℝ n (actualCenteredTiltedDensity a θ k))
    (levels : ℕ → ℝ)
    (hlevels : ∀ i ≤ n, ∀ x,
      |iteratedDeriv i (actualCenteredTiltedDensity a θ k) x| ≤ levels i)
    (hL : levels j ≤ B/S^(j+1)) (x : ℝ) :
    |iteratedDeriv j (normalizedTiltedPayoff a θ N (k+1)) x| ≤ B/(lam*S^j) := by
  let M := terminalTiltMoment N 0 θ
  let D := lam*M/S
  have hM : 0 < M := by unfold M; rw [terminalTiltMass_exact N hθ0 hθ]; positivity
  have hD : 0 < D := by unfold D; positivity
  have hf : centeredWeightedPayoff a θ N (k+2) 0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (centeredPayoff_le a θ hN (k+2) hθ0 hθ 0)
  have hFloor' : ENNReal.ofReal D ≤ centeredWeightedPayoff a θ N (k+2) 0 := by
    rwa [ENNReal.ofReal_le_iff_le_toReal hf]
  have hbd := normalizedTiltedPayoff_spatial_deriv_le a θ hN hk hθ0 hθ n hd levels hlevels hD hFloor' j hj x
  rw [← terminalTiltMass_exact N hθ0 hθ] at hbd
  change _ ≤ M*levels j/D at hbd
  calc
    _ ≤ M*levels j/D := hbd
    _ ≤ M*(B/S^(j+1))/D := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL hM.le) hD.le
    _ = _ := by unfold D; rw [pow_succ]; field_simp [hS.ne',hlam.ne',hM.ne'] <;> ring

#print axioms normalizedTiltedPayoff_odd_coefficient_le
#print axioms normalizedTiltedPayoff_uniform_coefficient_sized
end StrongMaximalEndpoint
