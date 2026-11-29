import StrongMaximal.TiltedPayoffDifferentiation
import StrongMaximal.TiltedPayoffFloor

namespace StrongMaximalEndpoint
open MeasureTheory Filter
open scoped ENNReal

theorem normalizedTiltedPayoff_spatial_deriv (a θ : ℝ) (N : ℕ) {k : ℕ}
    (hk : 0 < k) (hθ0 : 0 < θ) (hθ : θ < 1) (n : ℕ)
    (hd : ContDiff ℝ n (actualCenteredTiltedDensity a θ k)) (B : ℕ → ℝ)
    (hB : ∀ j ≤ n, ∀ x, |iteratedDeriv j (actualCenteredTiltedDensity a θ k) x| ≤ B j) :
    ContDiff ℝ n (normalizedTiltedPayoff a θ N (k+1)) ∧
    ∀ j ≤ n, ∀ x, iteratedDeriv j (normalizedTiltedPayoff a θ N (k+1)) x =
      (∫ u : ℝ, (terminalTiltWeight N θ u).toReal *
        iteratedDeriv j (actualCenteredTiltedDensity a θ k) (x-u)) /
          (centeredWeightedPayoff a θ N (k+2) 0).toReal := by
  let w := fun u : ℝ => (terminalTiltWeight N θ u).toReal
  let f := actualCenteredTiltedDensity a θ k
  let D := (centeredWeightedPayoff a θ N (k+2) 0).toReal
  let g := fun x => ∫ u : ℝ, w u * f (x-u)
  have hw : Integrable w := terminalTiltWeight_toReal_integrable N hθ0 hθ
  have hg : ContDiff ℝ n g := contDiff_integrable_kernel hw n hd B hB
  have he : normalizedTiltedPayoff a θ N (k+1) = fun x => g x * D⁻¹ := by
    funext x
    rw [normalizedTiltedPayoff_eq_physical_kernel a θ N hk hθ, div_eq_mul_inv]
  rw [he]
  refine ⟨hg.mul contDiff_const, ?_⟩
  intro j hj x
  rw [iteratedDeriv_mul_const_field g D⁻¹,
    iteratedDeriv_integrable_kernel hw n hd B hB j hj, div_eq_mul_inv]

theorem normalizedTiltedPayoff_spatial_deriv_le (a θ : ℝ) {N k : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hθ0 : 0 < θ) (hθ : θ < 1) (n : ℕ)
    (hd : ContDiff ℝ n (actualCenteredTiltedDensity a θ k)) (B : ℕ → ℝ)
    (hB : ∀ j ≤ n, ∀ x, |iteratedDeriv j (actualCenteredTiltedDensity a θ k) x| ≤ B j)
    {D : ℝ} (hD : 0 < D)
    (hFloor : ENNReal.ofReal D ≤ centeredWeightedPayoff a θ N (k+2) 0) :
    ∀ j ≤ n, ∀ x, |iteratedDeriv j (normalizedTiltedPayoff a θ N (k+1)) x| ≤
      (1/(θ*(1-θ))+1/(N*θ^2))*B j/D := by
  let w := fun u : ℝ => (terminalTiltWeight N θ u).toReal
  have hw : Integrable w := terminalTiltWeight_toReal_integrable N hθ0 hθ
  have hG := centeredPayoff_le a θ hN (k+2) hθ0 hθ 0
  have hGfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG
  have hR := ENNReal.toReal_mono hGfinite hFloor
  rw [ENNReal.toReal_ofReal hD.le] at hR
  intro j hj x
  have he := (normalizedTiltedPayoff_spatial_deriv a θ N hk hθ0 hθ n hd B hB).2 j hj x
  rw [he, abs_div,abs_of_nonneg ENNReal.toReal_nonneg]
  have hB0 : 0 ≤ B j := (abs_nonneg _).trans (hB j hj x)
  have hI : (∫ u : ℝ, w u) =
      1/(θ*(1-θ))+1/(N*θ^2) := by
    rw [← terminalTiltMass_exact N hθ0 hθ]
    simp [terminalTiltMoment,w]
  have hm : AEStronglyMeasurable (fun u : ℝ => w u *
      iteratedDeriv j (actualCenteredTiltedDensity a θ k) (x-u)) volume :=
    hw.aestronglyMeasurable.mul
      ((hd.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hDom (u : ℝ) : ‖w u * iteratedDeriv j (actualCenteredTiltedDensity a θ k) (x-u)‖ ≤
      w u * B j := by
    rw [norm_mul,Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ w u from ENNReal.toReal_nonneg), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB j hj _) ENNReal.toReal_nonneg
  have hi : Integrable (fun u : ℝ => w u *
      iteratedDeriv j (actualCenteredTiltedDensity a θ k) (x-u)) :=
    (hw.mul_const _).mono' hm (Eventually.of_forall hDom)
  have hb : |∫ u : ℝ, w u * iteratedDeriv j (actualCenteredTiltedDensity a θ k) (x-u)| ≤
      (1/(θ*(1-θ))+1/(N*θ^2))*B j := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ u : ℝ, w u * B j := integral_mono hi.norm (hw.mul_const _) hDom
      _ = _ := by rw [integral_mul_const,hI]
  exact (div_le_div_of_nonneg_right hb (hD.le.trans hR)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hb) hD hR)

#print axioms normalizedTiltedPayoff_spatial_deriv
#print axioms normalizedTiltedPayoff_spatial_deriv_le
end StrongMaximalEndpoint
