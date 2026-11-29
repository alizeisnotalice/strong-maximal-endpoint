import StrongMaximal.TiltedTerminalMoments
import StrongMaximal.TiltedHigherDerivatives
import Mathlib.Analysis.Convolution

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem centeredWeightedPayoff_toReal_eq_shifted_convolution (a θ : ℝ) (N : ℕ)
    {k : ℕ} (hk : 0 < k) (hθ : θ < 1) (x : ℝ) :
    (centeredWeightedPayoff a θ N (k+1) x).toReal =
      ∫ u : ℝ, (terminalTiltWeight N θ u).toReal * actualCenteredTiltedDensity a θ k (x-u) := by
  let d := actualCenteredTiltedDensity a θ k
  let f : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (d z)*terminalTiltWeight N θ (x-z)
  have hd : Measurable d := by
    unfold d actualCenteredTiltedDensity
    exact measurable_const.mul ((actualTiltedStandardizedDensity_continuous a θ hk).measurable.comp
      (measurable_id.div_const _))
  have hd0 (z : ℝ) : 0 ≤ d z := by
    unfold d actualCenteredTiltedDensity
    exact mul_nonneg (inv_nonneg.mpr (tiltedStandardDeviation_pos a θ (by omega) hθ).le)
      (actualTiltedStandardizedDensity_nonneg a θ k hθ _)
  have hw (z : ℝ) : terminalTiltWeight N θ z ≠ ⊤ := by
    unfold terminalTiltWeight weightExp upperPayoffModel
    split <;> exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp hd).mul
    ((measurable_terminalTiltWeight N θ).comp (measurable_const.sub measurable_id))
  have ht : ∀ᵐ z ∂(volume:Measure ℝ), f z < ⊤ :=
    Filter.Eventually.of_forall fun z => lt_top_iff_ne_top.2
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hw _))
  rw [centeredWeightedPayoff_eq_density a θ N hk hθ x]
  change (∫⁻ z, f z).toReal = _
  rw [← integral_toReal hf.aemeasurable ht]
  have he := integral_sub_left_eq_self (fun z : ℝ => (f z).toReal) volume x
  rw [← he]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [f]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hd0 _), sub_sub_cancel]
  exact mul_comm _ _

theorem normalizedTiltedPayoff_eq_physical_kernel (a θ : ℝ) (N : ℕ)
    {k : ℕ} (hk : 0 < k) (hθ : θ < 1) (x : ℝ) :
    normalizedTiltedPayoff a θ N (k+1) x =
      (∫ u : ℝ, (terminalTiltWeight N θ u).toReal * actualCenteredTiltedDensity a θ k (x-u)) /
        (centeredWeightedPayoff a θ N (k+2) 0).toReal := by
  unfold normalizedTiltedPayoff
  rw [ENNReal.toReal_div, centeredWeightedPayoff_toReal_eq_shifted_convolution a θ N hk hθ]
#print axioms centeredWeightedPayoff_toReal_eq_shifted_convolution
#print axioms normalizedTiltedPayoff_eq_physical_kernel
end StrongMaximalEndpoint
