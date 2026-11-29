import IncrementFourierDecay
import Mathlib.MeasureTheory.Integral.Pi

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory

/-- The pushforward law of the sum in the paper's fixed-action witness. -/
noncomputable def fixedIncrementSumLaw {n : ℕ} (a : Fin n → ℝ) : Measure ℝ :=
  (Measure.pi (fun i : Fin n => incrementLaw (a i))).map
    (fun z : Fin n → ℝ => ∑ i, z i)

theorem fixedIncrementSum_charFun {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    charFun (fixedIncrementSumLaw a) t = ∏ i : Fin n, charFun (incrementLaw (a i)) t := by
  simp only [fixedIncrementSumLaw, charFun_apply_real]
  rw [integral_map (show Measurable (fun z : Fin n → ℝ => ∑ i, z i) by fun_prop).aemeasurable
      (show Measurable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) by fun_prop).aestronglyMeasurable]
  rw [← integral_fintype_prod_eq_prod]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]

theorem fixedIncrementSum_charFun_norm_le {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    ‖charFun (fixedIncrementSumLaw a) t‖ ≤ (1 / Real.sqrt (1+t^2))^n := by
  rw [fixedIncrementSum_charFun, norm_prod]
  calc
    _ ≤ ∏ _i : Fin n, (1 / Real.sqrt (1+t^2)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => incrementLaw_charFun_norm_le (a i) t)
    _ = _ := by simp

#print axioms fixedIncrementSum_charFun
#print axioms fixedIncrementSum_charFun_norm_le
end StrongMaximalEndpoint
