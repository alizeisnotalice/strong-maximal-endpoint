import StrongMaximal.ChangedActionReferenceMills

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

/-- Integral of any nonnegative test of the physical n-step reference sum. -/
noncomputable def R41_referenceTest (a : ℝ) (F : ℝ → ℝ≥0∞) : ℕ → ℝ → ℝ≥0∞
  | 0 => F
  | t+1 => fun x => ∫⁻ z, R41_referenceTest a F t (x+z) ∂incrementLaw a

theorem R41_referenceTest_measurable (a : ℝ) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) (t : ℕ) : Measurable (R41_referenceTest a F t) := by
  induction t with
  | zero => exact hF
  | succ t ih =>
    exact Measurable.lintegral_prod_right
      (ih.comp (measurable_fst.add measurable_snd : Measurable (fun p : ℝ×ℝ => p.1+p.2)))

/-- Product-level untilt, proved by exact recursion, including time zero. -/
theorem R41_referenceTest_untwist (a θ : ℝ) (hθ : θ < 1)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (t : ℕ) (x : ℝ) :
    R41_referenceTest a F t x =
      actionMGF a θ ^ t *
        (∫⁻ w, weightExp (-θ*(w+(t:ℝ)*saddleMean a θ)) *
          F (x+w+(t:ℝ)*saddleMean a θ) ∂centeredTiltedSum a θ t) := by
  let μ := tiltedIncrement a θ
  let y := saddleMean a θ
  letI : IsProbabilityMeasure μ := tiltedIncrement_probability a θ hθ
  induction t generalizing x with
  | zero =>
    have h0 : centeredTiltedSum a θ 0 = Measure.dirac 0 := by
      unfold centeredTiltedSum
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, sub_zero]
      rw [Measure.map_const, measure_univ, one_smul]
    rw [h0, lintegral_dirac' _ (by fun_prop)]
    simp [R41_referenceTest, weightExp]
  | succ t ih =>
    let Q := centeredTiltedSum a θ t
    letI : IsProbabilityMeasure Q := by
      unfold Q centeredTiltedSum
      exact (Measure.isProbabilityMeasure_map_iff
        (show Measurable (fun z : Fin t → ℝ => (∑ j, z j)-(t:ℝ)*y)
          by fun_prop).aemeasurable).2 inferInstance
    have hG : Measurable (fun z => R41_referenceTest a F t (x+z)) :=
      (R41_referenceTest_measurable a hF t).comp (by fun_prop)
    change (∫⁻ z, R41_referenceTest a F t (x+z) ∂incrementLaw a) = _
    rw [actionMeasure_lintegral_untwist hθ hG, centeredTiltedSum_succ_law a θ hθ t]
    let G := fun w : ℝ => weightExp (-θ*(w+(↑(t+1):ℝ)*y)) *
      F (x+w+(↑(t+1):ℝ)*y)
    let H := fun p : ℝ×ℝ => p.1+p.2-y
    have hmG : Measurable G := by unfold G; fun_prop
    have hmH : Measurable H := by unfold H; fun_prop
    change actionMGF a θ * (∫⁻ z, weightExp (-θ*z) * R41_referenceTest a F t (x+z) ∂μ) =
      actionMGF a θ ^ (t+1) * ∫⁻ w, G w ∂(μ.prod Q).map H
    rw [lintegral_map hmG hmH]
    have hcomp : Measurable (fun p => G (H p)) := hmG.comp hmH
    rw [lintegral_prod _ hcomp.aemeasurable]
    rw [pow_succ', mul_assoc]
    congr 1
    rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right hcomp)]
    apply lintegral_congr
    intro z
    rw [ih]
    rw [← mul_assoc, mul_comm (weightExp _) (actionMGF a θ ^ t), mul_assoc]
    congr 1
    rw [← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr
    intro w
    unfold G H
    rw [← mul_assoc, weightExp_mul, Nat.cast_succ]
    have hw : z+w-y+((t:ℝ)+1)*y = z+w+(t:ℝ)*y := by ring
    rw [hw, show -θ*z+-θ*(w+(t:ℝ)*y) = -θ*(z+w+(t:ℝ)*y) by ring]
    congr 2 <;> ring

#print axioms R41_referenceTest_untwist
end StrongMaximalEndpoint
