import StrongMaximal.ReceiverBox

namespace StrongMaximalEndpoint

open Set MeasureTheory
open scoped ENNReal

/-- Uniform probability on a nondegenerate real interval. -/
noncomputable def intervalUniform (a b : ℝ) : Measure ℝ :=
  (volume (Icc a b))⁻¹ • volume.restrict (Icc a b)

theorem intervalUniform_probability {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (intervalUniform a b) := by
  constructor
  simp only [intervalUniform, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  have hz : volume (Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
  have hf : volume (Icc a b) ≠ ∞ := by simp [Real.volume_Icc]
  exact ENNReal.inv_mul_cancel hz hf

/-- Normalizing the full rectangle gives exactly the product of its uniform
coordinate laws. This equality applies to arbitrary measurable events. -/
theorem rectUniform_product {n : ℕ} (R : Rect n) :
    (volume R.carrier)⁻¹ • (volume : Measure (Fin n → ℝ)).restrict R.carrier =
      Measure.pi (fun i => intervalUniform (R.lo i) (R.hi i)) := by
  let I : Fin n → Set ℝ := fun i => Icc (R.lo i) (R.hi i)
  have (i : Fin n) : IsProbabilityMeasure (intervalUniform (R.lo i) (R.hi i)) :=
    intervalUniform_probability (R.lt i)
  rw [restrict_volume_rect]
  have hvol : volume R.carrier = ∏ i, volume (I i) := by
    rw [Rect.carrier, ← pi_univ_Icc, volume_pi_pi]
  rw [hvol]
  symm
  apply Measure.pi_eq
  intro s hs
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, intervalUniform]
  simp_rw [mul_comm (_⁻¹ : ℝ≥0∞), ← div_eq_mul_inv]
  exact (ENNReal.prod_div_distrib_of_ne_top
    (fun i _ => by simp [I, Real.volume_Icc])).symm

#print axioms intervalUniform_probability
#print axioms rectUniform_product

end StrongMaximalEndpoint
