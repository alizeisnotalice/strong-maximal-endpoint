import FixedCDFRate
import StrongMaximal.ChangedActionR44TerminalTailTransfer

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory

/-- The fixed-array Edgeworth theorem applied to *the same* actual,
constant-action centered law that occurs in the finite payoff. -/
theorem R44_actual_centered_edgeworth (a d : ℝ) (n : ℕ) (hn : 0<n)
    (hN : 16^6≤n+1) (ha : |a|≤3) :
    let t : ℕ := n+1
    let S := Real.sqrt ((t:ℝ)*fourierVar a)
    let z := d/S
    let κ := ((t:ℝ)*fourierK3 a)/S^3
    |(centeredTiltedSum a 0 t).real (Iio d) -
      ((∫ u : ℝ in Iic z,edgeG u)-κ/6*edgeG2 z)|≤edgeCDFRateConst/(t:ℝ) := by
  intro t S z κ
  let A : Fin (n+1)→ℝ := fun _ => a
  have haA (i : Fin (n+1)) : |A i|≤3 := ha
  have hy : saddleMean a 0=fourierMean a := by
    simp [saddleMean,tiltedActionP,actionP,fourierMean,fourierP]
  have hC : (∑ i, fourierMean (A i))=(t:ℝ)*saddleMean a 0 := by simp [A,t,hy,nsmul_eq_mul]
  have hS : Real.sqrt (∑ i, fourierVar (A i))=S := by simp [S,A,t,nsmul_eq_mul]
  have hK : (∑ i, fourierK3 (A i))=(t:ℝ)*fourierK3 a := by simp [A,t,nsmul_eq_mul]
  have hw : centeredScaledFixedLaw A ((t:ℝ)*saddleMean a 0) S =
      (centeredTiltedSum a 0 t).map (fun u : ℝ => S⁻¹*u) := by
    unfold centeredScaledFixedLaw
    congr 1
    unfold centeredTiltedSum fixedIncrementSumLaw t A
    rw [R41_tiltedIncrement_zero,Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let μ := centeredTiltedSum a 0 t
  have hs : 0<S := by
    have H : 0 < (t:ℝ) := by unfold t; positivity
    have V : (t:ℝ)≤∑ i, fourierVar (A i) := (fixed_total_var_bounds A haA).1
    rw [← hS]
    exact Real.sqrt_pos.2 (H.trans_le V)
  have B : ((fun u : ℝ => S⁻¹*u) ⁻¹' Iic z)=Iic d := by
    ext u
    change S⁻¹*u≤d/S ↔ u≤d
    rw [mul_comm S⁻¹ u,← div_eq_mul_inv,div_le_div_iff_of_pos_right hs]
  have hAtom : μ {d}=0 := by
    have H := centeredTiltedSum_actual_density a 0 (k:=n) hn (by norm_num)
    unfold μ t
    rw [H]
    rw [withDensity_apply _ (measurableSet_singleton d)]
    simp
  have hClosed : μ (Iic d)=μ (Iio d) := by
    have he : Iio d ∪ {d}=Iic d := by ext u; simp
    rw [← he,measure_union (disjoint_left.mpr (by intro u hu hs; have h : u=d := hs; exact (ne_of_lt hu) h)) (measurableSet_singleton d),hAtom,add_zero]
  have h := actual_fixed_Edgeworth_O_inv hn hN A haA z
  simp only [hC,hS,hK,hw,Measure.map_apply (by fun_prop : Measurable (fun u : ℝ => S⁻¹*u)), measurableSet_Iic,B] at h
  change |(μ (Iic d)).toReal-((∫ u : ℝ in Iic z,edgeG u)-κ/6*edgeG2 z)|≤_ at h
  rw [hClosed] at h
  simpa only [μ,Measure.real,t,Nat.cast_succ] using h

#print axioms R44_actual_centered_edgeworth
end StrongMaximalEndpoint
