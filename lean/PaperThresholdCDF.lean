import FixedCDFRate
import GaussianMillsRatio

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory Set Filter

theorem centeredScaled_Iic_eq {n : ℕ} (a : Fin n → ℝ) (c q : ℝ) {s : ℝ} (hs : 0 < s) :
    centeredScaledFixedLaw a c s (Iic ((q-c)/s)) = fixedIncrementSumLaw a (Iic q) := by
  unfold centeredScaledFixedLaw
  have h1 : Measurable (fun x : ℝ => s⁻¹*x) := by fun_prop
  have h2 : Measurable (fun x : ℝ => x-c) := by fun_prop
  rw [Measure.map_apply h1 measurableSet_Iic,
    Measure.map_apply h2 (h1 measurableSet_Iic)]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [show s⁻¹*(x-c)=(x-c)/s by ring, div_le_div_iff_of_pos_right hs]
  exact sub_le_sub_iff_right c

theorem edgeG_eq_paperNormalPdf (x : ℝ) : edgeG x = paperNormalPdf x := by
  rw [edgeG_closed]
  unfold paperNormalPdf millsDensity
  ring

theorem edgeG_neg (x : ℝ) : edgeG (-x) = edgeG x := by
  simp only [edgeG_closed, neg_sq]

theorem edgeG_integral_Iic_neg (x : ℝ) :
    (∫ y in Iic (-x), edgeG y) = paperNormalTail x := by
  rw [← integral_comp_neg_Ioi]
  simp only [edgeG_neg]
  simp only [edgeG_eq_paperNormalPdf, paperNormalPdf, integral_div,
    paperNormalTail, millsTail]

theorem edgeG2_at_neg (x : ℝ) : edgeG2 (-x) = (x^2-1)*paperNormalPdf x := by
  rw [edgeG2, neg_sq, edgeG_neg, edgeG_eq_paperNormalPdf]

/-- Literal first Edgeworth formula from the original proof, valid
uniformly at every raw witness threshold. -/
theorem paper_witness_CDF_O_inv {n : ℕ} (hn : 0<n) (hlarge : 16^6 ≤ n+1)
    (a : Fin (n+1) → ℝ) (ha : ∀ i, |a i| ≤ 3) (q : ℝ) :
    let s := Real.sqrt (∑ i, fourierVar (a i))
    let c := ∑ i, fourierMean (a i)
    let k := (∑ i, fourierK3 (a i))/s^3
    let x := (c-q)/s
    |(fixedIncrementSumLaw a (Iic q)).toReal -
      (paperNormalTail x + (k/6)*(1-x^2)*paperNormalPdf x)| ≤ edgeCDFRateConst/(n+1:ℝ) := by
  let s := Real.sqrt (∑ i, fourierVar (a i))
  let c := ∑ i, fourierMean (a i)
  let k := (∑ i, fourierK3 (a i))/s^3
  let x := (c-q)/s
  have hlo := (fixed_total_var_bounds a ha).1
  have hs : 0 < s := Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hlo)
  have h := actual_fixed_Edgeworth_O_inv hn hlarge a ha ((q-c)/s)
  change |(centeredScaledFixedLaw a c s (Iic ((q-c)/s))).toReal -
     ((∫ x in Iic ((q-c)/s), edgeG x) - k/6*edgeG2 ((q-c)/s))| ≤ _ at h
  rw [centeredScaled_Iic_eq a c q hs, show (q-c)/s=-x by unfold x; ring,
    edgeG_integral_Iic_neg, edgeG2_at_neg] at h
  change |(fixedIncrementSumLaw a (Iic q)).toReal -
    (paperNormalTail x + (k/6)*(1-x^2)*paperNormalPdf x)| ≤ _
  convert h using 2
  ring

#print axioms paper_witness_CDF_O_inv
end StrongMaximalEndpoint
