import FixedReferenceTail

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter

private theorem abs_region_eq_union (L : ℝ) :
    {u : ℝ | L < |u|} = Iio (-L) ∪ Ioi L := by
  ext u
  simp only [mem_setOf_eq,mem_union,mem_Iio,mem_Ioi,lt_abs]
  constructor
  · rintro (h|h)
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · rintro (h|h)
    · exact Or.inr (by linarith)
    · exact Or.inl h

theorem actual_weighted_abs_tail {n : ℕ} (a : Fin (n+1) → ℝ) (c : ℝ) {s L : ℝ}
    (hs : 0 < s) (hsn : s^2 ≤ 10*((n+1:ℕ):ℝ)) (hL : 1 ≤ L) (hLs : L ≤ s) :
    IntegrableOn (actualWeightedChar a c s) {u : ℝ | L < |u|} ∧
    (∫ u in {u : ℝ | L < |u|},actualWeightedChar a c s u) ≤
      2*(Real.sqrt (80*Real.pi)*Real.exp (-L^2/80)+(1/Real.sqrt 2)^n) := by
  let A := actualWeightedChar a c s
  have hm := actual_weighted_mid_positive a c hs hsn hL
  have hf := actual_weighted_far_positive a c hs
  have hsplit : Ioc L s ∪ Ioi s = Ioi L := Ioc_union_Ioi_eq_Ioi hLs
  have hpos : IntegrableOn A (Ioi L) := hsplit ▸ hm.1.union hf.1
  have hposb : (∫ u in Ioi L, A u) ≤
      Real.sqrt (80*Real.pi)*Real.exp (-L^2/80)+(1/Real.sqrt 2)^n := by
    rw [← hsplit, setIntegral_union (by
      exact disjoint_left.2 (fun _ hx hy => (not_lt_of_ge hx.2) hy))
      measurableSet_Ioi hm.1 hf.1]
    exact add_le_add hm.2 hf.2
  have hneg : IntegrableOn A (Iio (-L)) := by
    rw [← (Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_neg, show ∀ u, A (-u)=A u
      from actualWeightedChar_even a c s] using hpos
  have hnEq : (∫ u in Iio (-L), A u) = ∫ u in Ioi L, A u := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi,
      show (fun u => A (-u)) = A from funext (actualWeightedChar_even a c s)]
  rw [abs_region_eq_union]
  refine ⟨hneg.union hpos,?_⟩
  rw [setIntegral_union (by
    exact disjoint_left.2 (fun x hx hy => by
      have hx' : x < -L := hx
      have hy' : L < x := hy
      linarith)) measurableSet_Ioi hneg hpos, hnEq]
  linarith only [hposb]

set_option maxHeartbeats 500000 in
theorem fixedCDF_whole_frequency {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i, |a i| ≤ 3) :
    let N := n+1
    let L := numericTiltedCutoff N
    let s := Real.sqrt (∑ i, fourierVar (a i))
    1 ≤ L → L ≤ s →
    Integrable (fixedCDFWeightedError a) ∧ (∫ u, fixedCDFWeightedError a u) ≤
      9000/(N:ℝ) + 2*(Real.sqrt (80*Real.pi)*Real.exp (-L^2/80)+(1/Real.sqrt 2)^n) +
        Real.exp (-L^2/4)*gaussianResidualTailMass := by
  let N := n+1
  let L := numericTiltedCutoff N
  let s := Real.sqrt (∑ i, fourierVar (a i))
  let c := ∑ i, fourierMean (a i)
  let K := ∑ i, fourierK3 (a i)
  let κ := K/s^3
  let C : Set ℝ := {u : ℝ | |u| ≤ L}
  let A := actualWeightedChar a c s
  let B := referenceWeighted κ
  let W := fixedCDFWeightedError a
  change 1 ≤ L → L ≤ s → Integrable W ∧ (∫ u, W u) ≤ _
  intro hL hLs
  have hN : 0 < N := by unfold N; omega
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ⟨hlo,hhi⟩ := fixed_total_var_bounds a ha
  have hs : 0 < s := Real.sqrt_pos.2 (by change (0:ℝ) < ∑ i, fourierVar (a i); linarith)
  have hss : s^2 = ∑ i, fourierVar (a i) := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := hL.trans hLs
  have hk : |κ| ≤ 29 := by
    unfold κ
    rw [abs_div, abs_of_pos (pow_pos hs _)]
    apply (div_le_iff₀ (pow_pos hs _)).2
    have hK := fixed_total_third_abs_bounds a ha
    have hnS : (N:ℝ) ≤ s^3 := by
      calc
        _ ≤ s^2 := hss.symm ▸ hlo
        _ ≤ _ := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (by positivity) hs1
    linarith [mul_le_mul_of_nonneg_left hnS (by norm_num : (0:ℝ) ≤ 29)]
  have hC : MeasurableSet C := measurableSet_le measurable_id.abs measurable_const
  have hcomp : Cᶜ = {u : ℝ | L < |u|} := by ext u; simp [C]
  have haTail := actual_weighted_abs_tail a c hs (hss.trans_le hhi) hL hLs
  rw [← hcomp] at haTail
  have hbTail := reference_weighted_tail κ hk L hL
  rw [← hcomp] at hbTail
  have hcBand := fixedCDF_growing_band_integral hN a ha
  have hab : IntegrableOn (A+B) Cᶜ := haTail.1.add hbTail.1
  have hpt (u : ℝ) : W u ≤ A u+B u := by
    unfold W A B fixedCDFWeightedError actualWeightedChar referenceWeighted
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (abs_nonneg u)
  have hwTail : IntegrableOn W Cᶜ := by
    refine hab.mono' (measurable_fixedCDFWeightedError a).aestronglyMeasurable ?_
    exact Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (fixedCDFWeightedError_nonneg a u)]
      exact hpt u
  have hwi : Integrable W := by
    rw [← integrableOn_univ, ← union_compl_self C]
    exact hcBand.1.union hwTail
  have hwTailBound : (∫ u in Cᶜ, W u) ≤
      2*(Real.sqrt (80*Real.pi)*Real.exp (-L^2/80)+(1/Real.sqrt 2)^n) +
        Real.exp (-L^2/4)*gaussianResidualTailMass := by
    calc
      _ ≤ ∫ u in Cᶜ, A u+B u := integral_mono_ae hwTail hab (Eventually.of_forall hpt)
      _ = (∫ u in Cᶜ, A u)+(∫ u in Cᶜ, B u) := integral_add haTail.1 hbTail.1
      _ ≤ _ := add_le_add haTail.2 hbTail.2
  refine ⟨hwi,?_⟩
  change (∫ u, W u) ≤ 9000/(N:ℝ) + 2*(Real.sqrt (80*Real.pi)*Real.exp (-L^2/80)+(1/Real.sqrt 2)^n) +
    Real.exp (-L^2/4)*gaussianResidualTailMass
  rw [← integral_add_compl hC hwi]
  linarith only [hcBand.2, hwTailBound]

#print axioms fixedCDF_whole_frequency
#print axioms actual_weighted_abs_tail
end StrongMaximalEndpoint
