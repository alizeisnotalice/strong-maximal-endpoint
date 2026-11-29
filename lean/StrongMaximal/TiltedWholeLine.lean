import StrongMaximal.TiltedGaussianReferenceTail

namespace StrongMaximalEndpoint
open MeasureTheory Set

private theorem tilted_weighted_actual_integrable (a θ : ℝ) (m : ℕ)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1) : Integrable (weightedTiltedSpectrum a θ (m+3)) := by
  let f := weightedTiltedSpectrum a θ (m+3)
  let s := tiltedStandardDeviation a θ (m+3)
  let Q := (1/Real.sqrt 2)^m*s^3
  have hsm : 0 < s := tiltedStandardDeviation_pos a θ (by omega) hθ
  have hm : Measurable f := measurable_weightedTiltedSpectrum a θ (m+3) hθ
  have hpos : IntegrableOn f (Ioi s) := by
    have hG : IntegrableOn (fun x : ℝ => Q*x^(-2:ℝ)) (Ioi s) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hsm).const_mul Q
    refine hG.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=s))] with u hu
    have h := tilted_weighted_outer_pointwise a θ u m hθ0 hθ
      (by rwa [abs_of_pos (hsm.trans hu)])
    rw [abs_of_pos (hsm.trans hu)] at h
    exact (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans_le h
  have hneg : IntegrableOn f (Iio (-s)) := by
    rw [← (Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_neg,
      show ∀ u, f (-u)=f u from weightedTiltedSpectrum_even a θ (m+3)] using hpos
  have hmid : IntegrableOn f (Icc (-s) s) := by
    letI := standardizedTiltedSum_probability a θ (m+3) hθ
    have hc : IntegrableOn (fun _ : ℝ => s) (Icc (-s) s) := integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    refine hc.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a:= -s) (b:=s))] with u hu
    have h := norm_charFun_le_one (μ:=standardizedTiltedSum a θ (m+3)) u
    unfold f weightedTiltedSpectrum
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_one _) |>.trans
      (abs_le.mpr hu)
  have hAll : Iio (-s) ∪ Icc (-s) s ∪ Ioi s = (univ : Set ℝ) := by
    ext x
    simp only [mem_union,mem_Iio,mem_Icc,mem_Ioi,mem_univ,iff_true]
    rcases lt_or_ge x (-s) with hx | hx
    · exact Or.inl (Or.inl hx)
    rcases le_or_gt x s with hy | hy
    · exact Or.inl (Or.inr ⟨hx,hy⟩)
    · exact Or.inr hy
  change Integrable f
  rw [← integrableOn_univ, ← hAll]
  exact (hneg.union hmid).union hpos

private theorem tilted_weighted_reference_integrable (a θ : ℝ) {n : ℕ} (hn : 0 < n)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    Integrable (weightedTiltedGaussian a θ n) := by
  let s := Real.sqrt (n:ℝ)
  let G := fun x : ℝ => |x| *Real.exp (-x^2/2)+ ((43/6:ℝ)/s)*(|x|^4*Real.exp (-x^2/2))
  have h1 : Integrable (fun x : ℝ => |x| *Real.exp (-x^2/2)) := by
    simpa using integrable_abs_pow_gaussian 1
  have hG : Integrable G := h1.add ((integrable_abs_pow_gaussian 4).const_mul _)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine hG.mono' (by unfold weightedTiltedGaussian tiltedCubicPhase; fun_prop) ?_
  filter_upwards with u
  unfold weightedTiltedGaussian
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)), norm_mul,
    Complex.norm_of_nonneg (Real.exp_nonneg _)]
  have hQ := tiltedCubicPhase_norm_le a θ u hn ha hθ0 hθ
  have hb : ‖1+tiltedCubicPhase a θ n u‖ ≤ 1+(43/6:ℝ)*(|u|^3/s) :=
    (norm_add_le _ _).trans (by simpa using add_le_add (le_refl (1:ℝ)) hQ)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _))
    (abs_nonneg _)).trans_eq (by unfold G; ring)

private theorem weightedTilted_error_le_sum (a θ : ℝ) (n : ℕ) (u : ℝ) :
    weightedTiltedFourierError a θ n u ≤ weightedTiltedSpectrum a θ n u +
      weightedTiltedGaussian a θ n u := by
  unfold weightedTiltedFourierError weightedTiltedSpectrum weightedTiltedGaussian
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)

set_option maxHeartbeats 350000 in
theorem tilted_weighted_whole_line (a θ : ℝ) (m : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    let n := m+3
    let L := numericTiltedCutoff n
    let s := tiltedStandardDeviation a θ n
    (∫ u, weightedTiltedFourierError a θ n u) ≤
      40000/(n:ℝ) + 52*Real.exp (-L^2/52) + 2*(1/Real.sqrt 2)^m*s^2 +
        1156*Real.exp (-L^2/4) := by
  let n := m+3
  let L := numericTiltedCutoff n
  let s := tiltedStandardDeviation a θ n
  let C : Set ℝ := {u : ℝ | |u| ≤ L}
  let A := weightedTiltedSpectrum a θ n
  let B := weightedTiltedGaussian a θ n
  let F := weightedTiltedFourierError a θ n
  have hn : 0 < n := by unfold n; omega
  have hθ1 : θ < 1 := by linarith
  have hL : 0 ≤ L := by unfold L numericTiltedCutoff; positivity
  have hA : Integrable A := tilted_weighted_actual_integrable a θ m hθ0 hθ1
  have hB : Integrable B := tilted_weighted_reference_integrable a θ hn ha hθ0 hθ
  have hAB : Integrable (fun u => A u+B u) := hA.add hB
  have hF : Integrable F := by
    refine hAB.mono' (measurable_weightedTiltedFourierError a θ n hθ1).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (weightedTiltedFourierError_nonnegative a θ n u)]
    exact weightedTilted_error_le_sum a θ n u
  have hC : MeasurableSet C :=
    measurableSet_le (by fun_prop : Measurable (fun u : ℝ => |u|)) measurable_const
  have hCcomp : Cᶜ = {u : ℝ | L < |u|} := by ext u; simp [C]
  have hcent : (∫ u in C, F u) ≤ 40000/(n:ℝ) :=
    growing_band_weighted_error_integral a θ hn ha hθ0 hθ
  have href : (∫ u in Cᶜ, B u) ≤ 1156*Real.exp (-L^2/4) := by
    rw [hCcomp]
    exact tilted_gaussian_reference_weighted_tail a θ L hn ha hθ0 hθ hL
  have htail : (∫ u in Cᶜ, F u) ≤ (∫ u in Cᶜ, A u)+(∫ u in Cᶜ, B u) := by
    rw [← integral_add hA.integrableOn hB.integrableOn]
    exact integral_mono hF.integrableOn hAB.integrableOn (weightedTilted_error_le_sum a θ n)
  have hpos : (∫ u in Ioi L, A u) ≤
      26*Real.exp (-L^2/52)+(1/Real.sqrt 2)^m*s^2 := by
    by_cases hLs : L ≤ s
    · rw [← Ioc_union_Ioi_eq_Ioi hLs,
        setIntegral_union (by exact disjoint_left.2 (fun _ hx hy => (not_lt_of_ge hx.2) hy))
          measurableSet_Ioi hA.integrableOn hA.integrableOn]
      exact add_le_add (tilted_weighted_mid_positive_integral a θ L hn ha hθ0 hθ hL)
        (tilted_weighted_outer_positive_integral a θ m hθ0 hθ1)
    · have hset : Ioi L ⊆ Ioi s := Ioi_subset_Ioi (le_of_not_ge hLs)
      have hz : 0 ≤ᵐ[(volume:Measure ℝ).restrict (Ioi s)] A :=
        Filter.Eventually.of_forall (fun u => mul_nonneg (abs_nonneg _) (norm_nonneg _))
      exact (setIntegral_mono_set hA.integrableOn hz (Filter.Eventually.of_forall hset)).trans
        ((tilted_weighted_outer_positive_integral a θ m hθ0 hθ1).trans
          (by linarith [Real.exp_nonneg (-L^2/52)]))
  have hneg : (∫ u in Iio (-L), A u) = ∫ u in Ioi L, A u := by
    calc
      _ = ∫ u in Iic (-L), A u := integral_Iic_eq_integral_Iio.symm
      _ = ∫ u in Ioi L, A (-u) := (integral_comp_neg_Ioi L A).symm
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (weightedTiltedSpectrum_even a θ n)
  have hcomp : Cᶜ = Iio (-L) ∪ Ioi L := by
    rw [hCcomp]
    ext x
    simp only [mem_setOf_eq,mem_union,mem_Iio,mem_Ioi]
    rw [lt_abs]
    constructor
    · intro hx; rcases hx with h|h
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · intro hx; rcases hx with h|h
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hactual : (∫ u in Cᶜ, A u) ≤ 52*Real.exp (-L^2/52)+2*(1/Real.sqrt 2)^m*s^2 := by
    rw [hcomp, setIntegral_union (by
      exact disjoint_left.2 (fun x hx hy => by
        have hx' : x < -L := hx
        have hy' : L < x := hy
        linarith)) measurableSet_Ioi hA.integrableOn hA.integrableOn, hneg]
    linarith only [hpos]
  change (∫ u, F u) ≤ 40000/(n:ℝ) + 52*Real.exp (-L^2/52) +
    2*(1/Real.sqrt 2)^m*s^2 + 1156*Real.exp (-L^2/4)
  rw [← integral_add_compl hC hF]
  linarith only [hcent,htail,href,hactual]

#print axioms tilted_weighted_whole_line

theorem weightedTiltedFourierError_integrable (a θ : ℝ) (m : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    Integrable (weightedTiltedFourierError a θ (m+3)) := by
  have hA := tilted_weighted_actual_integrable a θ m hθ0 (by linarith)
  have hB := tilted_weighted_reference_integrable a θ (n:=m+3) (by omega) ha hθ0 hθ
  have hG : Integrable (fun u => weightedTiltedSpectrum a θ (m+3) u +
    weightedTiltedGaussian a θ (m+3) u) := hA.add hB
  refine hG.mono' (measurable_weightedTiltedFourierError a θ (m+3) (by linarith)).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (weightedTiltedFourierError_nonnegative a θ (m+3) u)]
  exact weightedTilted_error_le_sum a θ (m+3) u
end StrongMaximalEndpoint
