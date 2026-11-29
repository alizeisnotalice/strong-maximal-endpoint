import StrongMaximal.ChangedActionPhysicalDensity

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

theorem R41_physicalDensity_zero_eq_gamma (a : ℝ) (k : ℕ) (r : ℝ) :
    R41_physicalDensity a 0 k r =
      gammaConvolvedDensity k (tiltedBernoulliSumRateOne a 0 (k+1)) r := by
  have hM : actionMGF a 0 = 1 := by simp [actionMGF, weightExp]
  let s := tiltedStandardDeviation a 0 (k+1)
  have hs : s ≠ 0 := (tiltedStandardDeviation_pos a 0 (Nat.succ_pos _) (by norm_num)).ne'
  unfold R41_physicalDensity actualCenteredTiltedDensity actualTiltedStandardizedDensity
    tiltedScaleRateOne tiltedCenterRateOne
  simp only [hM, one_pow, neg_zero, zero_mul, weightExp, Real.exp_zero, ENNReal.ofReal_one,
    mul_one, ENNReal.toReal_one, one_mul, sub_zero]
  change s⁻¹*(s*gammaConvolvedDensity k _ (s*((r-((k+1:ℕ):ℝ)*saddleMean a 0)/s) +
    ((k+1:ℕ):ℝ)*saddleMean a 0)) = _
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  congr 1
  field_simp [hs]
  <;> ring

theorem R41_physicalDensity_le_one (a : ℝ) {k : ℕ} (hk : 0 < k) (r : ℝ) :
    R41_physicalDensity a 0 k r ≤ 1 := by
  rw [R41_physicalDensity_zero_eq_gamma]
  let ν := tiltedBernoulliSumRateOne a 0 (k+1)
  have hI : Integrable (fun z => positiveGammaDensity k (r-z)) ν := by
    apply Integrable.of_bound ((continuous_positiveGammaDensity k).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by
      change ‖positiveGammaDensity k (r-z)‖ ≤ 1
      rw [Real.norm_of_nonneg (positiveGammaDensity_nonneg k _)]
      exact positiveGammaDensity_le_one k hk _
  change (∫ z, positiveGammaDensity k (r-z) ∂ν) ≤ 1
  calc
    _ ≤ ∫ _ : ℝ, (1:ℝ) ∂ν :=
      integral_mono hI (integrable_const _) (fun _ => positiveGammaDensity_le_one k hk _)
    _ = _ := by simp

theorem R41_referenceTest_translate (a : ℝ) (F : ℝ → ℝ≥0∞) (t : ℕ) (x z : ℝ) :
    R41_referenceTest a (fun s => F (z+s)) t x = R41_referenceTest a F t (z+x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change (∫⁻ u, R41_referenceTest a (fun s => F (z+s)) t (x+u) ∂incrementLaw a) =
      ∫⁻ u, R41_referenceTest a F t (z+x+u) ∂incrementLaw a
    apply lintegral_congr
    intro u
    rw [ih, add_assoc]

theorem R41_physicalDensity_step_test (a : ℝ) {k : ℕ} (hk : 0 < k)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    R41_referenceTest a F (k+2) 0 =
      ∫⁻ r, (∫⁻ z, ENNReal.ofReal (R41_physicalDensity a 0 k (r-z)) ∂incrementLaw a)*F r := by
  let f := R41_physicalDensity a 0 k
  let μ := incrementLaw a
  have hfc : Continuous f := R41_physicalDensity_continuous a 0 hk
  have hfw : Measurable (fun p : ℝ×ℝ => ENNReal.ofReal (f (p.2-p.1))*F p.2) :=
    ((hfc.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal).mul
      (hF.comp measurable_snd)
  have hpart (z : ℝ) : R41_referenceTest a F (k+1) z =
      ∫⁻ r, ENNReal.ofReal (f (r-z))*F r := by
    rw [← show R41_referenceTest a (fun s => F (z+s)) (k+1) 0 =
      R41_referenceTest a F (k+1) z by simpa only [add_zero] using (R41_referenceTest_translate a F (k+1) 0 z)]
    have hFz : Measurable (fun s => F (z+s)) := hF.comp (measurable_const.add measurable_id)
    rw [R41_physicalDensity_test a 0 (by norm_num) hk hFz]
    let H := fun r => ENNReal.ofReal (f (r-z))*F r
    have hH : Measurable H :=
      (hfc.measurable.comp (measurable_id.sub_const z)).ennreal_ofReal.mul hF
    have hm : Measurable (fun w : ℝ => w+z) := by fun_prop
    have hshift : (volume:Measure ℝ).map (fun w : ℝ => w+z) = volume :=
      MeasureTheory.Measure.IsAddRightInvariant.map_add_right_eq_self _
    change (∫⁻ r, ENNReal.ofReal (f r)*F (z+r)) = ∫⁻ r, H r
    conv_rhs => rw [← hshift, lintegral_map hH hm]
    apply lintegral_congr
    intro r
    unfold H
    rw [add_sub_cancel_right, add_comm r z]
  change (∫⁻ z, R41_referenceTest a F (k+1) (0+z) ∂μ) = _
  simp only [zero_add, hpart]
  rw [lintegral_lintegral_swap hfw.aemeasurable]
  apply lintegral_congr
  intro r
  exact lintegral_mul_const _ ((hfc.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal)

theorem R41_physicalDensity_step (a : ℝ) {k : ℕ} (hk : 0 < k) (r : ℝ) :
    R41_physicalDensity a 0 (k+1) r =
      ∫ z, R41_physicalDensity a 0 k (r-z) ∂incrementLaw a := by
  let f := R41_physicalDensity a 0 k
  let g := R41_physicalDensity a 0 (k+1)
  let μ := incrementLaw a
  let h := fun r : ℝ => ∫ z, f (r-z) ∂μ
  have hfc : Continuous f := R41_physicalDensity_continuous a 0 hk
  have hgc : Continuous g := R41_physicalDensity_continuous a 0 (by omega)
  have hmeas (r : ℝ) : AEStronglyMeasurable (fun z => f (r-z)) μ :=
    (hfc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hnon (r : ℝ) : 0 ≤ f r := R41_physicalDensity_nonneg a 0 (by norm_num) k r
  have hb (r : ℝ) : ∀ᵐ z ∂μ, ‖f (r-z)‖ ≤ 1 := Filter.Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (hnon _)]
    exact R41_physicalDensity_le_one a hk _
  have hI (r : ℝ) : Integrable (fun z => f (r-z)) μ :=
    Integrable.of_bound (hmeas r) 1 (hb r)
  have hc : Continuous h := continuous_of_dominated (bound := fun _ => (1:ℝ))
    hmeas hb (integrable_const _) (Filter.Eventually.of_forall fun z =>
      hfc.comp (continuous_id.sub continuous_const))
  have hh (r : ℝ) : ENNReal.ofReal (h r) = ∫⁻ z, ENNReal.ofReal (f (r-z)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hI r) (Filter.Eventually.of_forall fun _ => hnon _)
  have H : (fun r => ENNReal.ofReal (g r)) =ᵐ[volume] fun r => ENNReal.ofReal (h r) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hgc.measurable.ennreal_ofReal
      hc.measurable.ennreal_ofReal
    intro S hS _
    let F := S.indicator (fun _ : ℝ => (1:ℝ≥0∞))
    have hF : Measurable F := measurable_const.indicator hS
    have hg := R41_physicalDensity_test a 0 (by norm_num) (k:=k+1) (by omega) hF
    have hstep := R41_physicalDensity_step_test a hk hF
    change _ = ∫⁻ r, ENNReal.ofReal (g r)*F r at hg
    change _ = ∫⁻ r, (∫⁻ z, ENNReal.ofReal (f (r-z)) ∂μ)*F r at hstep
    simp_rw [← hh] at hstep
    have aux (q : ℝ → ℝ) : (fun r => ENNReal.ofReal (q r)*F r) =
        S.indicator (fun r => ENNReal.ofReal (q r)) := by
      funext r; by_cases hr : r ∈ S <;> simp [F, hr]
    rw [aux, lintegral_indicator hS] at hg hstep
    exact hg.symm.trans hstep
  have H' : g =ᵐ[volume] h := by
    filter_upwards [H] with r hr
    have hgn : 0 ≤ g r := R41_physicalDensity_nonneg a 0 (by norm_num) (k+1) r
    have hhn : 0 ≤ h r := integral_nonneg (fun _ => hnon _)
    simpa only [ENNReal.toReal_ofReal hgn, ENNReal.toReal_ofReal hhn]
      using congrArg ENNReal.toReal hr
  exact congrFun (Measure.eq_of_ae_eq H' hgc hc) r

#print axioms R41_physicalDensity_step
#print axioms R41_physicalDensity_le_one
#print axioms R41_physicalDensity_step_test
end StrongMaximalEndpoint
