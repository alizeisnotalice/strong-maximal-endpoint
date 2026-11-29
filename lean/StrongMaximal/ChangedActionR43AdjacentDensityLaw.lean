import StrongMaximal.ChangedActionR43PredecessorSignedIntegral
import StrongMaximal.ChangedActionDensitySemigroup

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology ContDiff

set_option maxHeartbeats 6000000 in
/-- Pointwise add-one density law from the exact translated product law.
Only continuity of the previous density is required, not a density for μ. -/
theorem R43_shifted_measure_density_pointwise (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g G X : ℝ→ℝ) (hg : Continuous g) (hG : Continuous G) (hX : Measurable X)
    (hg₀ : ∀ x, 0≤ g x) (hG₀ : ∀ x, 0≤ G x) (B : ℝ) (hb : ∀ x, |g x|≤ B)
    (hLaw : (volume:Measure ℝ).withDensity (fun x => ENNReal.ofReal (G x)) =
      (μ.prod ((volume:Measure ℝ).withDensity (fun y => ENNReal.ofReal (g y)))).map
        (fun z : ℝ×ℝ => z.2-X z.1)) :
    ∀ r, G r=∫ z,g (r+X z) ∂μ := by
  let ν := (volume:Measure ℝ).withDensity (fun y => ENNReal.ofReal (g y))
  haveI : SFinite ν := by unfold ν; infer_instance
  let J := fun r => ∫ z,g (r+X z) ∂μ
  have hgM (r : ℝ) : AEStronglyMeasurable (fun z => g (r+X z)) μ :=
    (hg.measurable.comp (measurable_const.add hX)).aestronglyMeasurable
  have hgB (r : ℝ) : ∀ᵐ z ∂μ, ‖g (r+X z)‖≤ B := Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]
    exact hb _
  have hgI (r : ℝ) : Integrable (fun z => g (r+X z)) μ := Integrable.of_bound (hgM r) B (hgB r)
  have hJ : Continuous J := continuous_of_dominated (bound:=fun _ => B) hgM hgB (integrable_const B)
    (Eventually.of_forall fun z => hg.comp (continuous_id.add continuous_const))
  have hj (r : ℝ) : ENNReal.ofReal (J r)=∫⁻ z,ENNReal.ofReal (g (r+X z)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hgI r) (Eventually.of_forall fun _ => hg₀ _)
  have ht (F : ℝ→ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ r,ENNReal.ofReal (G r)*F r)=∫⁻ r,ENNReal.ofReal (J r)*F r := by
    have wd := lintegral_withDensity_eq_lintegral_mul₀ (μ:=(volume:Measure ℝ))
      hG.measurable.ennreal_ofReal.aemeasurable hF.aemeasurable
    change (∫⁻ r,F r ∂(volume:Measure ℝ).withDensity (fun x => ENNReal.ofReal (G x)))=
      (∫⁻ r,ENNReal.ofReal (G r)*F r) at wd
    rw [← wd,hLaw]
    have hMap : Measurable (fun z : ℝ×ℝ => z.2-X z.1) :=
      measurable_snd.sub (hX.comp measurable_fst)
    rw [lintegral_map hF hMap]
    change (∫⁻ p : ℝ×ℝ,F (p.2-X p.1) ∂μ.prod ν)=_
    have hMF : Measurable (fun p : ℝ×ℝ => F (p.2-X p.1)) := hF.comp hMap
    rw [lintegral_prod _ hMF.aemeasurable]
    have hPart (z : ℝ) :
        (∫⁻ y,F (y-X z) ∂ν)=∫⁻ r,ENNReal.ofReal (g (r+X z))*F r := by
      have hs : Measurable (fun y => F (y-X z)) := hF.comp (measurable_id.sub_const _)
      unfold ν
      have wd := lintegral_withDensity_eq_lintegral_mul₀ (μ:=(volume:Measure ℝ))
        hg.measurable.ennreal_ofReal.aemeasurable hs.aemeasurable
      change (∫⁻ y,F (y-X z) ∂(volume:Measure ℝ).withDensity (fun y => ENNReal.ofReal (g y)))=
        (∫⁻ y,ENNReal.ofReal (g y)*F (y-X z)) at wd
      rw [wd]
      let H := fun r => ENNReal.ofReal (g (r+X z))*F r
      have hH : Measurable H := (hg.measurable.comp (measurable_id.add_const _)).ennreal_ofReal.mul hF
      have hshift : (volume:Measure ℝ).map (fun y : ℝ => y+(-X z))=volume :=
        MeasureTheory.Measure.IsAddRightInvariant.map_add_right_eq_self _
      change _=∫⁻ r,H r
      conv_rhs => rw [← hshift,lintegral_map hH (by fun_prop : Measurable (fun y : ℝ => y+(-X z)))]
      apply lintegral_congr
      intro y
      unfold H
      rw [show y+(-X z)+X z=y by ring,sub_eq_add_neg]
    simp_rw [hPart]
    have hM : Measurable (fun p : ℝ×ℝ =>
        ENNReal.ofReal (g (p.2+X p.1))*F p.2) :=
      ((hg.measurable.comp (measurable_snd.add (hX.comp measurable_fst))).ennreal_ofReal).mul
        (hF.comp measurable_snd)
    rw [lintegral_lintegral_swap hM.aemeasurable]
    apply lintegral_congr
    intro r
    have hfz : Measurable (fun z => ENNReal.ofReal (g (r+X z))) :=
      (hg.measurable.comp (measurable_const.add hX)).ennreal_ofReal
    rw [lintegral_mul_const _ hfz,← hj]
  have hAE : (fun r => ENNReal.ofReal (G r))=ᵐ[volume] fun r => ENNReal.ofReal (J r) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hG.measurable.ennreal_ofReal hJ.measurable.ennreal_ofReal
    intro S hS _
    let F := S.indicator (fun _ : ℝ => (1:ℝ≥0∞))
    have e := ht F (measurable_const.indicator hS)
    have aux (Q : ℝ→ℝ) : (fun r => ENNReal.ofReal (Q r)*F r)=S.indicator (fun r => ENNReal.ofReal (Q r)) := by
      funext r
      by_cases hr : r∈S <;> simp [F,hr]
    rw [aux,aux,lintegral_indicator hS,lintegral_indicator hS] at e
    exact e
  have H : G=ᵐ[volume] J := by
    filter_upwards [hAE] with r hr
    exact (ENNReal.ofReal_eq_ofReal_iff (hG₀ r) (integral_nonneg (fun _ => hg₀ _))).mp hr
  intro r
  exact congrFun ((hG.ae_eq_iff_eq volume hJ).mp H) r

set_option maxHeartbeats 4700000 in
/-- Actual adjacent centered tilted density, at one fixed signed tilt. -/
theorem R43_actual_centered_density_succ (a q : ℝ) (n : ℕ)
    (hq : 0≤ q) (hq' : q≤1/12) (ha : |(1+q)*a|≤3) (r : ℝ) :
    actualCenteredTiltedDensity a (-q) (n+16) r =
      ∫ z,actualCenteredTiltedDensity a (-q) (n+15) (r+(saddleMean a (-q)-z)) ∂tiltedIncrement a (-q) := by
  let θ := -q
  let μ := tiltedIncrement a θ
  let y := saddleMean a θ
  let g := actualCenteredTiltedDensity a θ (n+15)
  let G := actualCenteredTiltedDensity a θ (n+16)
  have hθ : θ<1 := by unfold θ; linarith only [hq]
  letI : IsProbabilityMeasure μ := tiltedIncrement_probability a θ hθ
  have hg : Continuous g := R41_actualCenteredDensity_continuous a θ (by omega)
  have hG : Continuous G := R41_actualCenteredDensity_continuous a θ (by omega)
  have hL : (volume:Measure ℝ).withDensity (fun x => ENNReal.ofReal (G x))=
      (μ.prod ((volume:Measure ℝ).withDensity (fun v => ENNReal.ofReal (g v)))).map
        (fun z : ℝ×ℝ => z.2-(y-z.1)) := by
    have hfg := centeredTiltedSum_actual_density a θ (k:=n+15) (by omega) hθ
    have hfG := centeredTiltedSum_actual_density a θ (k:=n+16) (by omega) hθ
    change _ = (μ.prod ((volume:Measure ℝ).withDensity (fun v => ENNReal.ofReal (actualCenteredTiltedDensity a θ (n+15) v)))).map _
    rw [← hfg]
    change (volume:Measure ℝ).withDensity (fun x => ENNReal.ofReal (actualCenteredTiltedDensity a θ (n+16) x)) = _
    rw [← hfG,centeredTiltedSum_succ_law a θ hθ (n+16)]
    congr 1
    funext z
    unfold y
    ring
  let B := 32*R41_densityConst 0/Real.sqrt ((n+16:ℕ):ℝ)
  have hb (v : ℝ) : |g v|≤ B := by
    have h := (R43_signed_spatial_density_jets a q n hq hq' ha).2 0 (by decide) v
    simpa only [iteratedDeriv_zero,zero_add,pow_one] using h
  exact R43_shifted_measure_density_pointwise μ g G (fun z => y-z) hg hG (by fun_prop)
    (R41_actualCenteredDensity_nonneg a θ _ hθ) (R41_actualCenteredDensity_nonneg a θ _ hθ) B hb hL r

#print axioms R43_shifted_measure_density_pointwise
#print axioms R43_actual_centered_density_succ
end StrongMaximalEndpoint
