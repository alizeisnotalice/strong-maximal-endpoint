import StrongMaximal.ChangedActionLeftChernoff
import Mathlib.MeasureTheory.Measure.OpenPos

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal Topology

theorem R41_centeredTiltedSum_conv (a θ : ℝ) (hθ : θ < 1) (k l : ℕ) :
    centeredTiltedSum a θ (k+l) = centeredTiltedSum a θ k ∗ centeredTiltedSum a θ l := by
  letI : IsProbabilityMeasure (centeredTiltedSum a θ k) := R41_centeredTiltedSum_probability a θ k hθ
  letI : IsProbabilityMeasure (centeredTiltedSum a θ l) := R41_centeredTiltedSum_probability a θ l hθ
  letI : IsProbabilityMeasure (centeredTiltedSum a θ (k+l)) := R41_centeredTiltedSum_probability a θ (k+l) hθ
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_conv,R41_charFun_centeredSum_eq_power a θ u hθ,
    R41_charFun_centeredSum_eq_power a θ u hθ,R41_charFun_centeredSum_eq_power a θ u hθ,pow_add]

noncomputable def R41_realDensityConv (f g : ℝ→ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, f y*g (x-y)

theorem R41_realDensityConv_integrable {f g : ℝ→ℝ} (hf : Integrable f) (hg : Continuous g)
    {B : ℝ} (hB : ∀ u, ‖g u‖ ≤ B) (x : ℝ) :
    Integrable (fun y : ℝ => f y*g (x-y)) := by
  refine (hf.norm.mul_const B).mono'
    (hf.aestronglyMeasurable.mul ((hg.comp (by fun_prop : Continuous (fun y : ℝ => x-y))).aestronglyMeasurable))
    (Eventually.of_forall fun u => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem R41_realDensityConv_continuous {f g : ℝ→ℝ} (hf : Integrable f) (hg : Continuous g)
    {B : ℝ} (hB : ∀ u, ‖g u‖ ≤ B) :
    Continuous (R41_realDensityConv f g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold R41_realDensityConv
  refine continuousAt_of_dominated (bound:=fun y => ‖f y‖*B) (μ:=(volume:Measure ℝ))
    (Eventually.of_forall fun z => (R41_realDensityConv_integrable hf hg hB z).aestronglyMeasurable)
    (Eventually.of_forall fun z => Eventually.of_forall fun u => ?_)
    (hf.norm.mul_const _) (Eventually.of_forall fun u => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · exact (continuous_const.mul (hg.comp (by fun_prop : Continuous (fun z : ℝ => z-u)))).continuousAt

theorem R41_realDensityConv_nonneg {f g : ℝ→ℝ} (hf : ∀ y, 0 ≤ f y) (hg : ∀ z, 0 ≤ g z) (x : ℝ) :
    0 ≤ R41_realDensityConv f g x :=
  integral_nonneg (fun y => mul_nonneg (hf y) (hg _))

theorem R41_realDensityConv_as_density {f g : ℝ→ℝ} (hf : Continuous f) (hfI : Integrable f)
    (hg : Continuous g) (hf0 : ∀ y, 0 ≤ f y) (hg0 : ∀ y, 0 ≤ g y)
    {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) :
    volume.withDensity (fun y => ENNReal.ofReal (f y)) ∗ volume.withDensity (fun y => ENNReal.ofReal (g y)) =
      volume.withDensity (fun x => ENNReal.ofReal (R41_realDensityConv f g x)) := by
  rw [conv_withDensity_eq_lconvolution hf.measurable.ennreal_ofReal hg.measurable.ennreal_ofReal]
  congr 1
  funext x
  rw [lconvolution_def, R41_realDensityConv,ofReal_integral_eq_lintegral_ofReal
    (R41_realDensityConv_integrable hfI hg hB x) (Eventually.of_forall fun u => mul_nonneg (hf0 u) (hg0 _))]
  apply lintegral_congr
  intro u
  rw [ENNReal.ofReal_mul (hf0 u),sub_eq_neg_add]

theorem R41_densityConv_pointwise {f g h : ℝ→ℝ} (hf : Continuous f) (hfI : Integrable f)
    (hg : Continuous g) (hh : Continuous h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B)
    (hLaw : volume.withDensity (fun x => ENNReal.ofReal (h x)) =
      volume.withDensity (fun x => ENNReal.ofReal (f x)) ∗ volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    h = R41_realDensityConv f g := by
  have hC := R41_realDensityConv_continuous hfI hg hB
  have he := hLaw.trans (R41_realDensityConv_as_density hf hfI hg hf0 hg0 hB)
  have hAE := (withDensity_eq_iff_of_sigmaFinite hh.measurable.ennreal_ofReal.aemeasurable
    hC.measurable.ennreal_ofReal.aemeasurable).mp he
  apply (hh.ae_eq_iff_eq volume hC).mp
  filter_upwards [hAE] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hh0 x) (R41_realDensityConv_nonneg hf0 hg0 x)).mp hx

#print axioms R41_centeredTiltedSum_conv
#print axioms R41_densityConv_pointwise
end StrongMaximalEndpoint
