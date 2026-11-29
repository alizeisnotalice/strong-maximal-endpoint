import StrongMaximal.ChangedActionR43IncrementMean
import StrongMaximal.ChangedActionLeftChernoff

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option maxHeartbeats 3800000 in
/-- The actual, untitled centered reference law has integrable first moment
with expectation exactly zero, at every integer horizon. -/
theorem R44_actual_centered_zero_mean (a : ℝ) (t : ℕ) :
    Integrable (fun z : ℝ => z) (centeredTiltedSum a 0 t) ∧
      (∫ z : ℝ,z ∂centeredTiltedSum a 0 t)=0 := by
  have hm : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
  obtain ⟨hI,hEv⟩ := R43_increment_mean a
  induction t with
  | zero =>
    rw [R41_centeredTiltedSum_zero a 0 (by norm_num)]
    exact ⟨integrable_dirac (by simp), by simp⟩
  | succ t ih =>
    let μ := incrementLaw a
    let ν := centeredTiltedSum a 0 t
    haveI : IsProbabilityMeasure ν := R41_centeredTiltedSum_probability a 0 t (by norm_num)
    let F (z : ℝ×ℝ) := z.1+z.2-actionMean a
    have hF : Measurable F := by unfold F; fun_prop
    have hFint : Integrable F (μ.prod ν) :=
      ((hI.comp_fst ν).add (ih.1.comp_snd μ)).sub (integrable_const _)
    rw [centeredTiltedSum_succ_law a 0 (by norm_num),R41_tiltedIncrement_zero,hm]
    change Integrable (fun z : ℝ => z) ((μ.prod ν).map F) ∧
      (∫ z : ℝ,z ∂(μ.prod ν).map F)=0
    constructor
    · exact (integrable_map_measure continuous_id.aestronglyMeasurable hF.aemeasurable).2 hFint
    · have hId : AEStronglyMeasurable (fun z : ℝ => z) ((μ.prod ν).map F) :=
        continuous_id.aestronglyMeasurable
      rw [integral_map hF.aemeasurable hId]
      change (∫ z,F z ∂μ.prod ν)=0
      unfold F
      have hF₁ : Integrable (fun z : ℝ×ℝ => z.1) (μ.prod ν) := hI.comp_fst ν
      have hF₂ : Integrable (fun z : ℝ×ℝ => z.2) (μ.prod ν) := ih.1.comp_snd μ
      have hSum : Integrable (fun z : ℝ×ℝ => z.1+z.2) (μ.prod ν) := hF₁.add hF₂
      rw [integral_sub hSum (integrable_const (actionMean a)),integral_add hF₁ hF₂,
        integral_fun_fst (fun z : ℝ => z),integral_fun_snd (fun z : ℝ => z),
        hEv,ih.2,integral_const]
      change Measure.real ν univ • actionMean a+Measure.real μ univ • (0:ℝ)-
        Measure.real (μ.prod ν) univ • actionMean a=0
      simp

set_option maxHeartbeats 5400000 in
/-- Exact reference payoff at a physical location, with both shortfall
and exponential below-threshold term retained. The CDF is strict here;
the atom at the boundary, if any, lies on the affine branch. -/
theorem R44_actual_terminal_reference_payoff (a r : ℝ) (N t : ℕ) (hN : 0<N) :
    let μ := centeredTiltedSum a 0 t
    let d := r-(t:ℝ)*actionMean a
    (referencePayoff a N t r).toReal=1-d/(N:ℝ)-μ.real (Iio d)+
      (∫ z : ℝ in Iio d,Real.exp (z-d) ∂μ)+
      (∫ z : ℝ,max (d-z) 0 ∂μ)/(N:ℝ) := by
  intro μ d
  haveI : IsProbabilityMeasure μ := R41_centeredTiltedSum_probability a 0 t (by norm_num)
  have hm₀ : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
  have hM : actionMGF a 0 = 1 := by simp [actionMGF,weightExp]
  have href := referencePayoff_centeredTilt a 0 N t (by norm_num) r
  simp only [hM,one_pow,neg_zero,zero_mul,weightExp,Real.exp_zero,ENNReal.ofReal_one,
    one_mul,hm₀] at href
  change referencePayoff a N t r=centeredWeightedPayoff a 0 N t d at href
  rw [href,centeredWeightedPayoff_eq_actual_convolution a 0 N t (by norm_num) d]
  let Φ : ℝ→ℝ := fun z => if 0<d-z then Real.exp (-(d-z)) else 1-(d-z)/(N:ℝ)
  have φ_nonneg (z : ℝ) : 0≤Φ z := by
    unfold Φ
    split
    · positivity
    · have H : (d-z)/(N:ℝ)≤0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt ‹¬0<d-z›) (by positivity)
      linarith only [H]
  have hφ : Measurable Φ :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      (by fun_prop) (by fun_prop)
  have E : (fun z : ℝ => terminalTiltWeight N 0 (d-z))=fun z => ENNReal.ofReal (Φ z) := by
    funext z
    simp [terminalTiltWeight,upperPayoffModel,weightExp,Φ]
  rw [E,← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall φ_nonneg) hφ.aestronglyMeasurable]
  obtain ⟨hI,hExp⟩ := R44_actual_centered_zero_mean a t
  let A : ℝ→ℝ := fun z => 1+(z-d)/(N:ℝ)
  let J : ℝ→ℝ := (Iio d).indicator (fun _ => 1)
  let G : ℝ→ℝ := (Iio d).indicator (fun z => Real.exp (z-d))
  let L : ℝ→ℝ := fun z => max (d-z) 0
  have hA : Integrable A μ := (integrable_const _).add ((hI.sub (integrable_const _)).div_const _)
  have hJ : Integrable J μ := (integrable_const _).indicator measurableSet_Iio
  have hG : Integrable G μ := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.indicator
      (by fun_prop : Measurable fun z : ℝ => Real.exp (z-d)) measurableSet_Iio)) 1 ?_
    apply Eventually.of_forall
    intro z
    by_cases hz : z∈Iio d
    · unfold G
      rw [indicator_of_mem hz,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr hz.le)
    · simp [G,indicator_of_notMem hz]
  have hL : Integrable L μ := by
    have H : Integrable (fun z : ℝ => d-z) μ := (integrable_const _).sub hI
    exact H.sup (integrable_const _)
  have PE : Φ = fun z => A z-J z+G z+L z/(N:ℝ) := by
    funext z
    by_cases h : z<d
    · have hz : z∈Iio d := h
      simp only [Φ,A,J,G,L,if_pos (sub_pos.mpr h),indicator_of_mem hz,max_eq_left (sub_nonneg.mpr h.le)]
      rw [show -(d-z)=z-d by ring]
      ring
    · have hz : z∉Iio d := h
      simp only [Φ,A,J,G,L,if_neg (fun h' => h (sub_pos.mp h')),
        indicator_of_notMem hz,max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),zero_div]
      ring
  rw [PE]
  change (∫ z, A z-J z+G z+L z/(N:ℝ) ∂μ)=_
  rw [integral_add (f:=fun z => A z-J z+G z) ((hA.sub hJ).add hG) (hL.div_const _),
    integral_add (f:=fun z => A z-J z) (hA.sub hJ) hG,integral_sub hA hJ,integral_div]
  have eA : (∫ z,A z ∂μ)=1-d/(N:ℝ) := by
    unfold A
    have hId : Integrable (fun z : ℝ => z) μ := hI
    have hExp' : (∫ z : ℝ,z ∂μ)=0 := hExp
    have hDiff : Integrable (fun z : ℝ => (z-d)/(N:ℝ)) μ :=
      (hId.sub (integrable_const d)).div_const (N:ℝ)
    rw [integral_add (integrable_const (1:ℝ)) hDiff,integral_div,
      integral_sub hId (integrable_const d),hExp']
    simp [integral_const,probReal_univ,one_smul,sub_eq_add_neg,neg_div]
  have eJ : (∫ z,J z ∂μ)=μ.real (Iio d) := by
    unfold J
    rw [integral_indicator measurableSet_Iio,integral_const]
    simp [Measure.real,Measure.restrict_apply_univ]
  rw [eA,eJ,show G=(Iio d).indicator (fun z => Real.exp (z-d)) from rfl,
    integral_indicator measurableSet_Iio]

#print axioms R44_actual_centered_zero_mean
#print axioms R44_actual_terminal_reference_payoff
end StrongMaximalEndpoint
