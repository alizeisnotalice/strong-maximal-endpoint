import StrongMaximal.ReceiverCDF
import StrongMaximal.RectangleProbability
import Mathlib.Probability.Distributions.Exponential

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The law of E + a B for independent E of rate one and B of parameter
(1 + exp a)⁻¹, represented as the two possible conditional laws. -/
noncomputable def incrementLaw (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - (1 + Real.exp a)⁻¹) • expMeasure 1 +
    ENNReal.ofReal ((1 + Real.exp a)⁻¹) • (expMeasure 1).map (fun e => e + a)

theorem exp_one_Ici (t : ℝ) :
    expMeasure 1 (Ici t) = ENNReal.ofReal (Real.exp (-(max 0 t))) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hnull : expMeasure 1 ({t} : Set ℝ) = 0 := by
    change (volume.withDensity (gammaPDF 1 1)) ({t} : Set ℝ) = 0
    exact (withDensity_absolutelyContinuous (volume : Measure ℝ) _) Real.volume_singleton
  have hIoi : expMeasure 1 (Ioi t) = expMeasure 1 (Ici t) := by
    apply measure_congr
    have hne : ∀ᵐ x ∂ expMeasure 1, x ≠ t := by
      simpa only [ae_iff, not_not, Set.ofPred_eq_eq_singleton] using hnull
    filter_upwards [hne] with x hxt
    exact (lt_iff_le_and_ne).trans (and_iff_left (Ne.symm hxt))
  rw [← hIoi, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
  have hcdf := cdf_expMeasure_eq (r := 1) zero_lt_one t
  rw [cdf_eq_real, measureReal_def, one_mul] at hcdf
  have hv : expMeasure 1 (Iic t) = ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-t) else 0) := by
    rw [← hcdf, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hv]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, max_eq_right ht, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))]
    congr 1
    ring
  · simp [ht, max_eq_left (le_of_not_ge ht)]

theorem incrementLaw_Ici (a t : ℝ) (ht : 0 ≤ t) :
    incrementLaw a (Ici t) = ENNReal.ofReal ((1 - (1 + Real.exp a)⁻¹) * Real.exp (-t) +
      (1 + Real.exp a)⁻¹ * Real.exp (-(max 0 (t-a)))) := by
  have hpre : (fun e : ℝ => e + a) ⁻¹' Ici t = Ici (t-a) := by
    apply Set.ext
    intro e
    change (t ≤ e + a) ↔ (t - a ≤ e)
    constructor <;> intro h <;> linarith
  rw [incrementLaw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply (by fun_prop) measurableSet_Ici, hpre, exp_one_Ici, exp_one_Ici, max_eq_right ht]
  have hp : 0 ≤ (1 + Real.exp a)⁻¹ := by positivity
  have hq : 0 ≤ 1 - (1 + Real.exp a)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a]))
  rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_add (mul_nonneg hq (Real.exp_pos _).le) (mul_nonneg hp (Real.exp_pos _).le)]

#print axioms exp_one_Ici
#print axioms incrementLaw_Ici

/-- The ambient expression for each relative logarithmic increment.
It may be assigned an arbitrary value when the sampled coordinate is zero,
as Lebesgue measure of that point is zero. -/
noncomputable def rankIncrement (x y : ℝ) : ℝ := -Real.log (|y| / |x|)

theorem measurable_rankIncrement (x : ℝ) : Measurable (rankIncrement x) := by
  unfold rankIncrement
  fun_prop

theorem receiver_incrementLaw (x a : ℝ) (hx : x ≠ 0) (ha : 0 ≤ a) :
    let r := Real.exp (-a)
    (intervalUniform (min x (-(r*x))) (max x (-(r*x)))).map (rankIncrement x) =
      incrementLaw a := by
  dsimp only
  let r := Real.exp (-a)
  let L := min x (-(r*x))
  let U := max x (-(r*x))
  let P := intervalUniform L U
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hLU : L < U := (receiverRect (fun _ : Fin 1 => x) (fun _ => r)
    (fun _ => hx) (fun _ => hr)).lt 0
  have : IsProbabilityMeasure P := intervalUniform_probability hLU
  have : IsProbabilityMeasure (P.map (rankIncrement x)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_rankIncrement x).aemeasurable).2 inferInstance
  change P.map (rankIncrement x) = _
  apply Measure.ext_of_Ici
  intro t
  rw [Measure.map_apply (measurable_rankIncrement x) measurableSet_Ici]
  have hnonneg (y : ℝ) (hy : y ∈ Icc L U) :
      0 ≤ rankIncrement x y := by
    by_cases hyz : y = 0
    · simp [rankIncrement, hyz]
    · have habs : |y| ≤ |x| := by
        have hxa : |-(r*x)| ≤ |x| := by
          rw [abs_neg, abs_mul, abs_of_nonneg hr]
          simpa using mul_le_mul_of_nonneg_right hr1 (abs_nonneg x)
        exact abs_le.mpr ⟨(le_min (neg_abs_le x) (abs_le.mp hxa).1).trans hy.1,
          hy.2.trans (max_le (le_abs_self x) (abs_le.mp hxa).2)⟩
      exact neg_nonneg.mpr (Real.log_nonpos (by positivity)
        ((div_le_one (abs_pos.mpr hx)).2 habs))
  have ht' : P ((rankIncrement x) ⁻¹' Ici t) =
      P ((rankIncrement x) ⁻¹' Ici (max 0 t)) := by
    change (volume (Icc L U))⁻¹ * (volume.restrict (Icc L U)) ((rankIncrement x) ⁻¹' Ici t) = _
    unfold P intervalUniform
    simp only [smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply (measurableSet_Ici.preimage (measurable_rankIncrement x)),
      Measure.restrict_apply (measurableSet_Ici.preimage (measurable_rankIncrement x))]
    congr 1
    apply congrArg (volume : Measure ℝ)
    apply Set.ext
    intro y
    change (t ≤ rankIncrement x y ∧ y ∈ Icc L U) ↔
      (max 0 t ≤ rankIncrement x y ∧ y ∈ Icc L U)
    exact and_congr_left fun hy => ⟨fun h => max_le (hnonneg y hy) h,
      fun h => (le_max_right _ _).trans h⟩
  rw [ht']
  let t₀ := max 0 t
  let u := Real.exp (-t₀)
  have ht₀ : 0 ≤ t₀ := le_max_left _ _
  have hsets : ((rankIncrement x) ⁻¹' Ici t₀ ∩ Icc L U) =ᵐ[volume]
      (Icc L U ∩ Icc (-(u*|x|)) (u*|x|)) := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0 : ℝ)] with y hy
    have hden := abs_pos.mpr hx
    have harg : 0 < |y| / |x| := div_pos (abs_pos.mpr hy) hden
    have hp : t₀ ≤ rankIncrement x y ↔ |y| ≤ u * |x| := by
      rw [show u = Real.exp (-t₀) by rfl, ← div_le_iff₀ hden, ← Real.log_le_iff_le_exp harg]
      unfold rankIncrement
      constructor <;> intro h <;> linarith
    change (t₀ ≤ rankIncrement x y ∧ y ∈ Icc L U) ↔
      (y ∈ Icc L U ∧ -(u*|x|) ≤ y ∧ y ≤ u*|x|)
    rw [hp, abs_le, and_comm]
  have hm : P ((rankIncrement x) ⁻¹' Ici t₀) =
      ENNReal.ofReal ((u + min u r) / (1 + r)) := by
    unfold P intervalUniform
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply
      (measurableSet_Ici.preimage (measurable_rankIncrement x)), measure_congr hsets,
      mul_comm, ← div_eq_mul_inv]
    exact receiver_interval_abs_cdf_normalized x r u hx hr (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht₀))
  rw [show max 0 t = t₀ by rfl, hm, show u = Real.exp (-t₀) by rfl,
    show r = Real.exp (-a) by rfl, logRank_tail_formula]
  by_cases ht : 0 ≤ t
  · rw [show t₀ = t from max_eq_right ht, incrementLaw_Ici a t ht]
  · have ht₀z : t₀ = 0 := max_eq_left (le_of_not_ge ht)
    have hpre : (fun e : ℝ => e + a) ⁻¹' Ici t = Ici (t-a) := by
      apply Set.ext
      intro e
      change (t ≤ e + a) ↔ (t-a ≤ e)
      constructor <;> intro h <;> linarith
    rw [incrementLaw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (by fun_prop) measurableSet_Ici, hpre, exp_one_Ici, exp_one_Ici, ht₀z,
      max_eq_left (show t ≤ 0 by linarith), max_eq_left (show t-a ≤ 0 by linarith),
      max_eq_left (show 0-a ≤ 0 by linarith), neg_zero, Real.exp_zero, mul_one, mul_one,
      ENNReal.ofReal_one, mul_one, mul_one,
      ← ENNReal.ofReal_add _ (by positivity)]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a]))

#print axioms receiver_incrementLaw

/-- Equality of the actual joint pushforward measure and the independent
increment product. This identifies all measurable events, not only
coordinate tails. -/
theorem receiver_joint_incrementLaw {n : ℕ} (x a : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (ha : ∀ i, 0 ≤ a i) :
    let r := fun i => Real.exp (-a i)
    let R := receiverRect x r hx (fun i => (Real.exp_pos (-a i)).le)
    (((volume R.carrier)⁻¹ • (volume : Measure (Fin n → ℝ)).restrict R.carrier)).map
      (fun y i => rankIncrement (x i) (y i)) = Measure.pi (fun i => incrementLaw (a i)) := by
  dsimp only
  let r := fun i => Real.exp (-a i)
  let R := receiverRect x r hx (fun i => (Real.exp_pos (-a i)).le)
  change (((volume R.carrier)⁻¹ • (volume : Measure (Fin n → ℝ)).restrict R.carrier)).map _ = _
  rw [rectUniform_product]
  have (i : Fin n) : IsProbabilityMeasure (intervalUniform (R.lo i) (R.hi i)) :=
    intervalUniform_probability (R.lt i)
  have (i : Fin n) :
      IsProbabilityMeasure ((intervalUniform (R.lo i) (R.hi i)).map (rankIncrement (x i))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_rankIncrement (x i)).aemeasurable).2 inferInstance
  rw [Measure.pi_map_pi (fun i => (measurable_rankIncrement (x i)).aemeasurable)]
  congr 1
  funext i
  exact receiver_incrementLaw (x i) (a i) (hx i) (ha i)

#print axioms receiver_joint_incrementLaw

/-- Bernoulli law, with the probability of the point a equal to the
paper's p(a); at a=0 the two atoms naturally coalesce. -/
noncomputable def scaledBernoulliLaw (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - (1 + Real.exp a)⁻¹) • Measure.dirac 0 +
    ENNReal.ofReal ((1 + Real.exp a)⁻¹) • Measure.dirac a

instance scaledBernoulliLaw_probability (a : ℝ) :
    IsProbabilityMeasure (scaledBernoulliLaw a) := by
  constructor
  have hp : 0 ≤ (1 + Real.exp a)⁻¹ := by positivity
  have hq : 0 ≤ 1 - (1 + Real.exp a)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a]))
  simp only [scaledBernoulliLaw, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add hq hp, sub_add_cancel, ENNReal.ofReal_one]

/-- The previously defined conditional mixture is literally the law of
the sum on the product of the exponential and Bernoulli measures. -/
theorem incrementLaw_independent_sum (a : ℝ) :
    ((expMeasure 1).prod (scaledBernoulliLaw a)).map
      (fun z : ℝ × ℝ => z.1 + z.2) = incrementLaw a := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  apply Measure.ext
  intro s hs
  have hsum : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := by fun_prop
  rw [Measure.map_apply hsum hs, Measure.prod_apply_symm (hs.preimage hsum)]
  change (∫⁻ y, expMeasure 1 ((fun x : ℝ => x + y) ⁻¹' s) ∂scaledBernoulliLaw a) = _
  have hm : Measurable (fun y : ℝ => expMeasure 1 ((fun x : ℝ => x + y) ⁻¹' s)) :=
    measurable_measure_prodMk_right (hs.preimage hsum)
  rw [scaledBernoulliLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm, lintegral_dirac' _ hm, incrementLaw, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply (by fun_prop) hs]
  simp

#print axioms incrementLaw_independent_sum

end StrongMaximalEndpoint

