import StrongMaximal.Sunrise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter
open scoped Topology Interval ENNReal

def lineStrictHalo (f : ℝ → ℝ) (s : ℝ) : Set ℝ :=
  {x | ∃ a b, a ≤ x ∧ x ≤ b ∧ s*(b-a) < ∫ t in Icc a b, f t}

noncomputable def excessPrimitive (f : ℝ → ℝ) (s x : ℝ) : ℝ :=
  ∫ t in 0..x, (f t - s)

theorem continuous_excessPrimitive {f : ℝ → ℝ} (hf : Integrable f) (s : ℝ) :
    Continuous (excessPrimitive f s) :=
  intervalIntegral.continuous_primitive
    (fun _ _ => hf.intervalIntegrable.sub intervalIntegrable_const) 0

theorem lineStrictHalo_eq_sunrise {f : ℝ → ℝ} (hf : Integrable f) (s : ℝ) :
    lineStrictHalo f s = sunriseLeft (excessPrimitive f s) ∪ sunriseRight (excessPrimitive f s) := by
  rw [← sunrise_twoSided_eq]
  apply Set.ext
  intro x
  simp only [lineStrictHalo, mem_ofPred_eq]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply and_congr_right
  intro ha
  apply and_congr_right
  intro hb
  have hab := ha.trans hb
  have hi : ∀ p q, IntervalIntegrable (fun t => f t - s) volume p q :=
    fun _ _ => hf.intervalIntegrable.sub intervalIntegrable_const
  have hdiff := intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
  conv_rhs at hdiff =>
    rw [intervalIntegral.integral_sub hf.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (b-a),
      intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  change _ ↔ (∫ t in 0..a, f t - s) < (∫ t in 0..b, f t - s)
  constructor <;> intro h <;> linarith

theorem lineStrictHalo_bounded {f : ℝ → ℝ} (hf : Integrable f) (hpos : ∀ t, 0 ≤ f t)
    {l u s : ℝ} (hs : 0 < s) (hsupp : ∀ t ∉ Icc l u, f t = 0) :
    lineStrictHalo f s ⊆ Icc (l-(∫ t, f t)/s) (u+(∫ t, f t)/s) := by
  intro x hx
  obtain ⟨a,b,hax,hxb,hab⟩ := hx
  have hlen : b-a < (∫ t, f t)/s := (lt_div_iff₀ hs).mpr (by
    rw [mul_comm (b-a)]
    exact hab.trans_le (setIntegral_le_integral hf (ae_of_all _ hpos)))
  have hy : ∃ y ∈ Icc a b, y ∈ Icc l u := by
    by_contra! he
    have hz : (∫ t in Icc a b, f t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => hsupp y (he y hy)
    rw [hz] at hab
    exact (not_lt_of_ge (mul_nonneg hs.le (sub_nonneg.mpr (hax.trans hxb)))) hab
  obtain ⟨y,hy,hy'⟩ := hy
  exact ⟨by linarith [hy.2,hy'.1], by linarith [hy.1,hy'.2]⟩

/-- Actual one-dimensional maximal superlevel inequality on nonnegative
integrable input supported in a bounded interval. This is the algebra
prior to taking the transverse integral and global decreasing rearrangement. -/
theorem lineStrictHalo_sharp_primitive {f : ℝ → ℝ} (hf : Integrable f)
    (hpos : ∀ t, 0 ≤ f t) {l u s : ℝ} (hs : 0 < s) (hsupp : ∀ t ∉ Icc l u, f t = 0) :
    s * (volume (lineStrictHalo f s)).toReal ≤ (∫ t in lineStrictHalo f s, f t) +
      ∫ t, max (f t - s) 0 := by
  let P := excessPrimitive f s
  let D := lineStrictHalo f s
  have hco : Continuous P := continuous_excessPrimitive hf s
  have hD : D = sunriseLeft P ∪ sunriseRight P := lineStrictHalo_eq_sunrise hf s
  have hsub := lineStrictHalo_bounded hf hpos hs hsupp
  have hL : sunriseLeft P ⊆ D := hD ▸ subset_union_left
  have hR : sunriseRight P ⊆ D := hD ▸ subset_union_right
  have hfinite : IsFiniteMeasure ((volume : Measure ℝ).restrict D) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsub).trans_lt (by simp [Real.volume_Icc])
  have hfi : IntegrableOn (fun t => f t - s) D := hf.integrableOn.sub (integrable_const _)
  have hfmax : Integrable (fun t => max (f t - s) 0) := by
    apply hf.mono' (((hf.aemeasurable.sub aemeasurable_const).max
      aemeasurable_const).aestronglyMeasurable)
    apply ae_of_all
    intro t
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    change max (f t-s) 0 ≤ f t
    exact max_le (by linarith) (hpos t)
  have hprim (a b : ℝ) (_ : a < b) :
      (∫ t in a..b, f t - s) = P b - P a := by
    exact (intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable.sub intervalIntegrable_const)
      (hf.intervalIntegrable.sub intervalIntegrable_const)).symm
  have hmass := sunrise_union_excess_ge hco
    (bddBelow_Icc.mono (hL.trans hsub)) (bddAbove_Icc.mono (hL.trans hsub))
    (bddBelow_Icc.mono (hR.trans hsub)) (bddAbove_Icc.mono (hR.trans hsub))
    (hfi.mono_set hL) (hfi.mono_set hR) hfmax hprim
  rw [← hD, integral_sub hf.integrableOn (integrable_const _),
    integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] at hmass
  dsimp [D] at hmass
  rw [mul_comm _ s] at hmass
  linarith

#print axioms lineStrictHalo_eq_sunrise
#print axioms lineStrictHalo_sharp_primitive

/-- Lebesgue differentiation supplies the manuscript's b ≤ D, in the
stronger a.e. form that each strict input superlevel lies in its line halo. -/
theorem ae_input_superlevel_in_lineHalo {f : ℝ → ℝ} (hf : Integrable f) (s : ℝ) :
    ∀ᵐ x : ℝ ∂volume, s < f x → x ∈ lineStrictHalo f s := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable] with x hx hfx
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (hx x)).2
  have hev : ∀ᶠ y in 𝓝[>] x, s < slope (fun z => ∫ (t : ℝ) in x..z, f t) x y :=
    h (Ioi_mem_nhds hfx)
  obtain ⟨y, hy, hsy⟩ := Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hev)
  have hxy : x < y := hy
  have hsl : s < (y-x)⁻¹ * ∫ t in Icc x y, f t := by
    simpa [slope, intervalIntegral.integral_of_le hxy.le, ← integral_Icc_eq_integral_Ioc,
      smul_eq_mul] using (show s < slope (fun z => ∫ (t : ℝ) in x..z, f t) x y from hsy)
  refine ⟨x,y,le_rfl,hxy.le,?_⟩
  rwa [inv_mul_eq_div, lt_div_iff₀ (sub_pos.mpr hxy)] at hsl

#print axioms ae_input_superlevel_in_lineHalo

end StrongMaximalEndpoint

