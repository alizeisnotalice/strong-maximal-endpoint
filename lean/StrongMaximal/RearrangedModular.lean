import StrongMaximal.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter
open scoped ENNReal

/-- Equimeasurability for every continuous strictly increasing modular on
nonnegative values; restricted ranks require only the inequality. -/
theorem rearranged_modular_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0≤g y)
    {H : ℝ} (hH0 : 0≤H) (hH : ∀ y, g y≤H)
    {Ψ : ℝ→ℝ} (hΨ : Continuous Ψ) (hmono : StrictMonoOn Ψ (Ici 0))
    (hΨ0 : Ψ 0=0) {x : ℝ} (hx : 0≤x) :
    (∫⁻ y in Icc 0 x, ENNReal.ofReal (Ψ (decreasingRank μ g y))) ≤
      ∫⁻ y, ENNReal.ofReal (Ψ (g y)) ∂μ := by
  let r := decreasingRank μ g
  have hr0 (y : ℝ) : 0≤r y := decreasingRank_nonneg μ hH0 hH y
  have hrH (y : ℝ) : r y≤H := decreasingRank_le_cap μ hH0 hH y
  have hr : Measurable r := (decreasingRank_antitone μ hH0 hH).measurable
  have hΨn {z : ℝ} (hz : 0≤z) : 0≤Ψ z := by
    rw [←hΨ0]
    exact hmono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hz) hz
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun y => hΨn (hr0 y))
    (hΨ.measurable.comp hr).aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun y => hΨn (hg0 y))
      (hΨ.measurable.comp hg).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  by_cases htH : t≤Ψ H
  · have hI : t∈Icc (Ψ 0) (Ψ H) := by rw [hΨ0]; exact ⟨ht.le,htH⟩
    obtain ⟨s,hs,hst⟩ := intermediate_value_Icc hH0 hΨ.continuousOn hI
    have he {z : ℝ} (hz : 0≤z) : t<Ψ z ↔ s<z := by
      rw [←hst]
      exact hmono.lt_iff_lt (mem_Ici.2 hs.1) (mem_Ici.2 hz)
    have hsetR : {y : ℝ | t<Ψ (r y)} = {y : ℝ | ENNReal.ofReal y<strictDist μ g s} := by
      ext y
      exact (he (hr0 y)).trans (decreasingRank_gt_iff μ hg hH0 hH y hs.1)
    have hsetG : {y : X | t<Ψ (g y)} = {y : X | s<g y} := by
      ext y
      exact he (hg0 y)
    have hMR : MeasurableSet {y : ℝ | t<Ψ (r y)} :=
      measurableSet_lt measurable_const (hΨ.measurable.comp hr)
    rw [Measure.restrict_apply hMR,hsetR,volume_ofReal_rank_cutoff hx,hsetG]
    exact min_le_right _ _
  · have hempty : {y : ℝ | t<Ψ (r y)}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hle : Ψ (r y)≤Ψ H := hmono.monotoneOn (mem_Ici.2 (hr0 y))
        (mem_Ici.2 hH0) (hrH y)
      exact htH ((show t<Ψ (r y) from hy).le.trans hle)
    simp [hempty]

theorem rearranged_Phi_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (n : ℕ) {g : X → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0≤g y)
    {H : ℝ} (hH0 : 0≤H) (hH : ∀ y, g y≤H) {x : ℝ} (hx : 0≤x) :
    (∫⁻ y in Ioc 0 x, ENNReal.ofReal (Phi n (decreasingRank μ g y))) ≤
      ∫⁻ y, ENNReal.ofReal (Phi n (g y)) ∂μ := by
  rw [restrict_Ioc_eq_restrict_Icc]
  apply rearranged_modular_le μ hg hg0 hH0 hH _ (Phi_strictMonoOn n) (Phi_zero n) hx
  have hlog : Continuous logPos := by
    have he : logPos = Real.posLog := by funext x; unfold logPos Real.posLog; exact max_comm _ _
    rw [he]
    exact Real.continuous_posLog
  unfold Phi
  exact continuous_id.mul ((continuous_const.add hlog).pow _)

#print axioms rearranged_modular_le
#print axioms rearranged_Phi_le
end StrongMaximalEndpoint
