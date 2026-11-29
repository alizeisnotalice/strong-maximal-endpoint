import StrongMaximal.RankQuantile

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

theorem measurable_rankQuantile (r : ℝ) : Measurable (rankQuantile r) := by
  unfold rankQuantile
  fun_prop

/-- The fixed-action mean on ranks is the exact two-interval mixture
in the rearrangement operator (T), not an approximation. -/
noncomputable def scaledRankMeasure (r x : ℝ) : Measure ℝ :=
  (ENNReal.ofReal ((1+r)*x))⁻¹ •
    ((volume : Measure ℝ).restrict (Icc 0 x) + volume.restrict (Icc 0 (r*x)))

lemma volume_Iic_inter_Icc0 (s b : ℝ) :
    volume (Iic s ∩ Icc 0 b) = ENNReal.ofReal (min b s) := by
  rw [show Iic s ∩ Icc (0:ℝ) b = Icc 0 (min b s) by
    apply Set.ext
    intro y
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto, Real.volume_Icc, sub_zero]

lemma volume_Iic_inter_Ioo01 (s : ℝ) :
    volume (Iic s ∩ Ioo 0 1) = ENNReal.ofReal (min (1:ℝ) s) := by
  have hs : (Iic s ∩ Ioo 0 1 : Set ℝ) =ᵐ[volume] Iic s ∩ Icc 0 1 := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) (0 : ℝ),
      Measure.ae_ne (volume : Measure ℝ) (1 : ℝ)] with y hy0 hy1
    change (y ≤ s ∧ 0 < y ∧ y < 1) ↔ (y ≤ s ∧ 0 ≤ y ∧ y ≤ 1)
    exact and_congr_right fun _ => and_congr
      ⟨le_of_lt, fun h => lt_of_le_of_ne h hy0.symm⟩
      ⟨le_of_lt, fun h => lt_of_le_of_ne h hy1⟩
  rw [measure_congr hs, volume_Iic_inter_Icc0]

theorem scaledRank_measure_eq {r x : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hx : 0 < x) :
    unitRankUniform.map (fun t => x * rankQuantile r t) = scaledRankMeasure r x := by
  have hmq : Measurable (fun t => x * rankQuantile r t) := (measurable_rankQuantile r).const_mul _
  have : IsProbabilityMeasure (unitRankUniform.map (fun t => x * rankQuantile r t)) :=
    (Measure.isProbabilityMeasure_map_iff hmq.aemeasurable).2 inferInstance
  apply Measure.ext_of_Iic
  intro s
  let u := s/x
  let v := (u+min u r)/(1+r)
  have hpre : (fun t => x * rankQuantile r t) ⁻¹' Iic s = Iic v := by
    apply Set.ext
    intro t
    change (x * rankQuantile r t ≤ s) ↔ t ≤ v
    rw [mul_comm x, ← le_div_iff₀ hx, rankQuantile_le_iff hr]
  rw [Measure.map_apply hmq measurableSet_Iic, hpre, unitRankUniform,
    Measure.restrict_apply measurableSet_Iic, volume_Iic_inter_Ioo01,
    scaledRankMeasure, smul_apply, smul_eq_mul, add_apply,
    Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    volume_Iic_inter_Icc0, volume_Iic_inter_Icc0]
  have hden : 0 < (1+r)*x := mul_pos (by linarith) hx
  by_cases hs : 0 ≤ s
  · have huv : 0 ≤ u := div_nonneg hs hx.le
    have hn1 := le_min hx.le hs
    have hn2 := le_min (mul_nonneg hr hx.le) hs
    rw [← ENNReal.ofReal_add hn1 hn2, mul_comm, ← div_eq_mul_inv,
      ← ENNReal.ofReal_div_of_pos hden]
    congr 1
    have hm : min (r*x) s = min u r * x := by
      rw [mul_comm (min u r), mul_min_of_nonneg u r hx.le, mul_comm x u,
        show u*x = s from div_mul_cancel₀ s hx.ne', mul_comm x r, min_comm]
    by_cases hb : s ≤ x
    · have hu1 : u ≤ 1 := (div_le_one hx).2 hb
      have hv1 : v ≤ 1 := (div_le_one (by linarith : 0 < 1+r)).2
        (add_le_add hu1 (min_le_right _ _))
      rw [min_eq_right hv1, min_eq_right hb, hm]
      dsimp only [v, u]
      field_simp [hx.ne', (show 1+r ≠ 0 by linarith)]
    · have hxle : x ≤ s := le_of_not_ge hb
      have hrx : r*x ≤ x := by simpa using mul_le_mul_of_nonneg_right hr1 hx.le
      have hur : r ≤ u := (le_div_iff₀ hx).2 (hrx.trans hxle)
      have hv1 : 1 ≤ v := (le_div_iff₀ (by linarith : 0 < 1+r)).2 (by
        rw [one_mul, min_eq_right hur]
        have hu1 : 1 ≤ u := (le_div_iff₀ hx).2 (by simpa using hxle)
        linarith)
      rw [min_eq_left hv1, min_eq_left hxle, min_eq_left (hrx.trans hxle)]
      field_simp [hx.ne', (show 1+r ≠ 0 by linarith)]
      <;> ring
  · have hs0 : s ≤ 0 := le_of_not_ge hs
    have hu0 : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs0 hx.le
    have hv0 : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [min_le_left u r])
      (by linarith)
    rw [min_eq_right (hv0.trans zero_le_one),
      min_eq_right (hs0.trans hx.le), min_eq_right (hs0.trans (mul_nonneg hr hx.le)),
      ENNReal.ofReal_eq_zero.mpr hv0, ENNReal.ofReal_eq_zero.mpr hs0, add_zero, mul_zero]

/-- Literal rank step for the paper's (Tg), with both terms integrated
with respect to one-dimensional Lebesgue measure. -/
theorem scaledRank_expectation_eq {r x : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hx : 0 < x)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t, g (x * rankQuantile r t) ∂unitRankUniform) =
      ((∫⁻ y in Icc 0 x, g y) + (∫⁻ y in Icc 0 (r*x), g y)) /
        ENNReal.ofReal ((1+r)*x) := by
  have hmq : Measurable (fun t => x * rankQuantile r t) := (measurable_rankQuantile r).const_mul _
  rw [← lintegral_map hg hmq, scaledRank_measure_eq hr hr1 hx, scaledRankMeasure,
    lintegral_smul_measure, lintegral_add_measure, smul_eq_mul, mul_comm, ← div_eq_mul_inv]

#print axioms scaledRank_measure_eq
#print axioms scaledRank_expectation_eq

/-- One Bellman step in the original rank coordinates. -/
noncomputable def rankBellman (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 ≤ r ∧ r ≤ 1), ∫⁻ t, g (x * rankQuantile r t) ∂unitRankUniform

noncomputable def rearrangementT (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 ≤ r ∧ r ≤ 1),
    ((∫⁻ y in Icc 0 x, g y) + (∫⁻ y in Icc 0 (r*x), g y)) /
      ENNReal.ofReal ((1+r)*x)

theorem rankBellman_eq_rearrangementT (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    {x : ℝ} (hx : 0 < x) : rankBellman g x = rearrangementT g x := by
  unfold rankBellman rearrangementT
  apply iSup_congr
  intro r
  apply iSup_congr
  intro hr
  exact scaledRank_expectation_eq hr.1 hr.2 hx g hg

theorem rankBellman_mono {g f : ℝ → ℝ≥0∞} (hgf : g ≤ f) : rankBellman g ≤ rankBellman f := by
  intro x
  unfold rankBellman
  refine iSup_mono fun r => iSup_mono fun hr => ?_
  exact lintegral_mono fun t => hgf _

theorem rankBellman_antitone {g : ℝ → ℝ≥0∞} (hg : Antitone g) : Antitone (rankBellman g) := by
  intro x y hxy
  unfold rankBellman
  refine iSup_mono fun r => iSup_mono fun hr => ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
  have hq : 0 ≤ rankQuantile r t := le_trans
    (div_nonneg (mul_nonneg (by linarith [hr.1]) ht.1.le) (by norm_num)) (le_max_left _ _)
  exact hg (mul_le_mul_of_nonneg_right hxy hq)

theorem measurable_rankBellman {g : ℝ → ℝ≥0∞} (hg : Antitone g) : Measurable (rankBellman g) :=
  (rankBellman_antitone hg).measurable

#print axioms rankBellman_eq_rearrangementT
#print axioms rankBellman_antitone
#print axioms measurable_rankBellman

end StrongMaximalEndpoint

