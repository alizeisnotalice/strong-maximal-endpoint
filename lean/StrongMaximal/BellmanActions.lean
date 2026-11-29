import StrongMaximal.Directional
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace StrongMaximalEndpoint

open Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable def rankActionMean (g : ℝ → ℝ≥0∞) (x r : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, g (x * rankQuantile r t) ∂unitRankUniform

theorem measurable_rankActionMean (g : ℝ → ℝ≥0∞) (hg : Measurable g) (r : ℝ) :
    Measurable (fun x => rankActionMean g x r) := by
  have hm : Measurable (Function.uncurry fun (x : ℝ) (t : ℝ) =>
      g (x * rankQuantile r t)) := by
    change Measurable (fun p : ℝ × ℝ => g (p.1 * rankQuantile r p.2))
    exact hg.comp (measurable_fst.mul ((measurable_rankQuantile r).comp measurable_snd))
  unfold rankActionMean
  exact Measurable.lintegral_prod_right hm

theorem rankActionMean_le_cap (g : ℝ → ℝ≥0∞) {c : ℝ≥0∞} (hcap : ∀ x, g x ≤ c)
    (x r : ℝ) : rankActionMean g x r ≤ c := by
  unfold rankActionMean
  calc
    _ ≤ ∫⁻ _ : ℝ, c ∂unitRankUniform := lintegral_mono fun t => hcap _
    _ = c := by simp

theorem rankBellman_le_cap (g : ℝ → ℝ≥0∞) {c : ℝ≥0∞} (hcap : ∀ x, g x ≤ c)
    (x : ℝ) : rankBellman g x ≤ c := by
  exact iSup_le fun r => iSup_le fun _ => rankActionMean_le_cap g hcap x r

theorem continuousOn_rankPrimitive (g : ℝ → ℝ≥0∞) (hg : Measurable g) {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hcap : ∀ x, g x ≤ c) {x : ℝ} (_hx : 0 < x) :
    ContinuousOn (fun b : ℝ => ∫⁻ y in Icc 0 b, g y) (Icc 0 x) := by
  let G : ℝ → ℝ := fun y => (g y).toReal
  have hne (y : ℝ) : g y ≠ ∞ := ne_of_lt ((hcap y).trans_lt (lt_top_iff_ne_top.mpr hc))
  have hgG : Measurable G := hg.ennreal_toReal
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 x)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hint : IntegrableOn G (Icc 0 x) := by
    apply Integrable.of_bound hgG.aestronglyMeasurable c.toReal
    exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hc (hcap y)
  have hcont := (intervalIntegral.continuousOn_primitive_Icc hint)
  have he (b : ℝ) (hb : b ∈ Icc (0 : ℝ) x) :
      (∫⁻ y in Icc 0 b, g y) = ENNReal.ofReal (∫ y in Icc 0 b, G y) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (hint.mono_set (Icc_subset_Icc le_rfl hb.2)) (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    apply lintegral_congr
    intro y
    exact (ENNReal.ofReal_toReal (hne y)).symm
  exact (ENNReal.continuous_ofReal.comp_continuousOn hcont).congr he

/-- The genuine rank-action objective is continuous on the *closed* action
interval for bounded measurable profiles, including the endpoints. -/
theorem continuousOn_rankActionMean (g : ℝ → ℝ≥0∞) (hg : Measurable g) {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hcap : ∀ x, g x ≤ c) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (rankActionMean g x) (Icc 0 1) := by
  let P : ℝ → ℝ≥0∞ := fun b => ∫⁻ y in Icc 0 b, g y
  have hP : ContinuousOn P (Icc 0 x) := continuousOn_rankPrimitive g hg hc hcap hx
  have hPc : ContinuousOn (fun r => P (r*x)) (Icc (0 : ℝ) 1) :=
    hP.comp (continuous_id.mul_const x).continuousOn (fun r hr =>
      ⟨mul_nonneg hr.1 hx.le, by simpa using mul_le_mul_of_nonneg_right hr.2 hx.le⟩)
  have hD : Continuous (fun r : ℝ => ENNReal.ofReal ((1+r)*x)) :=
    ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_id).mul_const x)
  intro r hr
  have hDr : ENNReal.ofReal ((1+r)*x) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr
    (mul_pos (by linarith [hr.1]) hx))
  have hnum : ContinuousWithinAt (fun s => P x + P (s*x)) (Icc 0 1) r :=
    continuousWithinAt_const.add (hPc r hr)
  have hquot := ENNReal.Tendsto.div hnum (Or.inr hDr)
    (hD.continuousWithinAt (s := Icc (0 : ℝ) 1) (x := r)) (Or.inl ENNReal.ofReal_ne_top)
  have he : EqOn (fun r => (P x + P (r*x)) / ENNReal.ofReal ((1+r)*x))
      (rankActionMean g x) (Icc 0 1) := fun r hr =>
    (scaledRank_expectation_eq hr.1 hr.2 hx g hg).symm
  have her : (P x + P (r*x)) / ENNReal.ofReal ((1+r)*x) = rankActionMean g x r := he hr
  change Tendsto _ _ (𝓝 ((P x + P (r*x)) / ENNReal.ofReal ((1+r)*x))) at hquot
  rw [her] at hquot
  exact hquot.congr' (eventuallyEq_of_mem self_mem_nhdsWithin he)

#print axioms continuousOn_rankActionMean

/-- Clamping the rational actions includes both endpoints and provides a
countable dense family of allowed actions. -/
def rankClamp (r : ℝ) : ℝ := max 0 (min 1 r)

theorem rankClamp_mem (r : ℝ) : rankClamp r ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem rankClamp_of_mem {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : rankClamp r = r := by
  unfold rankClamp
  rw [min_eq_right hr.2, max_eq_right hr.1]

theorem rankBellman_eq_rational (g : ℝ → ℝ≥0∞) (hg : Measurable g) {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hcap : ∀ x, g x ≤ c) {x : ℝ} (hx : 0 < x) :
    rankBellman g x = ⨆ q : ℚ, rankActionMean g x (rankClamp (q : ℝ)) := by
  let S := ⨆ q : ℚ, rankActionMean g x (rankClamp (q : ℝ))
  have hcont : Continuous (fun r : ℝ => rankActionMean g x (rankClamp r)) := by
    have hm : Continuous rankClamp := by
      unfold rankClamp
      exact continuous_const.max (continuous_const.min continuous_id)
    exact (continuousOn_rankActionMean g hg hc hcap hx).comp_continuous hm rankClamp_mem
  have hclosed : IsClosed {r : ℝ | rankActionMean g x (rankClamp r) ≤ S} :=
    isClosed_Iic.preimage hcont
  have hdense : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have hclosure : closure (range (fun q : ℚ => (q : ℝ))) ⊆
      {r : ℝ | rankActionMean g x (rankClamp r) ≤ S} := by
    apply closure_minimal _ hclosed
    rintro _ ⟨q,rfl⟩
    exact le_iSup (fun q : ℚ => rankActionMean g x (rankClamp (q : ℝ))) q
  change rankBellman g x = S
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => ?_
    have he : r ∈ closure (range (fun q : ℚ => (q : ℝ))) := hdense r
    have hh := hclosure he
    change rankActionMean g x (rankClamp r) ≤ S at hh
    rw [rankClamp_of_mem hr] at hh
    exact hh
  · refine iSup_le fun q => ?_
    exact le_iSup_of_le (rankClamp (q : ℝ))
      (le_iSup (fun _ : 0 ≤ rankClamp (q : ℝ) ∧ rankClamp (q : ℝ) ≤ 1 =>
        rankActionMean g x (rankClamp (q : ℝ))) (rankClamp_mem _))

#print axioms rankBellman_eq_rational

/-- The proof's countable first-near-maximizer construction genuinely
produces a measurable admissible action as a function of the current
rank, with a uniform choice-error bound on all positive ranks. -/
theorem measurable_rank_nearMax (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hgA : Antitone g)
    {c ε : ℝ≥0∞} (hc : c ≠ ∞) (hcap : ∀ x, g x ≤ c) (hε : ε ≠ 0) :
    ∃ a : ℝ → ℝ, Measurable a ∧ (∀ x, a x ∈ Icc (0:ℝ) 1) ∧
      ∀ x > 0, rankBellman g x < rankActionMean g x (a x) + ε := by
  classical
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let A : ℕ → ℝ := fun j => rankClamp (q j : ℝ)
  let p : ℝ → ℕ → Prop := fun x j =>
    x ≤ 0 ∨ rankBellman g x < rankActionMean g x (A j) + ε
  have hp (x : ℝ) : ∃ j, p x j := by
    by_cases hx : 0 < x
    · have hn : rankBellman g x ≠ ∞ :=
        ne_of_lt ((rankBellman_le_cap g hcap x).trans_lt (lt_top_iff_ne_top.mpr hc))
      have hlt := ENNReal.lt_add_right hn hε
      have hbell := rankBellman_eq_rational g hg hc hcap hx
      rw [hbell, add_comm _ ε, ENNReal.add_iSup] at hlt
      obtain ⟨r,hr⟩ := lt_iSup_iff.mp hlt
      obtain ⟨j,hj⟩ := hq r
      refine ⟨j,Or.inr ?_⟩
      unfold A
      rw [hbell]
      simpa only [hj, add_comm ε] using hr
    · exact ⟨0,Or.inl (le_of_not_gt hx)⟩
  let j : ℝ → ℕ := fun x => Nat.find (hp x)
  have hj : Measurable j := measurable_find hp fun k =>
    measurableSet_Iic.union (measurableSet_lt (measurable_rankBellman hgA)
      ((measurable_rankActionMean g hg (A k)).add measurable_const))
  refine ⟨A ∘ j, (Measurable.of_discrete (f := A)).comp hj,
    fun x => rankClamp_mem _, ?_⟩
  intro x hx
  exact (Nat.find_spec (hp x)).resolve_left (not_le_of_gt hx)

#print axioms measurable_rank_nearMax

end StrongMaximalEndpoint

