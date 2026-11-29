import StrongMaximal.Transverse
import Mathlib.MeasureTheory.Integral.Layercake

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

section Rearrangement
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def strictDist (f : X → ℝ) (s : ℝ) : ℝ≥0∞ := μ {x | s < f x}

noncomputable def decreasingRank (f : X → ℝ) (x : ℝ) : ℝ :=
  sSup (insert 0 {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal x < strictDist μ f s})

theorem strictDist_antitone (f : X → ℝ) : Antitone (strictDist μ f) :=
  fun _ _ h => measure_mono fun _ hy => h.trans_lt hy

theorem decreasingRank_support_bdd (f : X → ℝ) {H : ℝ}
    (hH0 : 0 ≤ H) (hH : ∀ x, f x ≤ H) (x : ℝ) :
    BddAbove (insert 0 {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal x < strictDist μ f s}) := by
  refine ⟨H,?_⟩
  intro s hs
  rcases hs with he | he
  · subst s; exact hH0
  · by_contra! hh
    have hempty : {y | s < f y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => (not_lt_of_ge ((hH y).trans hh.le)) hy
    have hq := he.2
    simp [strictDist, hempty] at hq

theorem decreasingRank_nonneg {f : X → ℝ} {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ x, f x ≤ H) (x : ℝ) : 0 ≤ decreasingRank μ f x :=
  le_csSup (decreasingRank_support_bdd μ f hH0 hH x) (mem_insert _ _)

theorem decreasingRank_le_cap {f : X → ℝ} {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ x, f x ≤ H) (x : ℝ) : decreasingRank μ f x ≤ H := by
  unfold decreasingRank
  apply csSup_le (insert_nonempty _ _)
  intro s hs
  rcases hs with he | he
  · subst s; exact hH0
  · by_contra! hh
    have hempty : {y | s < f y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => (not_lt_of_ge ((hH y).trans hh.le)) hy
    have hq := he.2
    simp [strictDist, hempty] at hq

theorem decreasingRank_antitone {f : X → ℝ} {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ x, f x ≤ H) : Antitone (decreasingRank μ f) := by
  intro x y hxy
  unfold decreasingRank
  apply csSup_le_csSup (decreasingRank_support_bdd μ f hH0 hH x) (insert_nonempty _ _)
  intro s hs
  rcases hs with he | he
  · exact Or.inl he
  · exact Or.inr ⟨he.1, (ENNReal.ofReal_le_ofReal hxy).trans_lt he.2⟩

theorem strictDist_countable_right (f : X → ℝ) (_hm : Measurable f) (t : ℝ) :
    strictDist μ f t = ⨆ j : ℕ, strictDist μ f (t + 1 / ((j : ℝ)+1)) := by
  have hu : {x | t < f x} = ⋃ j : ℕ, {x | t + 1/((j : ℝ)+1) < f x} := by
    apply Set.ext
    intro x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr (show t < f x from hx))
      exact ⟨j, by change t + 1/((j : ℝ)+1) < f x; linarith⟩
    · rintro ⟨j,hj⟩
      have hj' : t + 1/((j : ℝ)+1) < f x := hj
      have hp : 0 < (1 : ℝ)/((j : ℝ)+1) := by positivity
      change t < f x
      linarith
  have hmono : Monotone fun j : ℕ => {x | t + 1/((j : ℝ)+1) < f x} := by
    intro j k hjk x hx
    have hcast : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hp : (0 : ℝ) < (j : ℝ)+1 := by positivity
    have hh : (1 : ℝ)/((k : ℝ)+1) ≤ 1/((j : ℝ)+1) :=
      one_div_le_one_div_of_le hp (by linarith)
    have hx' : t + 1/((j : ℝ)+1) < f x := hx
    change t + 1/((k : ℝ)+1) < f x
    linarith
  unfold strictDist
  rw [hu, hmono.measure_iUnion]

/-- The exact strict distribution identity for decreasing rearrangement,
with no atomlessness assumption on the values of the input. -/
theorem decreasingRank_gt_iff {f : X → ℝ} (hm : Measurable f) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ x, f x ≤ H) (x : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    s < decreasingRank μ f x ↔ ENNReal.ofReal x < strictDist μ f s := by
  unfold decreasingRank
  rw [lt_csSup_iff (decreasingRank_support_bdd μ f hH0 hH x) (insert_nonempty _ _)]
  constructor
  · rintro ⟨t, h, hst⟩
    rcases h with he | he
    · subst t; exact (not_lt_of_ge hs hst).elim
    · exact he.2.trans_le (strictDist_antitone μ f hst.le)
  · intro h
    rw [strictDist_countable_right μ f hm s] at h
    obtain ⟨j,hj⟩ := lt_iSup_iff.mp h
    have hp : 0 < (1 : ℝ)/((j : ℝ)+1) := by positivity
    exact ⟨s + 1/((j : ℝ)+1), Or.inr ⟨by linarith,hj⟩, by linarith⟩

#print axioms decreasingRank_gt_iff
theorem volume_ofReal_rank_cutoff {a : ℝ} (_ha : 0 ≤ a) (z : ℝ≥0∞) :
    volume ({x : ℝ | ENNReal.ofReal x < z} ∩ Icc 0 a) = min (ENNReal.ofReal a) z := by
  by_cases hz : z = ∞
  · subst z
    simp [ENNReal.ofReal_lt_top, Real.volume_Icc]
  · have h0 : 0 ≤ z.toReal := ENNReal.toReal_nonneg
    have heq : {x : ℝ | ENNReal.ofReal x < z} ∩ Icc 0 a = Iio z.toReal ∩ Icc 0 a := by
      apply Set.ext
      intro x
      change (ENNReal.ofReal x < z ∧ x ∈ Icc 0 a) ↔ (x < z.toReal ∧ x ∈ Icc 0 a)
      refine and_congr_left fun hx => ?_
      rw [← ENNReal.ofReal_toReal hz, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1,
        ENNReal.toReal_ofReal h0]
    have hae : (Iio z.toReal ∩ Icc 0 a : Set ℝ) =ᵐ[volume] Iic z.toReal ∩ Icc 0 a := by
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) z.toReal] with x hx
      change (x < z.toReal ∧ x ∈ Icc 0 a) ↔ (x ≤ z.toReal ∧ x ∈ Icc 0 a)
      exact and_congr_left fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h hx⟩
    rw [heq, measure_congr hae, volume_Iic_inter_Icc0, ENNReal.ofReal_min, ENNReal.ofReal_toReal hz]

noncomputable def rearrangePrimitive (f : X → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Icc 0 x, ENNReal.ofReal (decreasingRank μ f y)

theorem rearrangePrimitive_layercake {f : X → ℝ} (hm : Measurable f) {H : ℝ}
    (hH0 : 0 ≤ H) (hH : ∀ x, f x ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    rearrangePrimitive μ f x =
      ∫⁻ t in Ioi (0 : ℝ), min (ENNReal.ofReal x) (strictDist μ f t) := by
  let g := decreasingRank μ f
  have hg : Measurable g := (decreasingRank_antitone μ hH0 hH).measurable
  unfold rearrangePrimitive
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ (decreasingRank_nonneg μ hH0 hH)) hg.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have he : {y : ℝ | t < decreasingRank μ f y} = {y : ℝ | ENNReal.ofReal y < strictDist μ f t} :=
    Set.ext fun y => decreasingRank_gt_iff μ hm hH0 hH y ht.le
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hg), he, volume_ofReal_rank_cutoff hx]

/-- Sharp Hardy–Littlewood rearrangement bound for an arbitrary measurable
set of given finite measure, using literal strict distributions. -/
theorem setLIntegral_le_rearrangePrimitive {f : X → ℝ} (hm : Measurable f)
    (hn : ∀ y, 0 ≤ f y) {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ y, f y ≤ H)
    {A : Set X} (_hA : MeasurableSet A) (hAfin : μ A ≠ ∞) :
    (∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) ≤ rearrangePrimitive μ f (μ A).toReal := by
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hn) hm.aemeasurable,
    rearrangePrimitive_layercake μ hm hH0 hH ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hAfin]
  apply lintegral_mono
  intro t
  change (μ.restrict A) {y | t < f y} ≤ min (μ A) (strictDist μ f t)
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hm)]
  exact le_min (measure_mono inter_subset_right) (measure_mono inter_subset_left)

#print axioms rearrangePrimitive_layercake
#print axioms setLIntegral_le_rearrangePrimitive

theorem lintegral_Ioi_translate (G : ℝ → ℝ≥0∞) (s : ℝ) :
    (∫⁻ t in Ioi s, G t) = ∫⁻ t in Ioi (0 : ℝ), G (s+t) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_right_eq_self _ s,
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (show t+s ∈ Ioi s by change s < t+s; linarith),
      Set.indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht), add_comm t s]
  · rw [Set.indicator_of_notMem (show t+s ∉ Ioi s by intro hh; exact ht (by
        change s < t+s at hh; linarith)),
      Set.indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht)]

theorem positivePart_layercake {f : X → ℝ} (hm : Measurable f) (s : ℝ) :
    (∫⁻ y, ENNReal.ofReal (max (f y-s) 0) ∂μ) = ∫⁻ t in Ioi s, strictDist μ f t := by
  let F : X → ℝ := fun y => max (f y-s) 0
  have hf : Measurable F := (hm.sub measurable_const).max measurable_const
  change (∫⁻ y, ENNReal.ofReal (F y) ∂μ) = _
  have hF0 : 0 ≤ᵐ[μ] F := ae_of_all _ fun _ => le_max_right _ _
  rw [lintegral_eq_lintegral_meas_lt _ hF0 hf.aemeasurable, lintegral_Ioi_translate (strictDist μ f) s]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  apply congrArg μ
  apply Set.ext
  intro y
  change (t < max (f y-s) 0) ↔ (s+t < f y)
  rw [lt_max_iff, or_iff_left (not_lt_of_ge ht0.le)]
  constructor <;> intro h <;> linarith

/-- Exact identity F(b) = s b + ∫ (f-s)_+, where b is the measure
of the strict input superlevel. No regularity of the distribution is assumed. -/
theorem rearrangePrimitive_at_input_halo {f : X → ℝ} (hm : Measurable f) {H : ℝ}
    (hH0 : 0 ≤ H) (hH : ∀ x, f x ≤ H) {s : ℝ} (hs : 0 < s)
    (hfin : strictDist μ f s ≠ ∞) :
    rearrangePrimitive μ f (strictDist μ f s).toReal =
      ENNReal.ofReal s * strictDist μ f s + ∫⁻ y, ENNReal.ofReal (max (f y-s) 0) ∂μ := by
  let b := strictDist μ f s
  rw [rearrangePrimitive_layercake μ hm hH0 hH ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
    positivePart_layercake μ hm s]
  change (∫⁻ t in Ioi (0:ℝ), min b (strictDist μ f t)) =
    ENNReal.ofReal s * b + ∫⁻ t in Ioi s, strictDist μ f t
  have hu : Ioc (0:ℝ) s ∪ Ioi s = Ioi 0 := by
    apply Set.ext
    intro t
    change ((0 < t ∧ t ≤ s) ∨ s < t) ↔ 0 < t
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hs.trans h
    · intro h
      by_cases h' : t ≤ s
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr (lt_of_not_ge h')
  have hd : Disjoint (Ioc (0:ℝ) s) (Ioi s) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂
  rw [← hu, lintegral_union measurableSet_Ioi hd]
  congr 1
  · calc
      _ = ∫⁻ _ in Ioc (0 : ℝ) s, b := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro t ht
        exact min_eq_left (strictDist_antitone μ f ht.2)
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact min_eq_right (strictDist_antitone μ f ht.le)

#print axioms rearrangePrimitive_at_input_halo

end Rearrangement
end StrongMaximalEndpoint

