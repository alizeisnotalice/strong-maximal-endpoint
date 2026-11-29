import StrongMaximal.ActualRankDomination

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

def boxedSuperlevels {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ s > 0, ∃ L > 0, ∀ x, s < f x → ∀ j, |x j| ≤ L

noncomputable def realDirection {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ := (directionMax i (fun y => ENNReal.ofReal (f y)) x).toReal

theorem measurable_realDirection {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hm : Measurable f) : Measurable (realDirection i f) :=
  (measurable_directionMax i (ENNReal.measurable_ofReal.comp hm)).ennreal_toReal

theorem realDirection_nonneg {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ realDirection i f x := ENNReal.toReal_nonneg

theorem realDirection_le_cap {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ} {H : ℝ}
    (hH0 : 0 ≤ H) (hcap : ∀ x, f x ≤ H) (x : Fin n → ℝ) : realDirection i f x ≤ H := by
  unfold realDirection
  have h := directionMax_le_cap i (fun y => ENNReal.ofReal_le_ofReal (hcap y)) x
  exact (ENNReal.le_ofReal_iff_toReal_le (ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top)) hH0).mp h

theorem ofReal_realDirection {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ} {H : ℝ}
    (hcap : ∀ x, f x ≤ H) (x : Fin n → ℝ) :
    ENNReal.ofReal (realDirection i f x) = directionMax i (fun y => ENNReal.ofReal (f y)) x := by
  unfold realDirection
  exact ENNReal.ofReal_toReal (ne_of_lt ((directionMax_le_cap i
    (fun y => ENNReal.ofReal_le_ofReal (hcap y)) x).trans_lt ENNReal.ofReal_lt_top))

theorem realDirection_preserves_unused_support {n : ℕ} (i j : Fin n) (hji : j ≠ i)
    {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hsp : ∀ x, |x j| > L → f x = 0)
    (x : Fin n → ℝ) (hx : |x j| > L) : realDirection i f x = 0 := by
  unfold realDirection directionMax coordinateAverage
  have he : ∀ t, f (Function.update x i t) = 0 := fun t => hsp _
    (by simpa [Function.update_of_ne hji] using hx)
  simp [he]

theorem bounded_fibre_integrable {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) {H L : ℝ} (hc : ∀ x, f x ≤ H)
    (hsp : ∀ x, |x i| > L → f x = 0) (x : Fin n → ℝ) :
    Integrable (fun t => f (Function.update x i t)) := by
  let g := fun t => f (Function.update x i t)
  have hg : Measurable g := hm.comp (measurable_update x (a := i))
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-L) L)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  have hi : IntegrableOn g (Icc (-L) L) := by
    apply Integrable.of_bound hg.aestronglyMeasurable H
    exact ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hn _)]; exact hc _
  refine hi.integrable_of_forall_notMem_eq_zero ?_
  intro t ht
  apply hsp
  rw [Function.update_self]
  exact lt_of_not_ge (fun h => ht (abs_le.mp h))

theorem boxedSuperlevels.measure_finite {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hb : boxedSuperlevels f) (s : ℝ) (hs : 0 < s) : strictDist volume f s ≠ ∞ := by
  obtain ⟨L,hL,hbox⟩ := hb s hs
  have hsub : {x | s < f x} ⊆ Icc (fun _ : Fin n => -L) (fun _ => L) := by
    intro x hx
    exact ⟨fun j => (abs_le.mp (hbox x hx j)).1,fun j => (abs_le.mp (hbox x hx j)).2⟩
  exact ne_of_lt ((measure_mono hsub).trans_lt measure_Icc_lt_top)

/-- Finiteness of all positive superlevels propagates through the actual
directional operator. Low inputs contribute at most s/2; the high input
contribution is supported in a bounded coordinate box and forces the
observing interval itself to have bounded length. -/
theorem realDirection_boxedSuperlevels {n : ℕ} (i : Fin n)
    {f : (Fin n → ℝ) → ℝ} (hm : Measurable f) (hn : ∀ y, 0 ≤ f y)
    {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ y, f y ≤ H) (hb : boxedSuperlevels f)
    (hfi : ∀ x, Integrable (fun t => f (Function.update x i t))) :
    boxedSuperlevels (realDirection i f) := by
  intro s hs
  obtain ⟨L,hL,hbox⟩ := hb (s/2) (by linarith)
  let R := L + 4*H*L/s
  have hRL : L ≤ R := by
    dsimp [R]
    linarith [div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hH0) hL.le) hs.le]
  refine ⟨R,hL.trans_le hRL,?_⟩
  intro x hx
  have hx' : ENNReal.ofReal s < directionMax i (fun y => ENNReal.ofReal (f y)) x := by
    rw [← ofReal_realDirection i hH x, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le]
    exact hx
  obtain ⟨a,b,hax,hxb,hcut⟩ :=
    (directional_superlevel_iff_lineHalo f i x (hfi x) hn hs).mp hx'
  let g := fun t => f (Function.update x i t)
  have hg : Measurable g := hm.comp (measurable_update x (a := i))
  have hcap (t : ℝ) : g t ≤ s/2 + (Icc (-L) L).indicator (fun _ => H) t := by
    by_cases ht : t ∈ Icc (-L) L
    · rw [Set.indicator_of_mem ht]
      exact (hH _).trans (by linarith)
    · rw [Set.indicator_of_notMem ht, add_zero]
      apply le_of_not_gt
      intro hh
      apply ht
      exact abs_le.mp (by simpa using hbox _ hh i)
  have hif : Integrable ((Icc (-L) L).indicator (fun _ : ℝ => H)) :=
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hfi2 : IntegrableOn (fun t : ℝ => s/2 + (Icc (-L) L).indicator (fun _ => H) t) (Icc a b) :=
    (integrableOn_const (by simp [Real.volume_Icc])).add hif.integrableOn
  have hbound : (∫ t in Icc a b, g t) ≤ s/2*(b-a) + H*(2*L) := by
    have hc := integral_mono_ae (hfi x).integrableOn hfi2 (ae_of_all _ hcap)
    rw [integral_add (integrableOn_const (by simp [Real.volume_Icc])) hif.integrableOn,
      integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hax.trans hxb)), smul_eq_mul, mul_comm (b-a)] at hc
    apply hc.trans
    apply add_le_add_right
    have hh := setIntegral_le_integral (s := Icc a b) hif
      (ae_of_all _ fun t => Set.indicator_nonneg (fun _ _ => hH0) _)
    refine hh.trans_eq ?_
    rw [integral_indicator measurableSet_Icc, integral_const, measureReal_def,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ L- -L),
      smul_eq_mul]
    ring
  have hlen : b-a < 4*H*L/s := (lt_div_iff₀ hs).mpr (by
    change s*(b-a) < ∫ t in Icc a b, g t at hcut
    nlinarith)
  have he : ∃ y ∈ Icc a b, s/2 < g y := by
    by_contra! he
    have hle : (∫ t in Icc a b, g t) ≤ s/2*(b-a) := by
      have hic : IntegrableOn (fun _ : ℝ => s/2) (Icc a b) :=
        integrableOn_const (by simp [Real.volume_Icc])
      refine (integral_mono_ae (hfi x).integrableOn hic ?_).trans ?_
      · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
        exact he t ht
      · rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (hax.trans hxb)), smul_eq_mul, mul_comm]
    change s*(b-a) < ∫ t in Icc a b, g t at hcut
    nlinarith [sub_nonneg.mpr (hax.trans hxb)]
  obtain ⟨y,hy,hys⟩ := he
  intro j
  by_cases hji : j = i
  · subst j
    have hyL : |y| ≤ L := by simpa using hbox _ hys i
    exact abs_le.mpr ⟨by dsimp [R]; linarith [hy.2,(abs_le.mp hyL).1],
      by dsimp [R]; linarith [hy.1,(abs_le.mp hyL).2]⟩
  · exact (by simpa [Function.update_of_ne hji] using hbox _ hys j : |x j| ≤ L).trans hRL

#print axioms bounded_fibre_integrable
#print axioms realDirection_boxedSuperlevels
end StrongMaximalEndpoint

