import StrongMaximal.RankOperator
import Mathlib.MeasureTheory.Integral.Marginal

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable def coordinateAverage {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞)
    (i : Fin n) (a b : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Icc a b, f (Function.update x i t)) / ENNReal.ofReal (b-a)

/-- Directional maximal operator defined by a countable supremum on
intervals with rational endpoints. The comparison below proves that
all intervals give no larger value, including at their endpoints. -/
noncomputable def directionMax {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ≥0∞)
    (x : Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ (q : ℚ × ℚ), if q.1 < q.2 ∧ (q.1 : ℝ) ≤ x i ∧ x i ≤ (q.2 : ℝ)
    then coordinateAverage f i q.1 q.2 x else 0

theorem measurable_coordinateAverage {n : ℕ} {f : (Fin n → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (i : Fin n) (a b : ℝ) : Measurable (coordinateAverage f i a b) := by
  unfold coordinateAverage
  have hm : Measurable (Function.uncurry (fun (x : Fin n → ℝ) (t : ℝ) =>
      f (Function.update x i t))) := hf.comp (measurable_update' (a := i))
  exact (Measurable.lintegral_prod_right
    (ν := (volume : Measure ℝ).restrict (Icc a b)) hm).div_const _

theorem measurable_directionMax {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (directionMax i f) := by
  unfold directionMax
  apply Measurable.iSup
  intro q
  apply Measurable.ite _ (measurable_coordinateAverage hf i q.1 q.2) measurable_const
  exact (MeasurableSet.const (q.1 < q.2)).inter
    ((measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (measurable_pi_apply i) measurable_const))

theorem directionMax_mono {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ≥0∞}
    (hle : f ≤ g) : directionMax i f ≤ directionMax i g := by
  intro x
  unfold directionMax
  apply iSup_mono
  intro q
  split_ifs
  · exact ENNReal.div_le_div_right (lintegral_mono fun _ => hle _) _
  · exact le_rfl

set_option maxHeartbeats 250000 in
theorem coordinateAverage_le_directionMax {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞)
    (i : Fin n) {a b : ℝ} (hab : a < b) {x : Fin n → ℝ} (hx : x i ∈ Icc a b) :
    coordinateAverage f i a b x ≤ directionMax i f x := by
  let A := ∫⁻ t in Icc a b, f (Function.update x i t)
  have hd : Tendsto (fun δ : ℝ => ENNReal.ofReal (b-a+δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (b-a))) := by
    have hg : Continuous (fun δ : ℝ => ENNReal.ofReal (b-a+δ)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
    have hh : ContinuousWithinAt (fun δ : ℝ => ENNReal.ofReal (b-a+δ)) (Ioi 0) 0 :=
      hg.continuousWithinAt
    simpa only [ContinuousWithinAt, add_zero] using hh
  have hlim := ENNReal.Tendsto.const_div (a := A) hd (Or.inl ENNReal.ofReal_ne_top)
  change A / ENNReal.ofReal (b-a) ≤ _
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  obtain ⟨p,hpa,hap⟩ := exists_rat_btwn (show a-δ/2 < a by linarith)
  obtain ⟨q,hbq,hqb⟩ := exists_rat_btwn (show b < b+δ/2 by linarith)
  have hpair : p < q ∧ (p:ℝ) ≤ x i ∧ x i ≤ (q:ℝ) :=
    ⟨by exact_mod_cast (hap.trans (hab.trans hbq)), hap.le.trans hx.1, hx.2.trans hbq.le⟩
  calc
    _ ≤ A / ENNReal.ofReal ((q : ℝ)-(p : ℝ)) :=
      ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (by linarith)) _
    _ ≤ coordinateAverage f i p q x := by
      apply ENNReal.div_le_div_right
      exact lintegral_mono_set (Icc_subset_Icc hap.le hbq.le)
    _ ≤ directionMax i f x := by
      unfold directionMax
      exact le_iSup_of_le (p,q) (by simp [hpair])

#print axioms measurable_directionMax
#print axioms coordinateAverage_le_directionMax

noncomputable def directionIterate {n : ℕ} : List (Fin n) →
    ((Fin n → ℝ) → ℝ≥0∞) → ((Fin n → ℝ) → ℝ≥0∞)
  | [], f => f
  | i::l, f => directionMax i (directionIterate l f)

theorem measurable_directionIterate {n : ℕ} (l : List (Fin n)) {f : (Fin n → ℝ) → ℝ≥0∞}
    (hf : Measurable f) : Measurable (directionIterate l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact measurable_directionMax i ih

/-- Integrating on ANY selected coordinates of the actual rectangular
witness is bounded by the corresponding direction sequence. -/
theorem rect_marginal_le_directionIterate {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (R : Rect n) {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (x : Fin n → ℝ) (hx : x ∈ R.carrier) :
    lmarginal (fun i => intervalUniform (R.lo i) (R.hi i)) l.toFinset f x ≤
      directionIterate l f x := by
  induction l generalizing x with
  | nil => simp [directionIterate]
  | cons i l ih =>
    have hi : i ∉ l := (List.nodup_cons.mp hl).1
    have hlt : l.Nodup := (List.nodup_cons.mp hl).2
    have hnot : i ∉ l.toFinset := by simpa using hi
    let ν : Fin n → Measure ℝ := fun j => intervalUniform (R.lo j) (R.hi j)
    have (j : Fin n) : IsProbabilityMeasure (ν j) := intervalUniform_probability (R.lt j)
    change lmarginal ν (i::l).toFinset f x ≤ directionMax i (directionIterate l f) x
    rw [List.toFinset_cons, lmarginal_insert f hf hnot x]
    calc
      _ ≤ ∫⁻ t, directionIterate l f (Function.update x i t) ∂ν i := by
        apply lintegral_mono_ae
        have hrestrict : ∀ᵐ t ∂ν i, t ∈ Icc (R.lo i) (R.hi i) := by
          exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
        filter_upwards [hrestrict] with t ht
        refine ih hlt (Function.update x i t) ?_
        constructor
        · intro j
          by_cases hji : j = i
          · subst j; simpa using ht.1
          · simpa [Function.update_of_ne hji] using hx.1 j
        · intro j
          by_cases hji : j = i
          · subst j; simpa using ht.2
          · simpa [Function.update_of_ne hji] using hx.2 j
      _ = coordinateAverage (directionIterate l f) i (R.lo i) (R.hi i) x := by
        dsimp [ν, intervalUniform, coordinateAverage]
        rw [lintegral_smul_measure, smul_eq_mul, Real.volume_Icc, mul_comm, ← div_eq_mul_inv]
      _ ≤ _ := coordinateAverage_le_directionMax _ i (R.lt i) ⟨hx.1 i, hx.2 i⟩

/-- Actual rectangle maximal function is pointwise bounded by successive
one-dimensional directional maximal operators (any order of all axes). -/
theorem strongMax_le_directionIterate {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (hall : l.toFinset = Finset.univ) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (x : Fin n → ℝ) :
    strongMax n f x ≤ directionIterate l (fun y => ENNReal.ofReal |f y|) x := by
  unfold strongMax
  apply iSup_le
  intro S
  let R := S.1
  let g : (Fin n → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal |f y|
  have hgm : Measurable g := by unfold g; fun_prop
  have (i : Fin n) : IsProbabilityMeasure (intervalUniform (R.lo i) (R.hi i)) :=
    intervalUniform_probability (R.lt i)
  have hvol : volume R.carrier = ENNReal.ofReal R.volume := by
    rw [Rect.carrier, ← pi_univ_Icc, volume_pi_pi, Rect.volume, ENNReal.ofReal_prod_of_nonneg]
    · simp [Real.volume_Icc]
    · intro i _
      exact sub_nonneg.mpr (R.lt i).le
  change (∫⁻ y in R.carrier, g y) / ENNReal.ofReal R.volume ≤ _
  rw [← hvol, div_eq_mul_inv, mul_comm, ← smul_eq_mul, ← lintegral_smul_measure, rectUniform_product,
    lintegral_eq_lmarginal_univ x, ← hall]
  exact rect_marginal_le_directionIterate l hl R hgm x S.2

#print axioms rect_marginal_le_directionIterate
#print axioms strongMax_le_directionIterate

end StrongMaximalEndpoint

