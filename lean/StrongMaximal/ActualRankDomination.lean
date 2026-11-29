import StrongMaximal.RankDomination

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter
open scoped ENNReal

theorem volume_input_superlevel_le_directional {n : ℕ} (i : Fin (n+1))
    {f : (Fin (n+1) → ℝ) → ℝ} (hm : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hfi : ∀ x, Integrable (fun t => f (Function.update x i t))) {s : ℝ} (hs : 0 < s) :
    strictDist volume f s ≤
      volume {y | ENNReal.ofReal s < directionMax i (fun z => ENNReal.ofReal (f z)) y} := by
  let E := transverseCoords i
  let ν := (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)
  let f' := f ∘ E.symm
  have hpE : MeasurePreserving E volume ν := transverseCoords_measurePreserving i
  have hmf' : Measurable f' := hm.comp E.symm.measurable
  have hfq (y : Fin (n+1) → ℝ) (t : ℝ) : f' ((E y).1,t) = f (Function.update y i t) := by
    dsimp [f']
    rw [← transverseCoords_update i y t]
    exact congrArg f (E.symm_apply_apply _)
  have hfi' (z : Fin n → ℝ) : Integrable (fun t => f' (z,t)) := by
    let y := E.symm (z,0)
    have hy : (E y).1 = z := by simp [y]
    have he : (fun t => f' (z,t)) = (fun t => f (Function.update y i t)) := by
      funext t
      rw [← hy,hfq]
    rw [he]
    exact hfi y
  let S := {y | ENNReal.ofReal s < directionMax i (fun z => ENNReal.ofReal (f z)) y}
  let D := transverseHalo f' s
  have hD : MeasurableSet D := measurable_transverseHalo hmf' (fun _ => hn _) hs hfi'
  have hSD : S = E ⁻¹' D := by
    apply Set.ext
    intro y
    change (ENNReal.ofReal s < directionMax i (fun z => ENNReal.ofReal (f z)) y) ↔
      (E y).2 ∈ lineStrictHalo (fun t => f' ((E y).1,t)) s
    rw [transverseCoords_snd, show (fun t => f' ((E y).1,t)) =
      (fun t => f (Function.update y i t)) from funext (hfq y)]
    exact directional_superlevel_iff_lineHalo f i y (hfi y) hn hs
  let B := {p | s < f' p}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hmf'
  have hpreB : {y | s < f y} = E ⁻¹' B := by
    apply Set.ext
    intro y
    simp only [B, f', mem_preimage, Function.comp_apply, MeasurableEquiv.symm_apply_apply, mem_ofPred_eq]
  change volume {y | s < f y} ≤ volume S
  rw [hpreB,hSD,← Measure.map_apply E.measurable hB,← Measure.map_apply E.measurable hD,hpE.map_eq]
  exact measure_input_superlevel_le_transverseHalo hmf' (.of_forall hfi') hD

theorem directionMax_le_cap {n : ℕ} (i : Fin n) {g : (Fin n → ℝ) → ℝ≥0∞}
    {c : ℝ≥0∞} (hcap : ∀ y, g y ≤ c) (x : Fin n → ℝ) :
    directionMax i g x ≤ c := by
  unfold directionMax
  refine iSup_le fun q => ?_
  split_ifs with h
  · have hlt : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast h.1
    unfold coordinateAverage
    have hm : (∫⁻ t in Icc (q.1 : ℝ) (q.2 : ℝ), g (Function.update x i t)) ≤
        (∫⁻ _t : ℝ in Icc (q.1 : ℝ) (q.2 : ℝ), c) := lintegral_mono fun _ => hcap _
    refine (ENNReal.div_le_div_right hm _).trans ?_
    rw [setLIntegral_const, Real.volume_Icc, mul_div_assoc,
      ENNReal.div_self (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt))) ENNReal.ofReal_ne_top,
      mul_one]
  · exact zero_le

/-- Actual one-step decreasing rearrangement bound. No majorization
assumption or substitute directional operator is used. The finite halo
and unused-coordinate hypotheses are the conditions discharged when
tracking the compactly supported directional iterates. -/
theorem directional_rearrangement_le_rankBellman {n : ℕ} (i : Fin (n+1))
    {f : (Fin (n+1) → ℝ) → ℝ} (hm : Measurable f) (hn : ∀ y, 0 ≤ f y)
    {H : ℝ} (hH0 : 0 ≤ H) (hcap : ∀ y, f y ≤ H)
    (hfi : ∀ x, Integrable (fun t => f (Function.update x i t)))
    {l u : ℝ} (hsp : ∀ y, y i ∉ Icc l u → f y = 0)
    (hfin : ∀ s : ℝ, 0 < s →
      volume {y | ENNReal.ofReal s < directionMax i (fun z => ENNReal.ofReal (f z)) y} ≠ ∞)
    {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (decreasingRank volume
      (fun y => (directionMax i (fun z => ENNReal.ofReal (f z)) y).toReal) x) ≤
      rankBellman (fun y => ENNReal.ofReal (decreasingRank volume f y)) x := by
  let g := fun z => ENNReal.ofReal (f z)
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp hm
  let M := directionMax i g
  have hMle (y : Fin (n+1) → ℝ) : M y ≤ ENNReal.ofReal H :=
    directionMax_le_cap i (fun z => ENNReal.ofReal_le_ofReal (hcap z)) y
  have hMfin (y : Fin (n+1) → ℝ) : M y ≠ ∞ :=
    ne_of_lt ((hMle y).trans_lt ENNReal.ofReal_lt_top)
  have hMcap (y : Fin (n+1) → ℝ) : (M y).toReal ≤ H := (ENNReal.le_ofReal_iff_toReal_le (hMfin y) hH0).mp (hMle y)
  have hMm : Measurable (fun y => (M y).toReal) := (measurable_directionMax i hgm).ennreal_toReal
  have hset (s : ℝ) (hs : 0 < s) :
      {y | s < (M y).toReal} = {y | ENNReal.ofReal s < M y} := by
    apply Set.ext
    intro y
    change (s < (M y).toReal) ↔ ENNReal.ofReal s < M y
    rw [← ENNReal.ofReal_toReal (hMfin y), ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine decreasingRank_le_rankBellman_of_halos volume hm hMm hn hH0 hcap hMcap ?_ ?_ ?_ hx
  · intro s hs
    unfold strictDist
    rw [hset s hs]
    exact hfin s hs
  · intro s hs
    unfold strictDist
    rw [hset s hs]
    exact volume_input_superlevel_le_directional i hm hn hfi hs
  · intro s hs
    unfold strictDist
    rw [hset s hs]
    exact directional_sharp_lintegral i hm hn hfi hs hsp

#print axioms volume_input_superlevel_le_directional
#print axioms directional_rearrangement_le_rankBellman
end StrongMaximalEndpoint

