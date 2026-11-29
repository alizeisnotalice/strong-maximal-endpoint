import StrongMaximal.IntegerGamma
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal MeasureTheory Topology

/-- Paper's polynomially weighted exponential integral. -/
noncomputable def gammaWeightIntegral (k : ℕ) (b : ℝ) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), (ENNReal.ofReal (Real.exp (-t) * (1+t/b)^k)) * g t

theorem gamma_shift_profile (k : ℕ) {b : ℝ} (hb : 0 < b) (g : ℝ → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ s in Ici b, g (s-b) ∂gammaMeasure ((k : ℝ)+1) 1) =
      ENNReal.ofReal (b^k * Real.exp (-b) / (k.factorial : ℝ)) * gammaWeightIntegral k b g := by
  have hd : gammaPDF ((k : ℝ)+1) 1 = intGammaDensity k :=
    funext fun t => (intGammaDensity_eq k t).symm
  change (∫⁻ s in Ici b, g (s-b) ∂volume.withDensity (gammaPDF ((k : ℝ)+1) 1)) = _
  have hmd : Measurable (gammaPDF ((k : ℝ)+1) 1) := by
    unfold gammaPDF
    exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  have hmm : Measurable (fun s => g (s-b)) := hg.comp (measurable_id.sub_const b)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmd hmm measurableSet_Ici]
  rw [← lintegral_indicator measurableSet_Ici]
  rw [← lintegral_add_right_eq_self _ b]
  have heq (t : ℝ) :
      (Ici b).indicator (fun s => gammaPDF ((k : ℝ)+1) 1 s * g (s-b)) (t+b) =
        (Ici 0).indicator (fun t => ENNReal.ofReal (b^k * Real.exp (-b) / (k.factorial : ℝ)) *
          (ENNReal.ofReal (Real.exp (-t) * (1+t/b)^k) * g t)) t := by
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem (show t+b ∈ Ici b by exact le_add_of_nonneg_left ht),
        Set.indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht), hd, intGammaDensity,
        ite_eq_left (show 0 ≤ t+b by linarith), add_sub_cancel_right, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ b^k * Real.exp (-b) / (k.factorial : ℝ))]
      congr 2
      rw [show -(t+b) = -b + -t by ring, Real.exp_add,
        show t+b = b*(1+t/b) by field_simp [hb.ne']; ring, mul_pow]
      ring
    · rw [Set.indicator_of_notMem (show t+b ∉ Ici b by intro hh; exact ht ((le_add_iff_nonneg_left b).mp hh)),
        Set.indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht)]
  change (∫⁻ t : ℝ, (Ici b).indicator
    (fun s => gammaPDF ((k : ℝ)+1) 1 s * g (s-b)) (t+b)) = _
  rw [lintegral_congr (μ := (volume : Measure ℝ)) heq]
  rw [lintegral_indicator measurableSet_Ici, gammaWeightIntegral, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

#print axioms gamma_shift_profile

theorem cube_volume {n : ℕ} : volume (receiverCube n) = (2 : ℝ≥0∞)^n := by
  rw [receiverCube, ← pi_univ_Icc, volume_pi_pi]
  norm_num [Real.volume_Icc]

theorem cube_integrate_height (k : ℕ) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x in receiverCube (k+1), G (receiverHeight x)) =
      volume (receiverCube (k+1)) * ∫⁻ t, G t ∂gammaMeasure ((k : ℝ)+1) 1 := by
  rw [← cube_height_gamma, lintegral_map hG measurable_receiverHeight, cubeUniform,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel]
  · simp
  · rw [cube_volume]
    positivity
  · rw [cube_volume]
    exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top

theorem cube_tail_measure_eq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    volume {x : Fin (k+1) → ℝ | (∀ i, |x i| ≤ 1) ∧ b ≤ receiverHeight x} =
      volume (receiverCube (k+1)) *
        (ENNReal.ofReal (b^k * Real.exp (-b) / (k.factorial : ℝ)) *
          gammaWeightIntegral k b (fun _ => 1)) := by
  have htail : MeasurableSet {x : Fin (k+1) → ℝ | b ≤ receiverHeight x} :=
    measurableSet_Ici.preimage measurable_receiverHeight
  have hpre : {x : Fin (k+1) → ℝ | (∀ i, |x i| ≤ 1) ∧ b ≤ receiverHeight x} =
      {x | b ≤ receiverHeight x} ∩ receiverCube (k+1) := by
    apply Set.ext
    intro x
    change ((∀ i, |x i| ≤ 1) ∧ b ≤ receiverHeight x) ↔
      (b ≤ receiverHeight x ∧ x ∈ receiverCube (k+1))
    rw [and_comm]
    refine and_congr_right fun _ => ?_
    simp only [receiverCube, mem_Icc, Pi.le_def, abs_le, forall_and]
  rw [hpre, ← Measure.restrict_apply htail, ← lintegral_indicator_one htail]
  have hG : Measurable ((Ici b).indicator (fun _ : ℝ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Ici
  change (∫⁻ x in receiverCube (k+1),
    ({x : Fin (k+1) → ℝ | b ≤ receiverHeight x} : Set _).indicator (fun _ => 1) x) = _
  rw [show (fun x : Fin (k+1) → ℝ =>
    ({x : Fin (k+1) → ℝ | b ≤ receiverHeight x} : Set _).indicator (fun _ => (1 : ℝ≥0∞)) x) =
    (fun x => (Ici b).indicator (fun _ => (1 : ℝ≥0∞)) (receiverHeight x)) by rfl]
  rw [cube_integrate_height k _ hG, lintegral_indicator measurableSet_Ici,
    gamma_shift_profile k hb (fun _ => 1) measurable_const]

noncomputable def profileModular (n : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Phi n |h t|)

theorem modular_eq_weightIntegral (k : ℕ) {b : ℝ} (hb : 0 < b)
    (h : ℝ → ℝ) (hh : Measurable h) :
    (∫⁻ x : Fin (k+1) → ℝ, ENNReal.ofReal (Phi (k+1) |receiverInput h b x|)) =
      volume (receiverCube (k+1)) *
        (ENNReal.ofReal (b^k * Real.exp (-b) / (k.factorial : ℝ)) *
          gammaWeightIntegral k b (profileModular (k+1) h)) := by
  have hp : Measurable (profileModular (k+1) h) := by
    unfold profileModular Phi logPos
    fun_prop
  have hG : Measurable ((Ici b).indicator (fun t => profileModular (k+1) h (t-b))) :=
    (hp.comp (measurable_id.sub_const b)).indicator measurableSet_Ici
  have hc : MeasurableSet (receiverCube (k+1)) := isClosed_Icc.measurableSet
  calc
    _ = (∫⁻ x in receiverCube (k+1), (Ici b).indicator
        (fun t => profileModular (k+1) h (t-b)) (receiverHeight x)) := by
      rw [← lintegral_indicator hc]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ receiverCube (k+1)
      · rw [Set.indicator_of_mem hx]
        by_cases ht : b ≤ receiverHeight x
        · rw [Set.indicator_of_mem (show receiverHeight x ∈ Ici b from ht)]
          exact congrArg (fun z => ENNReal.ofReal (Phi (k+1) |z|))
            (ite_eq_left ⟨hx, ht⟩)
        · rw [Set.indicator_of_notMem (show receiverHeight x ∉ Ici b from ht)]
          simp [receiverInput, ht, Phi_zero]
      · rw [Set.indicator_of_notMem hx]
        have hx' : x ∉ Icc (fun _ : Fin (k+1) => (-1 : ℝ)) (fun _ => 1) := hx
        simp [receiverInput, hx', Phi_zero]
    _ = _ := by
      rw [cube_integrate_height k _ hG, lintegral_indicator measurableSet_Ici,
        gamma_shift_profile k hb _ hp]

#print axioms cube_integrate_height
#print axioms cube_tail_measure_eq
#print axioms modular_eq_weightIntegral

noncomputable def expBudget (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * g t

theorem gammaWeight_one_finite (k : ℕ) : gammaWeightIntegral k 1 (fun _ => 1) ≠ ∞ := by
  have : IsProbabilityMeasure (gammaMeasure ((k : ℝ)+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have h := gamma_shift_profile k (b := 1) zero_lt_one (fun _ => 1) measurable_const
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  have hc : ENNReal.ofReal ((1 : ℝ)^k * Real.exp (-1) / (k.factorial : ℝ)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  intro he
  rw [he, ENNReal.mul_top hc] at h
  exact measure_ne_top _ _ h

theorem tendsto_gammaWeightIntegral (k : ℕ) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hbound : ∀ t ≥ 0, g t ≤ c) :
    Tendsto (fun b : ℝ => gammaWeightIntegral k b g) atTop (𝓝 (expBudget g)) := by
  change Tendsto (fun b : ℝ => ∫⁻ t in Ici (0 : ℝ),
    ENNReal.ofReal (Real.exp (-t) * (1+t/b)^k) * g t) atTop (𝓝 (expBudget g))
  unfold expBudget
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun t => c * ENNReal.ofReal (Real.exp (-t) * (1+t)^k))
    (Eventually.of_forall fun b => by fun_prop) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := ht
    rw [mul_comm c]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hbound t ht0)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hb0 : 0 < b := by linarith
    have hmass : (0 : ℝ) ≤ 1+t/b := by positivity
    have hd : t/b ≤ t := (div_le_iff₀ hb0).2 (by nlinarith)
    have hle : 1+t/b ≤ 1+t := by linarith
    exact pow_le_pow_left₀ hmass hle k
  · rw [lintegral_const_mul' _ _ hc]
    apply ENNReal.mul_ne_top hc
    simpa [gammaWeightIntegral] using gammaWeight_one_finite k
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with t ht
    have hi : Tendsto (fun b : ℝ => t/b) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul t
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hbase := ((hconst.add hi).pow k).const_mul (Real.exp (-t))
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hbase
    have hh : Tendsto (fun b : ℝ => ENNReal.ofReal (Real.exp (-t) * (1+t/b)^k))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-t)))) := by simpa [Function.comp_def] using h
    exact ENNReal.Tendsto.mul hh
      (Or.inr (ne_of_lt ((hbound _ ht).trans_lt (lt_top_iff_ne_top.mpr hc))))
      tendsto_const_nhds (Or.inr ENNReal.ofReal_ne_top)

#print axioms tendsto_gammaWeightIntegral

theorem profileModular_measurable (n : ℕ) {h : ℝ → ℝ} (hm : Measurable h) :
    Measurable (profileModular n h) := by
  unfold profileModular
  exact ENNReal.measurable_ofReal.comp ((measurable_Phi n).comp (by fun_prop : Measurable fun t => |h t|))

theorem expBudget_one : expBudget (fun _ => 1) = 1 := by
  have hd : gammaPDF 1 1 = intGammaDensity 0 := by
    funext x
    simpa using (intGammaDensity_eq 0 x).symm
  have h := exp_one_Ici 0
  change volume.withDensity (gammaPDF 1 1) (Ici 0) = _ at h
  rw [withDensity_apply _ measurableSet_Ici, hd] at h
  unfold expBudget
  simp only [mul_one]
  rw [← (show ENNReal.ofReal (Real.exp (-(max 0 0))) = 1 by simp), ← h]
  apply setLIntegral_congr_fun measurableSet_Ici
  intro t ht
  simp [intGammaDensity, show 0 ≤ t from ht]

theorem expBudget_le_cap {g : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hcap : ∀ t ≥ 0, g t ≤ c) : expBudget g ≤ c := by
  calc
    _ ≤ ∫⁻ t in Ici (0 : ℝ), c * ENNReal.ofReal (Real.exp (-t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with t ht
      rw [mul_comm c]
      exact mul_le_mul' le_rfl (hcap _ ht)
    _ = _ := by
      have h := expBudget_one
      simp only [expBudget, mul_one] at h
      rw [lintegral_const_mul' _ _ hc, h, mul_one]

theorem expBudget_positive {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {s : ℝ} (hs : 0 ≤ s) (hpos : ∀ t ≥ s, 0 < g t) : 0 < expBudget g := by
  unfold expBudget
  rw [lintegral_pos_iff_support (by fun_prop)]
  have hset : Icc s (s+1) ⊆ Function.support (fun t => ENNReal.ofReal (Real.exp (-t)) * g t) := by
    intro t ht
    exact ne_of_gt (ENNReal.mul_pos (by simp [ENNReal.ofReal_eq_zero, (Real.exp_pos _).not_ge]) (ne_of_gt (hpos _ ht.1)))
  refine lt_of_lt_of_le ?_ (measure_mono hset)
  rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr
    (show Icc s (s+1) ⊆ Ici 0 from fun t ht => hs.trans ht.1), Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (by linarith)

theorem gammaWeight_le_cap {k : ℕ} {b : ℝ} (hb : 1 ≤ b) {g : ℝ → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hcap : ∀ t ≥ 0, g t ≤ c) :
    gammaWeightIntegral k b g ≤ c * gammaWeightIntegral k 1 (fun _ => 1) := by
  unfold gammaWeightIntegral
  simp only [div_one, mul_one]
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := ht
  have hb0 : 0 < b := by linarith
  have hmass : (0 : ℝ) ≤ 1+t/b := by positivity
  have hd : t/b ≤ t := (div_le_iff₀ hb0).2 (by nlinarith)
  have hle : 1+t/b ≤ 1+t := by linarith
  rw [mul_comm c]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmass hle k) (Real.exp_pos _).le)) (hcap _ ht)

theorem expBudget_le_gammaWeight {k : ℕ} {b : ℝ} (hb : 0 < b)
    (g : ℝ → ℝ≥0∞) : expBudget g ≤ gammaWeightIntegral k b g := by
  unfold expBudget gammaWeightIntegral
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := ht
  have hp : (1 : ℝ) ≤ (1+t/b)^k := one_le_pow₀ (by linarith [div_nonneg ht0 hb.le])
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (by simpa using mul_le_mul_of_nonneg_left hp (Real.exp_pos (-t)).le)) le_rfl

#print axioms expBudget_one
#print axioms expBudget_positive

end StrongMaximalEndpoint

