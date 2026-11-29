import StrongMaximal.ReceiverBox

namespace StrongMaximalEndpoint

open Set MeasureTheory Classical
open scoped ENNReal

/-- Logarithmic receiver height on the unit cube. Null coordinate planes
are removed only in statements that use the multiplicative logarithm law. -/
noncomputable def receiverHeight {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -∑ i, Real.log |x i|

noncomputable def receiverLogIncr {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  -∑ i, Real.log (|y i| / |x i|)

/-- The actual function used for the lower comparison, extending h by zero
for negative parameters and restricting it to the unit cube. -/
noncomputable def receiverInput {n : ℕ} (h : ℝ → ℝ) (b : ℝ) (y : Fin n → ℝ) : ℝ :=
  if y ∈ Icc (fun _ => (-1 : ℝ)) (fun _ => 1) ∧ b ≤ receiverHeight y
  then h (receiverHeight y - b) else 0

theorem receiverHeight_eq_add {n : ℕ} (x y : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    receiverHeight y = receiverHeight x + receiverLogIncr x y := by
  unfold receiverHeight receiverLogIncr
  have hsum :
      (∑ i, Real.log (|y i| / |x i|)) = ∑ i, (Real.log |y i| - Real.log |x i|) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.log_div (abs_ne_zero.mpr (hy i)) (abs_ne_zero.mpr (hx i))
  rw [hsum, Finset.sum_sub_distrib]
  ring

/-- Every coordinate in the actual witness interval has smaller absolute
value than its corresponding receiver coordinate. -/
theorem receiver_abs_le {n : ℕ} (x r : Fin n → ℝ) (hx : ∀ i, x i ≠ 0)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) {y : Fin n → ℝ}
    (hy : y ∈ (receiverRect x r hx hr).carrier) (i : Fin n) :
    |y i| ≤ |x i| := by
  have hscale : |-(r i * x i)| ≤ |x i| := by
    rw [abs_neg, abs_mul, abs_of_nonneg (hr i)]
    simpa using mul_le_mul_of_nonneg_right (hr1 i) (abs_nonneg (x i))
  apply abs_le.mpr
  exact ⟨(le_min (neg_abs_le _) (abs_le.mp hscale).1).trans (hy.1 i),
    (hy.2 i).trans (max_le (le_abs_self _) (abs_le.mp hscale).2)⟩

theorem receiverLogIncr_nonneg {n : ℕ} (x r : Fin n → ℝ) (hx : ∀ i, x i ≠ 0)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) {y : Fin n → ℝ}
    (hy : y ∈ (receiverRect x r hx hr).carrier) (hynz : ∀ i, y i ≠ 0) :
    0 ≤ receiverLogIncr x y := by
  unfold receiverLogIncr
  apply neg_nonneg.mpr
  refine Finset.sum_nonpos fun i _ => ?_
  apply Real.log_nonpos (div_pos (abs_pos.mpr (hynz i)) (abs_pos.mpr (hx i))).le
  exact (div_le_one (abs_pos.mpr (hx i))).mpr (receiver_abs_le x r hx hr hr1 hy i)

/-- The actual rectangular averaging step of the lower bound, without
changing the underlying rectangle or replacing it by coordinate suprema.
The probability-law identification can be applied to the displayed
normalized integral separately. -/
theorem receiverInput_lower_comparison {n : ℕ} (x r : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hx1 : ∀ i, |x i| ≤ 1) (h : ℝ → ℝ) (hm : Monotone h)
    (hpos : ∀ t ≥ 0, 0 ≤ h t) (b : ℝ) (hb : b ≤ receiverHeight x) :
    let R := receiverRect x r hx hr
    (∫⁻ y in R.carrier, ENNReal.ofReal (h (receiverLogIncr x y))) /
      ENNReal.ofReal R.volume ≤ strongMax n (receiverInput h b) x := by
  dsimp only
  rw [receiverRect_volume]
  apply le_trans _ (receiverRect_average_le_strongMax (receiverInput h b) x r hx hr)
  apply ENNReal.div_le_div_right
  apply lintegral_mono_ae
  have hmeas : MeasurableSet (receiverRect x r hx hr).carrier := isClosed_Icc.measurableSet
  filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae (ae_receiver_nonzero (n := n))]
    with y hy hynz
  have hinc := receiverLogIncr_nonneg x r hx hr hr1 hy hynz
  have hcube := receiverRect_subset_unitCube x r hx hr hx1 hr1 hy
  have hheight := receiverHeight_eq_add x y hx hynz
  have ht : receiverLogIncr x y ≤ receiverHeight y - b := by linarith
  have hb' : b ≤ receiverHeight y := by linarith
  rw [receiverInput, ite_eq_left ⟨hcube, hb'⟩, abs_of_nonneg (hpos _ (hinc.trans ht))]
  exact ENNReal.ofReal_le_ofReal (hm ht)

/-- Once the expectation condition has been checked under the actual receiver
law, the full level-set volume comparison follows. Coordinates equal to zero
are discarded by a null-set argument, not a stronger receiver hypothesis. -/
theorem receiverHeight_volume_le_level {n : ℕ} (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (h : ℝ → ℝ) (hm : Monotone h) (hpos : ∀ t ≥ 0, 0 ≤ h t) (b : ℝ)
    (hsuccess : ∀ x : Fin n → ℝ, ∀ hx : ∀ i, x i ≠ 0,
      (∀ i, |x i| ≤ 1) → b ≤ receiverHeight x →
      let R := receiverRect x r hx hr
      1 < (∫⁻ y in R.carrier, ENNReal.ofReal (h (receiverLogIncr x y))) /
        ENNReal.ofReal R.volume) :
    volume {x : Fin n → ℝ | (∀ i, |x i| ≤ 1) ∧ b ≤ receiverHeight x} ≤
      volume {x | 1 < strongMax n (receiverInput h b) x} := by
  apply measure_mono_ae
  filter_upwards [ae_receiver_nonzero (n := n)] with x hx hmem
  exact (hsuccess x hx hmem.1 hmem.2).trans_le
    (receiverInput_lower_comparison x r hx hr hr1 hmem.1 h hm hpos b hmem.2)

theorem measurable_receiverHeight {n : ℕ} :
    Measurable (receiverHeight (n := n)) := by
  unfold receiverHeight
  fun_prop

theorem measurable_receiverInput {n : ℕ} {h : ℝ → ℝ}
    (hh : Measurable h) (b : ℝ) :
    Measurable (receiverInput (n := n) h b) := by
  unfold receiverInput
  exact Measurable.ite
    (isClosed_Icc.measurableSet.inter
      (measurableSet_le measurable_const measurable_receiverHeight))
    (hh.comp (measurable_receiverHeight.sub_const b)) measurable_const

/-- The resulting estimate for the actual endpoint coefficient. The exact
Gamma modular ratio and success of the increment model are separate from this
operator transfer. -/
theorem receiverHeight_ratio_le_endpoint {n : ℕ} (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (h : ℝ → ℝ) (hm : Monotone h) (hpos : ∀ t ≥ 0, 0 ≤ h t) (b : ℝ)
    (hadm : Admissible n (receiverInput h b))
    (hsuccess : ∀ x : Fin n → ℝ, ∀ hx : ∀ i, x i ≠ 0,
      (∀ i, |x i| ≤ 1) → b ≤ receiverHeight x →
      let R := receiverRect x r hx hr
      1 < (∫⁻ y in R.carrier, ENNReal.ofReal (h (receiverLogIncr x y))) /
        ENNReal.ofReal R.volume) :
    volume {x : Fin n → ℝ | (∀ i, |x i| ≤ 1) ∧ b ≤ receiverHeight x} /
      (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Phi n |(receiverInput h b) x|)) ≤ endpointConst n := by
  refine (ENNReal.div_le_div_right
    (receiverHeight_volume_le_level r hr hr1 h hm hpos b hsuccess) _).trans ?_
  unfold endpointConst
  exact le_iSup₂ (f := fun (g : (Fin n → ℝ) → ℝ) (_ : Admissible n g) =>
    volume {x | 1 < strongMax n g x} / ∫⁻ y, ENNReal.ofReal (Phi n |g y|))
    (receiverInput h b) hadm

#print axioms receiverHeight_ratio_le_endpoint
#print axioms measurable_receiverInput
#print axioms measurable_receiverHeight
#print axioms receiverHeight_volume_le_level
#print axioms receiverHeight_eq_add
#print axioms receiver_abs_le
#print axioms receiverLogIncr_nonneg
#print axioms receiverInput_lower_comparison

end StrongMaximalEndpoint
