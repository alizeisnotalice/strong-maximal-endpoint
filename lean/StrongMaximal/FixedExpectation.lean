import StrongMaximal.IncrementLaw
import StrongMaximal.ReceiverInput

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

noncomputable def fixedExpectation {n : ℕ} (a : Fin n → ℝ) (h : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (h (∑ i, z i)) ∂Measure.pi (fun i => incrementLaw (a i))

/-- Any measurable profile has exactly the same expectation in the model
and when sampled on the single actual Euclidean witness rectangle. -/
theorem receiver_average_eq_fixedExpectation {n : ℕ} (x a : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (ha : ∀ i, 0 ≤ a i) (h : ℝ → ℝ) (hm : Measurable h) :
    let r := fun i => Real.exp (-a i)
    let R := receiverRect x r hx (fun i => (Real.exp_pos (-a i)).le)
    (∫⁻ y in R.carrier, ENNReal.ofReal (h (receiverLogIncr x y))) /
      ENNReal.ofReal R.volume = fixedExpectation a h := by
  dsimp only
  let r := fun i => Real.exp (-a i)
  let R := receiverRect x r hx (fun i => (Real.exp_pos (-a i)).le)
  let F : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => rankIncrement (x i) (y i)
  let H : (Fin n → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (h (∑ i, z i))
  have hmH : Measurable H := by unfold H; fun_prop
  have hmF : Measurable F := measurable_pi_iff.mpr fun i =>
    (measurable_rankIncrement (x i)).comp (measurable_pi_apply i)
  have hvol : volume R.carrier = ENNReal.ofReal R.volume := by
    rw [Rect.carrier, ← pi_univ_Icc, volume_pi_pi, Rect.volume, ENNReal.ofReal_prod_of_nonneg]
    · simp [Real.volume_Icc]
    · intro i _
      exact sub_nonneg.mpr (R.lt i).le
  change _ = ∫⁻ z, H z ∂Measure.pi (fun i => incrementLaw (a i))
  rw [← receiver_joint_incrementLaw x a hx ha, lintegral_map hmH hmF, lintegral_smul_measure,
    smul_eq_mul, hvol, mul_comm, ← div_eq_mul_inv]
  congr 2 with y
  unfold H F receiverLogIncr rankIncrement
  rw [Finset.sum_neg_distrib]

/-- Actual lower comparison, now with the strict expectation premise in
the manuscript's independent fixed-action model, not an assumed
rectangular average. -/
theorem receiver_model_ratio_le_endpoint {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (h : ℝ → ℝ) (hm : Monotone h)
    (hpos : ∀ t ≥ 0, 0 ≤ h t) (b : ℝ)
    (hadm : Admissible n (receiverInput h b))
    (hsuccess : 1 < fixedExpectation a h) :
    volume {x : Fin n → ℝ | (∀ i, |x i| ≤ 1) ∧ b ≤ receiverHeight x} /
      (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Phi n |(receiverInput h b) x|)) ≤ endpointConst n := by
  refine receiverHeight_ratio_le_endpoint (fun i => Real.exp (-a i))
    (fun i => (Real.exp_pos _).le) (fun i => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha i)))
    h hm hpos b hadm ?_
  intro x hx _ _
  dsimp only
  rw [receiver_average_eq_fixedExpectation x a hx ha h hm.measurable]
  exact hsuccess

#print axioms receiver_average_eq_fixedExpectation
#print axioms receiver_model_ratio_le_endpoint
end StrongMaximalEndpoint

