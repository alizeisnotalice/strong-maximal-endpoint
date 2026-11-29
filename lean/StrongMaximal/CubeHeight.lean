import StrongMaximal.FixedExpectation

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

def receiverCube (n : ℕ) : Set (Fin n → ℝ) :=
  Icc (fun _ => -1) (fun _ => 1)

noncomputable def cubeUniform (n : ℕ) : Measure (Fin n → ℝ) :=
  (volume (receiverCube n))⁻¹ • volume.restrict (receiverCube n)

theorem incrementLaw_zero : incrementLaw 0 = expMeasure 1 := by
  have hp : 0 ≤ (1 + Real.exp (0 : ℝ))⁻¹ := by positivity
  have hq : 0 ≤ 1 - (1 + Real.exp (0 : ℝ))⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (0 : ℝ)]))
  rw [incrementLaw, show (fun e : ℝ => e + 0) = id by funext e; simp, Measure.map_id,
    ← add_smul, ← ENNReal.ofReal_add hq hp, sub_add_cancel, ENNReal.ofReal_one, one_smul]

/-- Coordinate log ranks of the uniform cube really are independent
standard exponentials. This is a measure identity, not a CDF-only statement. -/
theorem cube_log_rank_joint {n : ℕ} :
    (cubeUniform n).map (fun (y : Fin n → ℝ) i => -Real.log |y i|) =
      Measure.pi (fun _ : Fin n => expMeasure 1) := by
  have hlaw := receiver_joint_incrementLaw (fun _ : Fin n => (1 : ℝ)) (fun _ => 0)
    (fun _ => one_ne_zero) (fun _ => le_rfl)
  have hc : (receiverRect (fun _ : Fin n => (1 : ℝ)) (fun i => Real.exp (-(0 : ℝ)))
      (fun _ => one_ne_zero) (fun _ => (Real.exp_pos _).le)).carrier = receiverCube n := by
    simp [receiverRect, Rect.carrier, receiverCube]
  dsimp only at hlaw
  rw [hc] at hlaw
  simpa [cubeUniform, rankIncrement, incrementLaw_zero] using hlaw

theorem cube_height_map_sum_exp {n : ℕ} :
    (cubeUniform n).map (receiverHeight (n := n)) =
      (Measure.pi (fun _ : Fin n => expMeasure 1)).map (fun z => ∑ i, z i) := by
  rw [← cube_log_rank_joint, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp [receiverHeight, Finset.sum_neg_distrib]

#print axioms incrementLaw_zero
#print axioms cube_log_rank_joint
#print axioms cube_height_map_sum_exp

end StrongMaximalEndpoint

