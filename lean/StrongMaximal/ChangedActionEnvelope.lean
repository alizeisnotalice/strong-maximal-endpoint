import StrongMaximal.ChangedActionDensity

namespace StrongMaximalEndpoint

/-- In the upper-bound window the exact density formula has the same
integrable exponential envelope for every action, even unbounded ones. -/
theorem tiltedActionDensityFormula_le_envelope (θ c z : ℝ)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    tiltedActionDensityFormula (1-θ) c z ≤
      if 0 ≤ z then 2*Real.exp (-(11/12)*z) else 0 := by
  unfold tiltedActionDensityFormula
  by_cases hz : 0 ≤ z
  · simp only [ite_eq_left hz]
    have hr : 0 ≤ 1-θ := by linarith
    have hF0 := actionDensityFactor_nonneg (1-θ) c hr
    have hF : actionDensityFactor (1-θ) c ≤ 1 :=
      (actionDensityFactor_le (1-θ) c hr).trans (by linarith)
    have hE : Real.exp (-(1-θ)*z) ≤ Real.exp (-(11/12)*z) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hz (show 0 ≤ 1/12-θ by linarith)]
    apply mul_le_mul _ hE (Real.exp_nonneg _) (by norm_num)
    split_ifs <;> nlinarith
  · simp only [ite_eq_right hz,le_refl]

#print axioms tiltedActionDensityFormula_le_envelope
end StrongMaximalEndpoint
