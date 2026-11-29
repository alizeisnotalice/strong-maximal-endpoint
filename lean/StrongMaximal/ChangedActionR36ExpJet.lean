import StrongMaximal.ChangedActionR36ProfileIntegrability

namespace StrongMaximalEndpoint

noncomputable def R36_exponentiated (v U : ℝ→ℝ) (r : ℝ) : ℝ :=
  v r*Real.exp (U r/v r)

theorem R36_exp_jet_first (v U : ℝ→ℝ) (r dv dU : ℝ)
    (hv : v r≠0) (hv₁ : HasDerivAt v dv r) (hU₁ : HasDerivAt U dU r) :
    HasDerivAt (R36_exponentiated v U)
      (Real.exp (U r/v r)*((1-U r/v r)*dv+dU)) r := by
  have H := hv₁.mul ((hU₁.div hv₁ hv).exp)
  convert H using 1
  · rfl
  · simp only [Pi.div_apply]
    field_simp [hv]
    ring

theorem R36_exp_jet_second (v U dv dU : ℝ→ℝ) (r ddv ddU : ℝ)
    (hv : ∀ x, v x≠0) (hv₁ : ∀ x, HasDerivAt v (dv x) x)
    (hU₁ : ∀ x, HasDerivAt U (dU x) x)
    (hv₂ : HasDerivAt dv ddv r) (hU₂ : HasDerivAt dU ddU r) :
    let w := fun x => U x/v x
    HasDerivAt (deriv (R36_exponentiated v U))
      (Real.exp (w r)*((1-w r)*ddv+ddU+v r*(deriv w r)^2)) r := by
  intro w
  have hW := (hU₁ r).div (hv₁ r) (hv r)
  have hW' : HasDerivAt w (deriv w r) r := hW.deriv ▸ hW
  have hD : deriv (R36_exponentiated v U) =
      fun x => Real.exp (w x)*((1-w x)*dv x+dU x) :=
    funext fun x => (R36_exp_jet_first v U x _ _ (hv x) (hv₁ x) (hU₁ x)).deriv
  rw [hD]
  have P := (hW'.exp).mul (((hW'.const_sub 1).mul hv₂).add hU₂)
  convert P using 1
  have e : dU r=v r*deriv w r+w r*dv r := by
      have hder : deriv w r=(dU r*v r-U r*dv r)/(v r)^2 := hW.deriv
      rw [hder]
      unfold w
      field_simp [hv r]
      ring
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [e]
  ring

/-- Linear reference derivative cancellation in the actual difference,
needed for the stronger first derivative of the correction. -/
theorem R36_correction_jet_first (v U : ℝ→ℝ) (r dv dU : ℝ)
    (hv : v r≠0) (hv₁ : HasDerivAt v dv r) (hU₁ : HasDerivAt U dU r) :
    HasDerivAt (fun x => R36_exponentiated v U x-v x)
      ((Real.exp (U r/v r)*(1-U r/v r)-1)*dv+Real.exp (U r/v r)*dU) r := by
  have H := (R36_exp_jet_first v U r dv dU hv hv₁ hU₁).sub hv₁
  convert H using 1
  ring

#print axioms R36_exp_jet_first
#print axioms R36_exp_jet_second
#print axioms R36_correction_jet_first
end StrongMaximalEndpoint
