import StrongMaximal.ChangedActionR36SignedMainJet

namespace StrongMaximalEndpoint

noncomputable def R36_exponential_spatial_shift (g : ℝ → ℝ) (C θ r x : ℝ) : ℝ :=
  C*Real.exp (-θ*(x-r))*g (x-r)

theorem R36_exponential_spatial_shift_first (g : ℝ→ℝ) (C θ r x dg : ℝ)
    (hg : HasDerivAt g dg (x-r)) :
    HasDerivAt (R36_exponential_spatial_shift g C θ r)
      (C*Real.exp (-θ*(x-r))*(dg-θ*g (x-r))) x := by
  have h := ((hasDerivAt_id x).sub_const r).const_mul (-θ)
  have A := h.exp.const_mul C
  have D := hg.comp_sub_const x r
  have H := A.mul D
  convert H using 1
  · rfl
  · simp only [id_eq,mul_one]
    ring

theorem R36_exponential_spatial_shift_second (g : ℝ→ℝ) (C θ r x ddg : ℝ)
    (hg : Differentiable ℝ g) (h₂ : HasDerivAt (deriv g) ddg (x-r)) :
    HasDerivAt (deriv (R36_exponential_spatial_shift g C θ r))
      (C*Real.exp (-θ*(x-r))*(ddg-2*θ*deriv g (x-r)+θ^2*g (x-r))) x := by
  have e : deriv (R36_exponential_spatial_shift g C θ r)=
      fun y => C*Real.exp (-θ*(y-r))*(deriv g (y-r)-θ*g (y-r)) :=
    funext fun y => (R36_exponential_spatial_shift_first g C θ r y _ (hg (y-r)).hasDerivAt).deriv
  rw [e]
  have h := ((hasDerivAt_id x).sub_const r).const_mul (-θ)
  have A := h.exp.const_mul C
  have D := (h₂.comp_sub_const x r).sub (((hg (x-r)).hasDerivAt.comp_sub_const x r).const_mul θ)
  have H := A.mul D
  convert H using 1
  · rfl
  · simp only [id_eq,mul_one,Pi.sub_apply]
    ring

#print axioms R36_exponential_spatial_shift_second
end StrongMaximalEndpoint
