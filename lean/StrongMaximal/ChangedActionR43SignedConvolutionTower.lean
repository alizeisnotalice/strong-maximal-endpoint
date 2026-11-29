import StrongMaximal.ChangedActionR43SignedDensityJets

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- Iterate the exact fixed-tilt differentiated convolution, through any
number of supplied global spatial derivatives. -/
theorem R43_signed_left_convolution_tower (N m : ℕ) (q : ℝ) (hq : 0<q)
    (g : ℝ→ℝ) (hg : ContDiff ℝ m g) (B : ℕ→ℝ) (hB : ∀ j≤ m, 0≤B j)
    (h : ∀ j≤ m, ∀ y, |iteratedDeriv j g y|≤B j) :
    ∀ j≤ m, ∀ x,
      iteratedDeriv j (fun y => ∫ u : ℝ in Ioi 0,R43_signedLeftWeight N q u*g (y-u)) x=
        ∫ u : ℝ in Ioi 0,R43_signedLeftWeight N q u*iteratedDeriv j g (x-u) := by
  intro j
  induction j with
  | zero => intro _ x; simp only [iteratedDeriv_zero]
  | succ j ih =>
    intro hj x
    have hj₀ : j≤ m := by omega
    have hDj := hg.differentiable_iteratedDeriv j (by exact_mod_cast (show j < m by omega))
    have hGj : Continuous (iteratedDeriv j g) := hg.continuous_iteratedDeriv j (by exact_mod_cast hj₀)
    have hGk : Continuous (iteratedDeriv (j+1) g) := hg.continuous_iteratedDeriv (j+1) (by exact_mod_cast hj)
    have hD (y : ℝ) : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g y) y := by
      rw [iteratedDeriv_succ]
      exact (hDj y).hasDerivAt
    rw [iteratedDeriv_succ,funext (ih hj₀)]
    exact (R43_signed_left_convolution_derivative N q x (B j) (B (j+1)) hq (hB j hj₀)
      (hB (j+1) hj) _ _ hGj hGk hD (h j hj₀) (h (j+1) hj)).deriv

#print axioms R43_signed_left_convolution_tower
end StrongMaximalEndpoint
