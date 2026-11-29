import StrongMaximal.ChangedActionPoissonClosed
import StrongMaximal.ChangedActionR36SignedMainJet
import StrongMaximal.ChangedActionR36AuxValue
import StrongMaximal.ChangedActionR36MgfReal

namespace StrongMaximalEndpoint

/-- Actual first derivative of the recursive Poisson correction, computed
through the pointwise closed expression. -/
theorem R36_actual_potential_first (a ℓ α : ℝ) (s : ℕ→ℝ) (ha : 0 ≤ a) (n : ℕ) (x : ℝ) :
    let t := n+3
    let T := (t:ℝ)
    let f := R41_referenceDensity a t
    let g := R36_actualPairFullDensity a n
    let Q := x/T-ℓ
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    HasDerivAt (R41_poissonPotential a ℓ α s t)
      (α*(actionP a/8)*
        (T*deriv f x*Q^2+2*f x*Q+deriv g x*(R36_harmonic t-1))+s t*deriv f x) x := by
  intro t T f g Q hf hg
  have ht : 0 < T := by unfold T t; positivity
  have e : R41_poissonPotential a ℓ α s t =
      fun y => α*(actionP a/8)*(T*(f y*(y/T-ℓ)^2)+g y*(R36_harmonic t-1))+s t*f y := by
    funext y
    unfold R41_poissonPotential
    rw [show R41_poisson a ℓ t y=R36_closedPoisson a ℓ n y from R36_poisson_closed_pointwise ha ℓ n y]
    unfold R36_closedPoisson f g T t
    ring
  have hQ := (((hasDerivAt_id x).div_const T).sub_const ℓ).pow 2
  have hF := ((hf.hasDerivAt).mul hQ).const_mul T
  have hG := hg.hasDerivAt.mul_const (R36_harmonic t-1)
  have H := ((hF.add hG).const_mul (α*(actionP a/8))).add ((hf.hasDerivAt).const_mul (s t))
  rw [e]
  convert H using 1
  · rfl
  · dsimp [Q]
    field_simp [ht.ne']
    <;> ring

/-- An explicit, no-cancellation bound for the first derivative, in terms of
the two physical densities and their true spatial derivatives. -/
theorem R36_actual_potential_first_bound (a ℓ α : ℝ) (s : ℕ→ℝ) (ha : 0 ≤ a)
    (hα : 0 ≤ α) (n : ℕ) (x : ℝ) :
    let t := n+3
    let T := (t:ℝ)
    let f := R41_referenceDensity a t
    let g := R36_actualPairFullDensity a n
    let Q := x/T-ℓ
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    |deriv (R41_poissonPotential a ℓ α s t) x|≤
      α*(actionP a/8)*(T*|deriv f x| * Q^2+2*f x*|Q| +|deriv g x| * (R36_harmonic t-1))+
        |s t| * |deriv f x| := by
  intro t T f g Q hf hg
  have hd := R36_actual_potential_first a ℓ α s ha n x hf hg
  have hP : 0 ≤ α*(actionP a/8) := by positivity [actionP_pos a]
  have hT : 0 ≤ T := by unfold T; positivity
  have hF : 0 ≤ f x := (R41_referenceDensity_bounds ha t x).1
  have hH : 0 ≤ R36_harmonic t-1 := (R41_R36_harmonic_bounds t (by unfold t; omega)).1
  rw [hd.deriv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (α*(actionP a/8)),abs_of_nonneg hP,abs_mul (s (n+3))]
  apply add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ hP
  calc
    _ ≤ |T*deriv f x*Q^2+2*f x*Q|+|deriv g x*(R36_harmonic t-1)| := abs_add_le _ _
    _ ≤ (|T*deriv f x*Q^2|+|2*f x*Q|)+|deriv g x*(R36_harmonic t-1)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = _ := by
      simp only [abs_mul,abs_of_nonneg hT,abs_of_nonneg (sq_nonneg Q),abs_of_nonneg hF,
        abs_of_nonneg hH,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]

#print axioms R36_actual_potential_first
#print axioms R36_actual_potential_first_bound
end StrongMaximalEndpoint
