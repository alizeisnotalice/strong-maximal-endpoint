import StrongMaximal.ChangedActionSignedTiltRescale
import StrongMaximal.ChangedActionR36AuxSpatialDerivative

namespace StrongMaximalEndpoint

theorem R36_aux_signed_rate_one (a θ b x : ℝ) (j k t : ℕ) (hθ : θ<1) :
    R41_auxPhysicalDensity a θ j k t b x =
      (1-θ)*R41_auxPhysicalDensity ((1-θ)*a) 0 j k t ((1-θ)*b) ((1-θ)*x) := by
  have hp : tiltedActionP a θ=actionP ((1-θ)*a) := tiltedActionP_closed a θ
  have hq : tiltedActionP ((1-θ)*a) 0=actionP ((1-θ)*a) := by simp [tiltedActionP,actionP]
  unfold R41_auxPhysicalDensity
  simp only [hp,hq,sub_zero,one_mul,← R43_signed_saddle_rate_one a θ hθ]
  have e : (1-θ)*(x-b+(t:ℝ)*saddleMean a θ) =
      (1-θ)*x-(1-θ)*b+(t:ℝ)*((1-θ)*saddleMean a θ) := by ring
  rw [e]

/-- The auxiliary density's derivative bound for both signs of the tilt;
    we use the same Fourier bound at tilt zero and an exact dilation. -/
theorem R36_aux_signed_deriv_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ b x : ℝ) (n t : ℕ),
      |(1-θ)*a|≤3 → θ<1 → 0<n →
      let f := R41_auxPhysicalDensity a θ (n+15) (n+14) t b
      DifferentiableAt ℝ f x ∧ |deriv f x| ≤ (1-θ)^2*C/(n:ℝ) := by
  obtain ⟨C,hC,hB⟩ := R36_aux_spatial_deriv_le
  refine ⟨C,hC,?_⟩
  intro a θ b x n t ha hθ hn f
  let s := 1-θ
  let g := R41_auxPhysicalDensity (s*a) 0 (n+15) (n+14) t (s*b)
  obtain ⟨hg,hD⟩ := hB (s*a) 0 (s*b) (s*x) n t ha le_rfl (by norm_num) hn
  change DifferentiableAt ℝ g (s*x) at hg
  change |deriv g (s*x)|≤_ at hD
  have e : f=fun y => s*g (s*y) := funext fun y => R36_aux_signed_rate_one a θ b y _ _ _ hθ
  have hd : HasDerivAt f (s^2*deriv g (s*x)) x := by
    rw [e]
    have h : HasDerivAt (fun y : ℝ => s*y) s x := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul s
    have hg' : HasDerivAt g (deriv g (s*x)) ((fun y : ℝ => s*y) x) := hg.hasDerivAt
    have H := (hg'.comp x h).const_mul s
    convert H using 1
    · rfl
    · ring
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,abs_mul,abs_of_nonneg (sq_nonneg s)]
  exact (mul_le_mul_of_nonneg_left hD (sq_nonneg s)).trans_eq (by unfold s; ring)

#print axioms R36_aux_signed_rate_one
#print axioms R36_aux_signed_deriv_le
end StrongMaximalEndpoint
