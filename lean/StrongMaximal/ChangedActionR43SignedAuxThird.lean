import StrongMaximal.ChangedActionR43AuxThird
import StrongMaximal.ChangedActionR36SignedAuxSecond

namespace StrongMaximalEndpoint

set_option maxHeartbeats 3500000 in
theorem R43_aux_signed_third_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ b x : ℝ) (n t : ℕ),
      |(1-θ)*a|≤3 → θ<1 → 0<n →
      let f := R41_auxPhysicalDensity a θ (n+15) (n+14) t b
      ∃ d, HasDerivAt (deriv (deriv f)) d x ∧ |d| ≤ (1-θ)^4*C/(Real.sqrt (n:ℝ))^4 := by
  obtain ⟨C,hC,hB⟩ := R43_aux_spatial_third_le
  obtain ⟨D,hD,hG⟩ := R36_aux_spatial_deriv_le
  obtain ⟨E,hE,hG₂⟩ := R36_aux_spatial_second_le
  refine ⟨C,hC,?_⟩
  intro a θ b x n t ha hθ hn f
  let s := 1-θ
  let g := R41_auxPhysicalDensity (s*a) 0 (n+15) (n+14) t (s*b)
  have he : f=fun y => s*g (s*y) := funext fun y => R36_aux_signed_rate_one a θ b y _ _ _ hθ
  have hg (y : ℝ) : DifferentiableAt ℝ g y := (hG (s*a) 0 (s*b) y n t ha le_rfl (by norm_num) hn).1
  have hg₂ (y : ℝ) : DifferentiableAt ℝ (deriv g) y := by
    obtain ⟨d,hd,_⟩ := hG₂ (s*a) 0 (s*b) y n t ha le_rfl (by norm_num) hn
    exact hd.differentiableAt
  have hlin (y : ℝ) : HasDerivAt (fun u : ℝ => s*u) s y := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul s
  have h₁ : deriv f=fun y => s^2*deriv g (s*y) := by
    funext y
    have H := (((hg (s*y)).hasDerivAt.comp y (hlin y)).const_mul s).deriv
    rw [he]
    convert H using 1
    · rfl
    · ring
  have h₂ : deriv (deriv f)=fun y => s^3*deriv (deriv g) (s*y) := by
    funext y
    have H := (((hg₂ (s*y)).hasDerivAt.comp y (hlin y)).const_mul (s^2)).deriv
    rw [h₁]
    convert H using 1
    · rfl
    · ring
  obtain ⟨d,hd,hd'⟩ := hB (s*a) 0 (s*b) (s*x) n t ha le_rfl (by norm_num) hn
  change HasDerivAt (deriv (deriv g)) d ((fun u : ℝ => s*u) x) at hd
  refine ⟨s^4*d,?_,?_⟩
  · rw [h₂]
    have HH := ((hd.comp x (hlin x)).const_mul (s^3))
    convert HH using 1
    · rfl
    · ring
  · have hs : 0 ≤ s^4 := pow_nonneg (sub_nonneg.mpr hθ.le) _
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hd' hs).trans_eq (by unfold s; ring)

#print axioms R43_aux_signed_third_le
end StrongMaximalEndpoint
