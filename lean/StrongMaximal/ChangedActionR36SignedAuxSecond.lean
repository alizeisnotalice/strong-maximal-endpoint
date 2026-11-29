import StrongMaximal.ChangedActionR36AuxSecond
import StrongMaximal.ChangedActionR36SignedAuxiliary

namespace StrongMaximalEndpoint

theorem R36_aux_signed_second_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ b x : ℝ) (n t : ℕ),
      |(1-θ)*a|≤3 → θ<1 → 0<n →
      let f := R41_auxPhysicalDensity a θ (n+15) (n+14) t b
      ∃ d, HasDerivAt (deriv f) d x ∧ |d| ≤ (1-θ)^3*C/(Real.sqrt (n:ℝ))^3 := by
  obtain ⟨C,hC,hB⟩ := R36_aux_spatial_second_le
  obtain ⟨D,hD,hG⟩ := R36_aux_spatial_deriv_le
  refine ⟨C,hC,?_⟩
  intro a θ b x n t ha hθ hn f
  let s := 1-θ
  let g := R41_auxPhysicalDensity (s*a) 0 (n+15) (n+14) t (s*b)
  have he : f=fun y => s*g (s*y) := funext fun y => R36_aux_signed_rate_one a θ b y _ _ _ hθ
  have hg (y : ℝ) : DifferentiableAt ℝ g y := (hG (s*a) 0 (s*b) y n t ha le_rfl (by norm_num) hn).1
  have hlin (y : ℝ) : HasDerivAt (fun u : ℝ => s*u) s y := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul s
  have h₁ : deriv f=fun y => s^2*deriv g (s*y) := by
    funext y
    have hg' : HasDerivAt g (deriv g (s*y)) ((fun u : ℝ => s*u) y) := (hg (s*y)).hasDerivAt
    have H := ((hg'.comp y (hlin y)).const_mul s).deriv
    rw [he]
    convert H using 1
    · rfl
    · ring
  obtain ⟨d,hd,hd'⟩ := hB (s*a) 0 (s*b) (s*x) n t ha le_rfl (by norm_num) hn
  change HasDerivAt (deriv g) d ((fun u : ℝ => s*u) x) at hd
  refine ⟨s^3*d,?_,?_⟩
  · rw [h₁]
    have HH := ((hd.comp x (hlin x)).const_mul (s^2))
    convert HH using 1
    · rfl
    · ring
  · have hs : 0 ≤ s^3 := pow_nonneg (sub_nonneg.mpr hθ.le) _
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left hd' hs).trans_eq (by unfold s; ring)

#print axioms R36_aux_signed_second_le
end StrongMaximalEndpoint
