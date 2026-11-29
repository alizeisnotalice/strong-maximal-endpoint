import StrongMaximal.ChangedActionDoobTiltedIdentity

namespace StrongMaximalEndpoint
open MeasureTheory

/-- The normalization denominator does not discard the improvement of the
unweighted first moment. Subtracting one from the payoff isolates that gain. -/
theorem R41_doob_moment_algebra {D N₀ N₁ m₀ m₁ e₀ e₁ U V W H : ℝ}
    (hD : 1/2≤D) (hN₀ : N₀=m₀+e₀) (hN₁ : N₁=m₁+e₁)
    (hM : |m₁-m₀|≤U) (hE : |e₁-e₀|≤V) (hZ : |D-1|≤W) (h₀ : |N₀|≤H) :
    |N₁/D-N₀|≤2*(U+V+W*H) := by
  have hD' : 0<D := by linarith
  have hW : 0≤W := (abs_nonneg _).trans hZ
  have he : N₁/D-N₀=((m₁-m₀)+(e₁-e₀)-(D-1)*N₀)/D := by
    rw [hN₀,hN₁]
    field_simp
    <;> ring
  rw [he,abs_div,abs_of_pos hD']
  have hZ' : |(D-1)*N₀|≤W*H := by
    rw [abs_mul]
    exact mul_le_mul hZ h₀ (abs_nonneg _) hW
  have h : |(m₁-m₀)+(e₁-e₀)-(D-1)*N₀|≤U+V+W*H :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hM hE)) hZ')
  have hb : 0≤U+V+W*H := (abs_nonneg _).trans h
  refine (div_le_div_of_nonneg_right h hD'.le).trans ?_
  apply (div_le_iff₀ hD').mpr
  have h' := mul_le_mul_of_nonneg_left hD hb
  nlinarith only [h']

theorem R41_doob_product_split {μ : Measure ℝ} (H V : ℝ→ℝ)
    (hV : Integrable V μ) (hE : Integrable (fun z => (H z-1)*V z) μ) :
    (∫ z, H z*V z ∂μ) = (∫ z, V z ∂μ)+(∫ z, (H z-1)*V z ∂μ) := by
  have e : (fun z => H z*V z) = (fun z => V z+(H z-1)*V z) := by funext z; ring
  rw [e,integral_add hV hE]

#print axioms R41_doob_moment_algebra
end StrongMaximalEndpoint
