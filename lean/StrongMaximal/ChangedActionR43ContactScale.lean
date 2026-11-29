import StrongMaximal.ChangedActionR43TruePhaseNormalize
import StrongMaximal.ChangedActionR43ContactBuffers
import StrongMaximal.ChangedActionR43EarlyClippedLedger

namespace StrongMaximalEndpoint

/-- The inverse cube-root lower scale follows from contact, not from the
start of the much wider active-left band. H bounds the harmonic/source
component and may depend on T. -/
theorem R43_contact_cube_scale_numeric (T q B h c C H : ℝ)
    (hq : 0<q) (hh : 0<h) (hc : 0<c) (hC : 0<C)
    (hM : c≤q*h) (hContact : (1/2:ℝ)≤ B/h)
    (hPhase : B≤C*(T*q^2)+H) (hH : q*H≤c/4) :
    c/(4*C)≤ T*q^3 := by
  have h := (le_div_iff₀ hh).1 hContact
  have h1 := mul_le_mul_of_nonneg_left h hq.le
  have h2 := mul_le_mul_of_nonneg_left hPhase hq.le
  apply (div_le_iff₀ (by positivity : 0<4*C)).2
  nlinarith only [h1,h2,hM,hH]

/-- Stable form of the sharp interpolation step used in all-action
comparison. Relative jet errors do not consume the whole 3d buffer. -/
theorem R43_contact_interpolation_perturbed (s d e X Y : ℝ)
    (hs : 0≤ s) (hd : 0≤d) (h : 0<s+3*d)
    (he : 0≤ e) (he' : e<1/2)
    (hx : |X-(s+3*d)|≤ e*(s+5*d))
    (hy : |Y-(s+6*d)|≤ e*(s+12*d)) :
    0<X ∧ Y^2/X≤ ((1+2*e)^2/(1-2*e))*(s+12*d) := by
  have hL : (1-2*e)*(s+3*d)≤ X := by
    have H := (abs_le.mp hx).1
    have p := mul_nonneg he hs
    have q := mul_nonneg he hd
    nlinarith only [H,p,q]
  have hU : |Y|≤ (1+2*e)*(s+6*d) := by
    have eY : Y=Y-(s+6*d)+(s+6*d) := by ring
    have hA : 0≤ s+6*d := by positivity
    have heH := mul_nonneg he hs
    calc
      |Y| ≤ |Y-(s+6*d)|+ |s+6*d| := by
        conv_lhs => rw [eY]
        exact abs_add_le _ _
      _ ≤ (1+2*e)*(s+6*d) := by
        rw [abs_of_nonneg hA]
        nlinarith only [hy,heH]
  have hD : 0<1-2*e := by linarith only [he']
  have hDL : 0<(1-2*e)*(s+3*d) := mul_pos hD h
  have hX : 0<X := hDL.trans_le hL
  have hYS : Y^2≤((1+2*e)*(s+6*d))^2 := by
    rw [← sq_abs Y]
    exact pow_le_pow_left₀ (abs_nonneg _) hU 2
  refine ⟨hX,?_⟩
  calc
    _ ≤ (((1+2*e)*(s+6*d))^2)/((1-2*e)*(s+3*d)) :=
      (div_le_div_of_nonneg_right hYS hX.le).trans (div_le_div_of_nonneg_left (sq_nonneg _) hDL hL)
    _ = ((1+2*e)^2/(1-2*e))*((s+6*d)^2/(s+3*d)) := by
      field_simp [hD.ne',h.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (R43_early_contact_interpolation hs hd h) (by positivity)

#print axioms R43_contact_cube_scale_numeric
#print axioms R43_contact_interpolation_perturbed
end StrongMaximalEndpoint
