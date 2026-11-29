import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace StrongMaximalEndpoint

/-- Combine individual absolute density errors with a positive density floor.
The numerator and denominator must use the same tilt and physical point. -/
theorem R44_common_aux_ratio_arithmetic (T k C w₁ w₂ f₁ f₂ g : ℝ)
    (hT : 0<T) (hk : 0<k) (h₁ : 0≤w₁) (h₂ : 0≤w₂)
    (hg : k / Real.sqrt T ≤ g)
    (hf₁ : |f₁-g| ≤ C/T) (hf₂ : |f₂-g| ≤ C/T) :
    |(w₁*f₁+w₂*f₂)/g-(w₁+w₂)| ≤ ((w₁+w₂)*C/k)/Real.sqrt T := by
  have hs : 0<Real.sqrt T := Real.sqrt_pos.2 hT
  have hmin : 0<k/Real.sqrt T := div_pos hk hs
  have hg₀ : 0<g := hmin.trans_le hg
  have hC : 0≤C/T := (abs_nonneg _).trans hf₁
  have hW : 0≤(w₁+w₂)*(C/T) := mul_nonneg (add_nonneg h₁ h₂) hC
  have hnum : |w₁*(f₁-g)+w₂*(f₂-g)| ≤ (w₁+w₂)*(C/T) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hf₁ h₁) (mul_le_mul_of_nonneg_left hf₂ h₂)
  have e : (w₁*f₁+w₂*f₂)/g-(w₁+w₂) =
      (w₁*(f₁-g)+w₂*(f₂-g))/g := by
    field_simp [hg₀.ne']
    <;> ring
  rw [e,abs_div,abs_of_pos hg₀]
  calc
    _ ≤ ((w₁+w₂)*(C/T))/g := div_le_div_of_nonneg_right hnum hg₀.le
    _ ≤ ((w₁+w₂)*(C/T))/(k/Real.sqrt T) := div_le_div_of_nonneg_left hW hmin hg
    _ = _ := by
      field_simp [hs.ne',hk.ne',hT.ne']
      nlinarith only [congrArg (fun u : ℝ => (w₁+w₂)*C*u) (Real.sq_sqrt hT.le)]

#print axioms R44_common_aux_ratio_arithmetic
end StrongMaximalEndpoint
