import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Set
namespace StrongMaximalEndpoint

noncomputable def scalarTiltedActionMoment (r x : ℝ) : ℝ :=
  x / (1 + Real.exp (r*x))

theorem scalarTiltedActionMoment_hasDeriv (r x : ℝ) :
    HasDerivAt (scalarTiltedActionMoment r)
      ((1 + Real.exp (r*x) - r*x*Real.exp (r*x)) / (1 + Real.exp (r*x))^2) x := by
  have he := ((hasDerivAt_id x).const_mul r).exp
  have hden := he.const_add 1
  have hd : (1 + Real.exp (r*x)) ≠ 0 := by positivity
  change HasDerivAt (id / fun t : ℝ => 1 + Real.exp (r*t)) _ x
  convert (hasDerivAt_id x).div hden hd using 1 <;> simp <;> ring

/-- Explicit stationarity of the true tilted mean's action-dependent summand:
the action derivative is bounded by twice the distance of the scaled action
from the manuscript's optimum. -/
theorem scalarTiltedActionMoment_deriv_bound (r x μ : ℝ) (hx : 0 ≤ r*x)
    (hμ : 0 ≤ μ) (hroot : μ = 1 + Real.exp (-μ)) :
    |deriv (scalarTiltedActionMoment r) x| ≤ 2*|r*x-μ| := by
  rw [(scalarTiltedActionMoment_hasDeriv r x).deriv]
  let w := r*x
  change |(1 + Real.exp w - w*Real.exp w) / (1 + Real.exp w)^2| ≤ _
  have hE : 0 < Real.exp w := Real.exp_pos w
  have hnorm : (1 + Real.exp w - w*Real.exp w) / (1 + Real.exp w)^2 =
      (Real.exp w/(1 + Real.exp w)^2)*(1 + Real.exp (-w)-w) := by
    have hprod : Real.exp w * Real.exp (-w) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hd : 1 + Real.exp w ≠ 0 := by positivity
    field_simp [hd]
    nlinarith
  have hlip : |Real.exp (-w) - Real.exp (-μ)| ≤ |w-μ| := by
    have hd (x : ℝ) (_ : x ∈ Icc 0 (max w μ)) :
        HasDerivWithinAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x))
          (Icc 0 (max w μ)) x := by
      simpa using ((hasDerivAt_id x).neg.exp).hasDerivWithinAt
    have hb (x : ℝ) (hx' : x ∈ Icc 0 (max w μ)) : ‖-Real.exp (-x)‖ ≤ 1 := by
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx'.1)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 (max w μ))
      (show μ ∈ Icc 0 (max w μ) from ⟨hμ, le_max_right _ _⟩)
      (show w ∈ Icc 0 (max w μ) from ⟨hx, le_max_left _ _⟩)
    simpa [Real.norm_eq_abs] using hh
  rw [hnorm, abs_mul, abs_of_pos (by positivity : 0 < Real.exp w / (1 + Real.exp w)^2)]
  have hfac : Real.exp w / (1 + Real.exp w)^2 ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (1 + Real.exp w)^2)).2
    nlinarith [sq_nonneg (Real.exp w)]
  have hh : |1 + Real.exp (-w)-w| ≤ 2*|w-μ| := by
    rw [show 1 + Real.exp (-w)-w = (Real.exp (-w)-Real.exp (-μ)) - (w-μ) by linarith]
    calc
      _ ≤ |Real.exp (-w)-Real.exp (-μ)| + |w-μ| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (Real.exp (-w)-Real.exp (-μ)) (-(w-μ))
      _ ≤ _ := by linarith
  exact (mul_le_mul_of_nonneg_right hfac (abs_nonneg _)).trans (by simpa using hh)

/-- A uniform window bound for the first centered-moment change. In the
application D is O(θ) and |c-a| is O(θ), yielding O(θ²). -/
theorem scalarTiltedActionMoment_change_le (r a c μ D : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hμ : 0 ≤ μ) (hroot : μ = 1 + Real.exp (-μ))
    (hA : |r*a-μ| ≤ D) (hC : |r*c-μ| ≤ D) :
    |scalarTiltedActionMoment r c - scalarTiltedActionMoment r a| ≤ 2*D*|c-a| := by
  have hleft : |r*min a c-μ| ≤ D := by
    rcases le_total a c with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hright : |r*max a c-μ| ≤ D := by
    rcases le_total a c with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hd (x : ℝ) (_ : x ∈ Icc (min a c) (max a c)) :
      HasDerivWithinAt (scalarTiltedActionMoment r) (deriv (scalarTiltedActionMoment r) x)
        (Icc (min a c) (max a c)) x := by
    rw [(scalarTiltedActionMoment_hasDeriv r x).deriv]
    exact (scalarTiltedActionMoment_hasDeriv r x).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Icc (min a c) (max a c)) :
      ‖deriv (scalarTiltedActionMoment r) x‖ ≤ 2*D := by
    have hx0 : 0 ≤ x := (le_min ha hc).trans hx.1
    have hD : |r*x-μ| ≤ D := by
      rw [abs_le] at hleft hright ⊢
      have hxl := mul_le_mul_of_nonneg_left hx.1 hr
      have hxr := mul_le_mul_of_nonneg_left hx.2 hr
      constructor <;> linarith
    rw [Real.norm_eq_abs]
    exact (scalarTiltedActionMoment_deriv_bound r x μ (mul_nonneg hr hx0) hμ hroot).trans
      (mul_le_mul_of_nonneg_left hD (by norm_num))
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_Icc (min a c) (max a c))
    (show a ∈ Icc (min a c) (max a c) from ⟨min_le_left _ _,le_max_left _ _⟩)
    (show c ∈ Icc (min a c) (max a c) from ⟨min_le_right _ _,le_max_right _ _⟩)
  simpa [Real.norm_eq_abs] using hh

#print axioms scalarTiltedActionMoment_deriv_bound
#print axioms scalarTiltedActionMoment_change_le
end StrongMaximalEndpoint
