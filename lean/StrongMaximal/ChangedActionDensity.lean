import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace StrongMaximalEndpoint

noncomputable def actionDensityFactor (r c : ℝ) : ℝ := r/(1+Real.exp (-r*c))

noncomputable def tiltedActionDensityFormula (r c z : ℝ) : ℝ :=
  if 0 ≤ z then
    actionDensityFactor r c * (1 + (if c ≤ z then (1 : ℝ) else 0)) * Real.exp (-r*z)
  else 0

theorem actionDensityFactor_nonneg (r c : ℝ) (hr : 0 ≤ r) :
    0 ≤ actionDensityFactor r c := by
  unfold actionDensityFactor
  positivity

theorem actionDensityFactor_le (r c : ℝ) (hr : 0 ≤ r) :
    actionDensityFactor r c ≤ r := by
  unfold actionDensityFactor
  apply (div_le_iff₀ (by positivity : 0 < 1+Real.exp (-r*c))).2
  nlinarith [mul_nonneg hr (Real.exp_nonneg (-r*c))]

theorem actionDensityFactor_hasDeriv (r x : ℝ) :
    HasDerivAt (actionDensityFactor r)
      (r^2 * Real.exp (-r*x) / (1+Real.exp (-r*x))^2) x := by
  have he := ((hasDerivAt_id x).const_mul (-r)).exp
  have hden := he.const_add 1
  have hd : (1+Real.exp (-r*x)) ≠ 0 := by positivity
  change HasDerivAt ((fun _ : ℝ => r) / fun t : ℝ => 1+Real.exp (-r*t)) _ x
  convert (hasDerivAt_const x r).div hden hd using 1 <;> simp <;> ring

theorem actionDensityFactor_lipschitz (r a c : ℝ) :
    |actionDensityFactor r c-actionDensityFactor r a| ≤ r^2*|c-a| := by
  have hd (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) :
      HasDerivWithinAt (actionDensityFactor r)
        (r^2 * Real.exp (-r*x) / (1+Real.exp (-r*x))^2) Set.univ x :=
    (actionDensityFactor_hasDeriv r x).hasDerivWithinAt
  have hb (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) :
      ‖r^2 * Real.exp (-r*x) / (1+Real.exp (-r*x))^2‖ ≤ r^2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hq : Real.exp (-r*x) ≤ (1+Real.exp (-r*x))^2 := by
      nlinarith [Real.exp_pos (-r*x),sq_nonneg (Real.exp (-r*x))]
    apply (div_le_iff₀ (by positivity : 0 < (1+Real.exp (-r*x))^2)).2
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hq (sq_nonneg r)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ a) (Set.mem_univ c)
  simpa only [Real.norm_eq_abs] using h

/-- Exact pointwise estimate displaying the only discontinuous part of the
changed-action density. That part is confined to the action interval. -/
theorem tiltedActionDensityFormula_sub_abs_le (r a c z : ℝ) (hr : 0 ≤ r) :
    |tiltedActionDensityFormula r c z - tiltedActionDensityFormula r a z| ≤
      if 0 ≤ z then
        (2*|actionDensityFactor r c-actionDensityFactor r a| +
          if min a c ≤ z ∧ z < max a c then r else 0)*Real.exp (-r*z)
      else 0 := by
  by_cases hz : 0 ≤ z
  · unfold tiltedActionDensityFormula
    simp only [if_pos hz, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    have hA := actionDensityFactor_nonneg r a hr
    have hC := actionDensityFactor_nonneg r c hr
    have hAl := actionDensityFactor_le r a hr
    have hCl := actionDensityFactor_le r c hr
    by_cases haz : a ≤ z <;> by_cases hcz : c ≤ z
    · have he : ¬ (min a c ≤ z ∧ z < max a c) := fun h =>
        (not_lt_of_ge (max_le haz hcz)) h.2
      simp only [if_pos haz, if_pos hcz, if_neg he, add_zero]
      rw [show actionDensityFactor r c * (1+1) - actionDensityFactor r a * (1+1) =
        2*(actionDensityFactor r c-actionDensityFactor r a) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    · have hac : a ≤ c := haz.trans (le_of_lt (lt_of_not_ge hcz))
      have he : min a c ≤ z ∧ z < max a c := by
        simpa [min_eq_left hac,max_eq_right hac] using And.intro haz (lt_of_not_ge hcz)
      simp only [if_pos haz, if_neg hcz, if_pos he]
      rw [show actionDensityFactor r c * (1+0) - actionDensityFactor r a * (1+1) =
        (actionDensityFactor r c-actionDensityFactor r a) + (-actionDensityFactor r a) by ring]
      calc
        _ ≤ |actionDensityFactor r c-actionDensityFactor r a| + |-actionDensityFactor r a| := abs_add_le _ _
        _ ≤ _ := by rw [abs_neg, abs_of_nonneg hA]; linarith [abs_nonneg (actionDensityFactor r c-actionDensityFactor r a)]
    · have hca : c ≤ a := hcz.trans (le_of_lt (lt_of_not_ge haz))
      have he : min a c ≤ z ∧ z < max a c := by
        simpa [min_eq_right hca,max_eq_left hca] using And.intro hcz (lt_of_not_ge haz)
      simp only [if_neg haz, if_pos hcz, if_pos he]
      rw [show actionDensityFactor r c * (1+1) - actionDensityFactor r a * (1+0) =
        (actionDensityFactor r c-actionDensityFactor r a) + actionDensityFactor r c by ring]
      calc
        _ ≤ |actionDensityFactor r c-actionDensityFactor r a| + |actionDensityFactor r c| := abs_add_le _ _
        _ ≤ _ := by rw [abs_of_nonneg hC]; linarith [abs_nonneg (actionDensityFactor r c-actionDensityFactor r a)]
    · have he : ¬ (min a c ≤ z ∧ z < max a c) := fun h =>
        (not_le_of_gt (lt_min (lt_of_not_ge haz) (lt_of_not_ge hcz))) h.1
      simp only [if_neg haz, if_neg hcz, if_neg he, add_zero, mul_one]
      linarith [abs_nonneg (actionDensityFactor r c-actionDensityFactor r a)]
  · simp [tiltedActionDensityFormula,hz]

theorem tiltedActionDensityFormula_change_le (r a c z : ℝ) (hr : 0 ≤ r) :
    |tiltedActionDensityFormula r c z - tiltedActionDensityFormula r a z| ≤
      if 0 ≤ z then
        (2*r^2*|c-a| + if min a c ≤ z ∧ z < max a c then r else 0)*Real.exp (-r*z)
      else 0 := by
  refine (tiltedActionDensityFormula_sub_abs_le r a c z hr).trans ?_
  by_cases h : 0 ≤ z
  · simp only [ite_eq_left h]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    apply add_le_add _ le_rfl
    have hd := mul_le_mul_of_nonneg_left (actionDensityFactor_lipschitz r a c) (by norm_num : (0:ℝ) ≤ 2)
    simpa only [mul_assoc] using hd
  · simp only [ite_eq_right h, le_refl]

#print axioms tiltedActionDensityFormula_change_le
#print axioms tiltedActionDensityFormula_sub_abs_le
end StrongMaximalEndpoint
