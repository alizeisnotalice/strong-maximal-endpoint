import StrongMaximal.ChangedActionR36ProfileIntegrability
import Mathlib.Analysis.Convex.Deriv

namespace StrongMaximalEndpoint
open Set MeasureTheory

theorem R36_actual_corrected_action_second (a ℓ α μ : ℝ) (s : ℕ→ℝ) (ha : 0 ≤ a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r c D : ℝ) :
    let F := R36_correctedReal a ℓ α s N t
    let K := fun u => ∫ z,F (r-z) ∂incrementLaw u
    HasDerivAt F D (r-c) →
    HasDerivAt (deriv K) (actionP c*((2*actionP c-1)*(K c-F (r-c))+D)) c := by
  intro F K hD
  have hK (u : ℝ) : HasDerivAt K (actionP u*(K u-F (r-u))) u :=
    R36_corrected_action_derivative a ℓ α μ s ha hμ hN ht r u
  have e : deriv K=fun u => actionP u*(K u-F (r-u)) :=
    funext fun u => (hK u).deriv
  rw [e]
  have H := (R41_actionP_deriv_action c).mul
    ((hK c).sub (hD.comp c ((hasDerivAt_id c).const_sub r)))
  convert H using 1
  · rfl
  · simp only [Function.comp_def,id_eq,Pi.sub_apply]
    ring

/-- Sharp gain from locally optimizing an action: the 1/2 factor is not
lost by two separate mean-value estimates. -/
theorem R36_curvature_sharp_gain {F D E : ℝ→ℝ} {lo hi a c m : ℝ}
    (ha : a∈Icc lo hi) (hc : c∈Icc lo hi) (hm : 0 < m)
    (h₁ : ∀ x∈Icc lo hi, HasDerivAt F (D x) x)
    (h₂ : ∀ x∈Ioo lo hi, HasDerivAt D (E x) x)
    (hE : ∀ x∈Ioo lo hi, E x≤ -m) :
    F c-F a≤(D a)^2/(2*m) := by
  let G := fun x : ℝ => F x+(m/2)*x^2
  let G₁ := fun x : ℝ => D x+m*x
  let G₂ := fun x : ℝ => E x+m
  have hG₁ (x : ℝ) (hx : x∈Icc lo hi) : HasDerivAt G (G₁ x) x := by
    have H := (h₁ x hx).add (((hasDerivAt_id x).pow 2).const_mul (m/2))
    convert H using 1
    · rfl
    · change D x+m*x = D x+(m/2)*(2*x^1*1)
      ring
  have hG₂ (x : ℝ) (hx : x∈Ioo lo hi) : HasDerivAt G₁ (G₂ x) x := by
    have H := (h₂ x hx).add ((hasDerivAt_id x).const_mul m)
    convert H using 1
    · rfl
    · change E x+m = E x+m*1
      ring
  have hG : ConcaveOn ℝ (Icc lo hi) G := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=G₁) (f'':=G₂) (convex_Icc lo hi)
    · exact fun x hx => (hG₁ x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hG₁ x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx ⊢
      exact (hG₂ x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      unfold G₂
      linarith only [hE x hx]
  have hTan : G c-G a≤G₁ a*(c-a) := by
    rcases lt_trichotomy a c with h|h|h
    · have H := hG.slope_le_of_hasDerivWithinAt_Ioi ha hc h (hG₁ a ha).hasDerivWithinAt
      have H' : (G c-G a)/(c-a)≤G₁ a := by simpa only [slope_def_field] using H
      exact (div_le_iff₀ (sub_pos.mpr h)).mp H'
    · subst c; simp
    · have H := hG.le_slope_of_hasDerivAt hc ha h (hG₁ a ha)
      have H' : G₁ a≤(G a-G c)/(a-c) := by simpa only [slope_def_field] using H
      have L := (le_div_iff₀ (sub_pos.mpr h)).mp H'
      linarith only [L]
  have hT : F c-F a≤D a*(c-a)-(m/2)*(c-a)^2 := by
    unfold G G₁ at hTan
    nlinarith only [hTan]
  refine hT.trans ?_
  apply (le_div_iff₀ (by linarith only [hm] : 0<2*m)).mpr
  nlinarith only [sq_nonneg (D a - m*(c-a))]

#print axioms R36_actual_corrected_action_second
#print axioms R36_curvature_sharp_gain
end StrongMaximalEndpoint
