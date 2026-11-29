import StrongMaximal.ChangedActionPhaseTiltDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

namespace StrongMaximalEndpoint
open Set Filter
open scoped Topology ContDiff

theorem R41_contDiff_of_contDiff_pullback {w R : ℝ→ℝ} {θ d : ℝ}
    (hR : ContDiffAt ℝ 3 R θ) (hd : HasDerivAt R d θ) (hd0 : d≠0)
    (hW : ContDiffAt ℝ 3 (w ∘ R) θ) :
    ContDiffAt ℝ 3 w (R θ) := by
  let L := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd0)
  have hL : HasFDerivAt R (L:ℝ→L[ℝ]ℝ) θ := hd.hasFDerivAt_equiv hd0
  have h3 : (3:WithTop ℕ∞)≠0 := by norm_num
  let inv := hR.localInverse hL h3
  have hinv : ContDiffAt ℝ 3 inv (R θ) := hR.to_localInverse hL h3
  have e : inv (R θ)=θ := hR.localInverse_apply_image hL h3
  have H := (hR.hasStrictFDerivAt hL h3).eventually_right_inverse
  have h' : ContDiffAt ℝ 3 (w ∘ R) (inv (R θ)) := by rwa [e]
  apply (h'.comp (R θ) hinv).congr_of_eventuallyEq
  filter_upwards [H] with r hr
  change w r = w (R (inv r))
  exact congrArg w (show R (inv r)=r from hr).symm

set_option maxHeartbeats 800000 in
theorem R41_physical_transfer_three {w R : ℝ→ℝ} {θ T A C : ℝ}
    (hR : ContDiffAt ℝ 3 R θ) (hW : ContDiffAt ℝ 3 (w ∘ R) θ)
    (hθ : 0<θ) (hθ1 : θ≤1) (hT : 0<T) (hA : 0≤A) (hC : 0≤C)
    (hD1 : T≤deriv R θ) (hD1u : deriv R θ≤T*A)
    (hD2 : |iteratedDeriv 2 R θ|≤T*A) (hD3 : |iteratedDeriv 3 R θ|≤T*A)
    (hW1 : |deriv (w ∘ R) θ|≤C*T*θ^2)
    (hW2 : |iteratedDeriv 2 (w ∘ R) θ|≤C*T*θ)
    (hW3 : |iteratedDeriv 3 (w ∘ R) θ|≤C*T) :
    ContDiffAt ℝ 3 w (R θ) ∧ |deriv w (R θ)|≤C*θ^2 ∧
      |iteratedDeriv 2 w (R θ)|≤C*(1+A)*θ/T ∧
      |iteratedDeriv 3 w (R θ)|≤C*(1+3*(1+A)*A^2+A)/T^2 := by
  let d := deriv R θ
  let u := deriv w (R θ)
  let v := iteratedDeriv 2 w (R θ)
  let z := iteratedDeriv 3 w (R θ)
  let d₂ := iteratedDeriv 2 R θ
  let d₃ := iteratedDeriv 3 R θ
  have hd : 0<d := hT.trans_le hD1
  have hδ := (hR.differentiableAt (by norm_num)).hasDerivAt
  have hw : ContDiffAt ℝ 3 w (R θ) := R41_contDiff_of_contDiff_pullback hR hδ hd.ne' hW
  have e1 : deriv (w ∘ R) θ=u*d :=
    (((hw.differentiableAt (by norm_num)).hasDerivAt).comp θ hδ).deriv
  have e2 : iteratedDeriv 2 (w ∘ R) θ=v*d^2+u*d₂ :=
    iteratedDeriv_comp_two (hw.of_le (by norm_num)) (hR.of_le (by norm_num))
  have e3 : iteratedDeriv 3 (w ∘ R) θ=z*d^3+3*v*d₂*d+u*d₃ :=
    iteratedDeriv_comp_three hw hR
  rw [e1,abs_mul,abs_of_pos hd] at hW1
  have b1 : |u|≤C*θ^2 := by
    have h := mul_le_mul_of_nonneg_left hD1 (abs_nonneg u)
    apply (mul_le_mul_iff_of_pos_right hT).mp
    exact h.trans (hW1.trans_eq (by ring))
  have hθsq : θ^2≤θ := by nlinarith only [mul_le_mul_of_nonneg_left hθ1 hθ.le]
  have b1' : |u|≤C*θ := b1.trans (mul_le_mul_of_nonneg_left hθsq hC)
  have b1'' : |u|≤C := b1'.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hθ1 hC)
  have b2 : |v|≤C*(1+A)*θ/T := by
    have e : v*d^2=iteratedDeriv 2 (w ∘ R) θ-u*d₂ := by rw [e2]; ring
    have H := abs_sub (iteratedDeriv 2 (w ∘ R) θ) (u*d₂)
    rw [← e,abs_mul,abs_of_nonneg (sq_nonneg d),abs_mul] at H
    have hu := mul_le_mul b1' hD2 (abs_nonneg _) (by positivity : 0≤C*θ)
    have Hb : |v| *d^2 ≤ (C*(1+A)*θ)*T := H.trans ((add_le_add hW2 hu).trans_eq (by ring))
    have Hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hD1 2) (abs_nonneg v)
    apply (le_div_iff₀ hT).mpr
    apply (mul_le_mul_iff_of_pos_right hT).mp
    have hcheck := Hp.trans Hb
    nlinarith only [hcheck]
  have b2' : |v|≤C*(1+A)/T := by
    apply b2.trans
    apply div_le_div_of_nonneg_right _ hT.le
    exact mul_le_of_le_one_right (by positivity) hθ1
  have b3 : |z|≤C*(1+3*(1+A)*A^2+A)/T^2 := by
    have e : z*d^3=iteratedDeriv 3 (w ∘ R) θ-(3*v*d₂*d+u*d₃) := by rw [e3]; ring
    have H := abs_sub (iteratedDeriv 3 (w ∘ R) θ) (3*v*d₂*d+u*d₃)
    rw [← e,abs_mul,abs_of_nonneg (pow_nonneg hd.le _)] at H
    have H' := abs_add_le (3*v*d₂*d) (u*d₃)
    have A1 : |3*v*d₂*d| ≤ 3*(C*(1+A)/T)*(T*A)*(T*A) := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3),abs_of_pos hd]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left b2' (by norm_num)) hD2
        (abs_nonneg _) (by positivity)) hD1u hd.le (by positivity)
    have A2 : |u*d₃| ≤ C*(T*A) := by rw [abs_mul]; exact mul_le_mul b1'' hD3 (abs_nonneg _) hC
    have hsum := H.trans (add_le_add hW3 (H'.trans (add_le_add A1 A2)))
    have hsum' : |z| *d^3 ≤ C*(1+3*(1+A)*A^2+A)*T := by
      refine hsum.trans_eq ?_
      field_simp
      <;> ring
    have Hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hD1 3) (abs_nonneg z)
    apply (le_div_iff₀ (sq_pos_of_pos hT)).mpr
    apply (mul_le_mul_iff_of_pos_right hT).mp
    have hcheck := Hp.trans hsum'
    nlinarith only [hcheck]
  exact ⟨hw,b1,b2,b3⟩

#print axioms R41_contDiff_of_contDiff_pullback
#print axioms R41_physical_transfer_three
end StrongMaximalEndpoint
