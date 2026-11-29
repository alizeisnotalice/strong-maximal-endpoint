import StrongMaximal.ChangedActionMGFMiddle
import StrongMaximal.ChangedActionR36SmallReferenceCurvature
import StrongMaximal.ChangedActionR36CorrectionActionBudgets

namespace StrongMaximalEndpoint
open Set MeasureTheory

noncomputable def R36_farMeanBudget (δ : ℝ) : ℝ :=
  (5/18*actionP 3)*δ^2

theorem R36_far_mean_uniform {c μ δ : ℝ}
    (hμ : μ=1+Real.exp (-μ)) (hδ : 0 < δ) (hδ1 : δ≤1)
    (hc : δ≤|c-μ|) :
    0 < R36_farMeanBudget δ ∧ actionMean c≤μ-R36_farMeanBudget δ := by
  have hP : 0 < 5/18*actionP 3 := by positivity [actionP_pos 3]
  have hpos : 0 < R36_farMeanBudget δ := mul_pos hP (sq_pos_of_pos hδ)
  refine ⟨hpos,?_⟩
  by_cases h : |c-μ|≤1
  · have hm : 0≤μ := by linarith only [hμ,Real.exp_pos (-μ)]
    have hμ2 : μ≤2 := by
      have H := Real.exp_le_exp.mpr (neg_nonpos.mpr hm)
      rw [Real.exp_zero] at H
      linarith only [hμ,H]
    have hc3 : c≤3 := by linarith only [h,(le_abs_self (c-μ)),hμ2]
    have H := R41_actionMean_quadratic_loss hc3 hμ h
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδ.le hc 2) hP.le
    rw [sq_abs] at hh
    unfold R36_farMeanBudget
    linarith only [H,hh]
  · have H := R41_far_mean_gap hμ (lt_of_not_ge h).le
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδ1 2) hP.le
    rw [one_pow] at hh
    unfold R36_farMeanBudget
    linarith only [H,hh]

theorem R36_increment_poly_envelope_uniform (c A k : ℝ) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hk : k≤1/8) (j : ℕ) (hj : j≤6)
    (F : ℝ→ℝ) (hF : Measurable F)
    (h : ∀ z≥0, |F z|≤A*z^j*Real.exp (k*z)) :
    |∫ z,F z ∂incrementLaw c| ≤ 8*A*R41_doobMomentPolyConst := by
  let C := A*R41_doobMomentPolyConst
  have hC : 0 ≤ C := mul_nonneg hA R41_doobMomentPolyConst_pos.le
  have hb (z : ℝ) (hz : 0≤z) : |F z|≤C*Real.exp ((1/4:ℝ)*z) := by
    have H := R41_centered_pow_exp8 (y:=0) (by norm_num) hz j hj
    rw [zero_sub,abs_neg,abs_of_nonneg hz] at H
    have hK := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hz)
    refine (h z hz).trans ((mul_le_mul (mul_le_mul_of_nonneg_left H hA) hK
      (Real.exp_nonneg _) (by positivity [R41_doobMomentPolyConst_pos])).trans_eq ?_)
    unfold C
    rw [show (1/8:ℝ)*z=z/8 by ring,show (1/4:ℝ)*z=z/8+z/8 by ring,Real.exp_add]
    ring
  have H := tiltedIncrement_expGrowth_integral_abs_le c 0 C hc le_rfl (by norm_num) hC F hF hb
  rw [R41_tiltedIncrement_zero] at H
  exact H.trans_eq (by unfold C; ring)

theorem R36_weighted_first_difference_from_right (F : ℝ→ℝ) {r T k : ℝ}
    (hT : 0 ≤ T) (hk : 0 ≤ k)
    (hf : ∀ x≤r, DifferentiableAt ℝ F x) (h : ∀ x≤r, |deriv F x|≤T*Real.exp (k*(r-x))) :
    ∀ z≥0, |F (r-z)-F r|≤T*z*Real.exp (k*z) := by
  intro z hz
  have h₀ : r∈Icc (r-z) r := ⟨sub_le_self _ hz,le_rfl⟩
  have h₁ : r-z∈Icc (r-z) r := ⟨le_rfl,sub_le_self _ hz⟩
  have hl (x : ℝ) (hx : x∈Icc (r-z) r) : ‖deriv F x‖≤T*Real.exp (k*z) := by
    rw [Real.norm_eq_abs]
    have H : r-x≤z := by linarith only [hx.1]
    exact (h x hx.2).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left H hk)) hT)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le (fun x (hx : x ∈ Icc (r-z) r) => hf x hx.2) hl
    (convex_Icc _ _) h₀ h₁
  simp only [Real.norm_eq_abs] at H
  rw [show r-z-r= -z by ring,abs_neg,abs_of_nonneg hz] at H
  exact H.trans_eq (by ring)

#print axioms R36_far_mean_uniform
#print axioms R36_increment_poly_envelope_uniform
#print axioms R36_weighted_first_difference_from_right
end StrongMaximalEndpoint
