import StrongMaximal.ChangedActionR43AssemblyEndpoints

namespace StrongMaximalEndpoint
open Set

theorem R44_action_mean_loss_upper (a μ : ℝ) (hμ : μ=1+Real.exp (-μ)) (ha : a ≤ μ) :
    μ-actionMean a ≤ (μ-a)^2/2 := by
  have h := R41_exp_quadratic_upper (a-μ)
  rw [max_eq_left (sub_nonpos.mpr ha),Real.exp_zero,mul_one] at h
  have hg : Real.exp (a-μ)-1-(a-μ) ≤ (μ-a)^2/2 := by nlinarith only [h]
  rw [actionMean_loss_exact hμ]
  have H := mul_le_mul (actionP_le_one a) hg (by linarith only [Real.add_one_le_exp (a-μ)])
    (by norm_num : (0:ℝ) ≤ 1)
  exact H.trans_eq (by ring)

set_option maxHeartbeats 6700000 in
/-- Solve the exact matching equation, without assuming a selected
optimizer exists. The drift and mean deficit have two-sided control. -/
theorem R44_exact_matched_action_parameter (μ x : ℝ) (hμ : μ=1+Real.exp (-μ))
    (hx : 0<x) (hx₁ : x ≤ 1) (hxμ : x ≤ μ-1) :
    ∃ a : ℝ, 1 ≤ a ∧ a ≤ μ ∧ matchedEll a=μ-x ∧ |a-μ| ≤ x ∧
      let b := actionMean a-a
      x/3 ≤ b ∧ b ≤ x/2 ∧ |a-μ| ≤ 2*b ∧ μ-actionMean a ≤ 2*b^2 := by
  let L := μ-x
  let F := matchedEll
  have hL₀ : 1 ≤ L := by unfold L; linarith only [hxμ]
  have hL : L ≤ μ := by unfold L; linarith only [hx]
  have hM : Continuous actionMean := Differentiable.continuous
    (fun a => (actionMean_hasDerivAt a).differentiableAt)
  have hF : Continuous F := by unfold F matchedEll; exact (continuous_const.mul continuous_id).sub hM
  have hLo : F L ≤ μ-x := by
    have H := R44_action_mean_loss_upper L μ hμ hL
    have hh : x^2≤x := by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx₁)]
    unfold F matchedEll L at *
    nlinarith only [H,hh,hx]
  have hHi : μ-x ≤ F μ := by
    have e : μ-actionMean μ=0 := by rw [actionMean_loss_exact hμ]; simp
    unfold F matchedEll
    linarith only [e,hx]
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hL hF.continuousOn ⟨hLo,hHi⟩
  have ha₁ : 1 ≤ a := hL₀.trans ha.1
  have hm : 0 ≤ μ-a := sub_nonneg.mpr ha.2
  have hax : μ-a ≤ x := by have H : μ-x ≤ a := ha.1; linarith only [H]
  have hA : |a-μ|=μ-a := by rw [abs_of_nonpos (sub_nonpos.mpr ha.2),neg_sub]
  let b := actionMean a-a
  have E : μ-a+b=x := by unfold b F matchedEll at *; linarith only [he]
  have hM₀ : 0 ≤ μ-actionMean a := sub_nonneg.mpr (mean_action_le_mu hμ a)
  have hM₁ : μ-actionMean a ≤ (μ-a)^2/2 := R44_action_mean_loss_upper a μ hμ ha.2
  have hma : μ-a≤1 := hax.trans hx₁
  have H : (μ-a)^2≤μ-a := by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hma)]
  have Hb₁ : μ-a ≤ 2*b := by unfold b; linarith only [hM₁,H]
  have Hb₂ : b ≤ μ-a := by unfold b; linarith only [hM₀]
  have hb₀ : 0 ≤ b := by linarith only [hm,Hb₁]
  have HH := pow_le_pow_left₀ hm Hb₁ 2
  exact ⟨a,ha₁,ha.2,he,by rwa [hA],by linarith only [E,Hb₁],
    by linarith only [E,Hb₂],by rwa [hA],by linarith only [hM₁,HH]⟩

/-- Choose a finite floor using the same matching drift: the lower
matching rate pays the strict late-left floor after the mean loss. -/
theorem R44_matching_floor_budget (Λ ζ c b loss L : ℝ)
    (hζ : 0 < ζ) (hc : 0<c) (hL : 0 ≤ L)
    (hB : c*L ≤ 9*b^2) (hLoss : loss ≤ 2*b^2)
    (hΛ : 2+9*ζ/c ≤ Λ) :
    ζ*L ≤ Λ*b^2-loss := by
  have h₁ := mul_le_mul_of_nonneg_left hB (show 0≤ζ/c by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hΛ (sq_nonneg b)
  have e : ζ/c*(c*L)=ζ*L := by field_simp [hc.ne']
  rw [e,show ζ/c*(9*b^2)=(9*ζ/c)*b^2 by ring] at h₁
  rw [add_mul] at h₂
  linarith only [h₁,h₂,hLoss]

#print axioms R44_exact_matched_action_parameter
#print axioms R44_matching_floor_budget
end StrongMaximalEndpoint
