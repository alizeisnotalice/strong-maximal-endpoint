import StrongMaximal.ChangedActionR36AdjacentSaddle

namespace StrongMaximalEndpoint
open Set
open scoped ENNReal

theorem R36_signed_saddle_variance_half (a θ : ℝ) (hθ : |θ|≤1/12) :
    (1/2:ℝ)≤tiltedVariance a θ := by
  have hθ' := abs_le.mp hθ
  have ht : 0 < 1-θ := by linarith only [hθ'.2]
  have hQ : (1-θ)⁻¹≥(12/13:ℝ) := by
    have h := inv_anti₀ ht (show 1-θ≤13/12 by linarith only [hθ'.1])
    exact (show (12/13:ℝ)=(13/12)⁻¹ by norm_num).trans_le h
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤12/13) hQ 2
  have hp : 0≤tiltedActionP a θ := tiltedActionP_nonneg _ _
  have hq : 0≤1-tiltedActionP a θ := sub_nonneg.mpr (tiltedActionP_le_one _ _)
  have mon : 0≤a^2*tiltedActionP a θ*(1-tiltedActionP a θ) := by positivity
  unfold tiltedVariance
  nlinarith only [h,mon]

theorem R36_signed_mean_window_lower (a u v : ℝ)
    (hu : -(1/12:ℝ)≤u) (hv : v≤1/12) (h : u≤v) :
    (v-u)/2 ≤ saddleMean a v-saddleMean a u := by
  let G := fun θ : ℝ => saddleMean a θ-θ/2
  have hd (θ : ℝ) (hθ : θ∈Icc u v) : HasDerivAt G (tiltedVariance a θ-1/2) θ :=
    (R41_saddleMean_hasDerivAt_variance a θ (hθ.2.trans_lt (hv.trans_lt (by norm_num)))).sub
      ((hasDerivAt_id θ).div_const 2)
  have hh : MonotoneOn G (Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt
    · exact fun θ hθ => (hd θ (interior_subset hθ)).differentiableAt.differentiableWithinAt
    intro θ hθ
    have hs := interior_subset hθ
    rw [(hd θ hs).deriv]
    exact sub_nonneg.mpr (R36_signed_saddle_variance_half a θ (abs_le.mpr ⟨hu.trans hs.1,hs.2.trans hv⟩))
  have H := hh ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  unfold G at H
  linarith only [H]

theorem R36_signed_saddle_abs_le_five (a θ : ℝ) (ha : 0≤a) (ha' : a≤3)
    (hθ : θ≤1/12) : |saddleMean a θ|≤5 := by
  have ht : θ<1 := hθ.trans_lt (by norm_num)
  rw [abs_of_pos (R41_saddleMean_positive a θ ha ht)]
  unfold saddleMean
  have h : (1-θ)⁻¹≤2 := by
    rw [← one_div]
    apply (div_le_iff₀ (sub_pos.mpr ht)).mpr
    linarith only [hθ]
  have q := mul_le_mul ha' (tiltedActionP_le_one a θ) (tiltedActionP_nonneg a θ) (by norm_num : (0:ℝ)≤3)
  linarith only [h,q]

/-- The preceding layer has a genuine saddle at the same physical state,
with displacement at most 10/t and within the same compact signed band. -/
theorem R36_predecessor_signed_saddle_exists (a θ : ℝ) (t : ℕ) (ht : 480≤t)
    (ha : 0≤a) (ha' : a≤3) (hθ : |θ|≤1/48) :
    let r := ((t+1:ℕ):ℝ)*saddleMean a θ
    ∃ η : ℝ, θ≤η ∧ η≤θ+10/(t:ℝ) ∧ |η|≤1/24 ∧ r=(t:ℝ)*saddleMean a η := by
  intro r
  let T := (t:ℝ)
  let U := θ+10/T
  let F := fun u : ℝ => T*saddleMean a u
  have hT : 0<T := by unfold T; positivity
  have hBig : 480≤T := by unfold T; exact_mod_cast ht
  have hθ₀ := abs_le.mp hθ
  have hL : θ≤U := le_add_of_nonneg_right (by positivity)
  have hU : U≤1/24 := by
    have h : 10/T≤1/48 := (div_le_iff₀ hT).mpr (by linarith only [hBig])
    unfold U
    linarith only [h,hθ₀.2]
  have hy := R36_signed_saddle_abs_le_five a θ ha ha' (by linarith only [hθ₀.2])
  have hy0 := R41_saddleMean_positive a θ ha (by linarith only [hθ₀.2])
  have hLower := R36_signed_mean_window_lower a θ U (by linarith only [hθ₀.1])
    (hU.trans (by norm_num)) hL
  have h₁ : F θ≤r := by
    unfold F r T
    push_cast
    nlinarith only [hy0]
  have h₂ : r≤F U := by
    have H := mul_le_mul_of_nonneg_right hLower hT.le
    have e : ((U-θ)/2)*T=5 := by unfold U; field_simp [hT.ne'] <;> ring
    rw [e] at H
    have H' := le_abs_self (saddleMean a θ)
    unfold T at H
    unfold F r T
    push_cast
    nlinarith only [H,hy,H']
  have hF : ContinuousOn F (Icc θ U) := by
    intro η hη
    exact ((R41_saddleMean_hasDerivAt_variance a η (hη.2.trans_lt (hU.trans_lt (by norm_num)))).const_mul T).continuousAt.continuousWithinAt
  obtain ⟨η,hη,hEq⟩ := intermediate_value_Icc hL hF ⟨h₁,h₂⟩
  exact ⟨η,hη.1,hη.2,abs_le.mpr ⟨by linarith only [hθ₀.1,hη.1],hη.2.trans hU⟩,hEq.symm⟩

theorem R36_signed_mgf_half (a θ : ℝ) (ha : 0≤a) (ha' : a≤3) (hθ : |θ|≤1/12) :
    (1/2:ℝ)≤(actionMGF a θ).toReal := by
  have hθ' := abs_le.mp hθ
  have hq : 0 < 1-θ := by linarith only [hθ'.2]
  rw [R36_actionMGF_real_split a θ (by linarith only [hθ'.2])]
  apply (le_div_iff₀ hq).mpr
  have ex : (3/4:ℝ)≤Real.exp (a*θ) := by
    have H := mul_le_mul_of_nonneg_left hθ'.1 ha
    linarith only [Real.add_one_le_exp (a*θ),H,ha']
  have h := mul_le_mul_of_nonneg_left ex (actionP_pos a).le
  unfold R36_bernoulliNormalizer
  nlinarith only [h,actionP_le_one a,hθ'.1]

#print axioms R36_predecessor_signed_saddle_exists
#print axioms R36_signed_mgf_half
end StrongMaximalEndpoint
