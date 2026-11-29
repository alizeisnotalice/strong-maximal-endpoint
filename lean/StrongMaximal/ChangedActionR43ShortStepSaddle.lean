import StrongMaximal.ChangedActionR36AdjacentSaddleGeometry

namespace StrongMaximalEndpoint
open Set

set_option maxHeartbeats 3400000 in
/-- A short spatial translation of a negative saddle on the actual preceding
layer admits an actual negative saddle, not just a fixed-tilt surrogate. -/
theorem R43_short_step_predecessor_signed_saddle (a q x T : ℝ)
    (hT : 0< T) (hq : 0< q) (hq' : q≤1/48)
    (hx : 4* |x| ≤ T*q) :
    ∃ q' : ℝ, q/2≤q' ∧ q'≤(3/2)*q ∧ |q'-q|≤2* |x| /T ∧
      T*saddleMean a (-q)+x=T*saddleMean a (-q') := by
  let d := 2* |x| /T
  let L := -q-d
  let U := -q+d
  let F := fun θ : ℝ => T*saddleMean a θ
  have hd : 0≤ d := by unfold d; positivity
  have hd' : d≤q/2 := by
    unfold d
    apply (div_le_iff₀ hT).mpr
    linarith only [hx]
  have hL : -(1/12:ℝ)≤L := by unfold L; linarith only [hq',hd']
  have hU : U≤1/12 := by unfold U; linarith only [hq,hq',hd']
  have hL' : L≤ -q := by unfold L; linarith only [hd]
  have hU' : -q≤ U := by unfold U; linarith only [hd]
  have hA := R36_signed_mean_window_lower a L (-q) hL (hU'.trans hU) hL'
  have hB := R36_signed_mean_window_lower a (-q) U (hL.trans hL') hU hU'
  have eL : T*((-q-L)/2)= |x| := by unfold L d; field_simp [hT.ne'] <;> ring
  have eU : T*((U-(-q))/2)= |x| := by unfold U d; field_simp [hT.ne'] <;> ring
  have hm₁ := mul_le_mul_of_nonneg_left hA hT.le
  have hm₂ := mul_le_mul_of_nonneg_left hB hT.le
  rw [eL] at hm₁
  rw [eU] at hm₂
  have hp : F L≤ F (-q)+x := by
    unfold F
    linarith only [hm₁,neg_abs_le x]
  have hp' : F (-q)+x≤ F U := by
    unfold F
    linarith only [hm₂,le_abs_self x]
  have hF : ContinuousOn F (Icc L U) := by
    intro θ hθ
    exact ((R41_saddleMean_hasDerivAt_variance a θ (hθ.2.trans_lt (hU.trans_lt (by norm_num)))).const_mul T).continuousAt.continuousWithinAt
  obtain ⟨θ,hθ,he⟩ := intermediate_value_Icc (hL'.trans hU') hF ⟨hp,hp'⟩
  have hθ₁ := hθ.1
  have hθ₂ := hθ.2
  change -q-d≤θ at hθ₁
  change θ≤ -q+d at hθ₂
  refine ⟨-θ,by linarith only [hθ₂,hd'],by linarith only [hθ₁,hd'],abs_le.mpr ⟨?_,?_⟩,?_⟩
  · change -d≤-θ-q
    linarith only [hθ₂]
  · change -θ-q≤d
    linarith only [hθ₁]
  · rw [neg_neg]
    exact he.symm

#print axioms R43_short_step_predecessor_signed_saddle
end StrongMaximalEndpoint
