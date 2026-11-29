import StrongMaximal.ChangedActionR36AdjacentSaddleGeometry

namespace StrongMaximalEndpoint
open Set

/-- Obtain both actual signed saddles from a physical spatial state. Their
displacements retain the explicit predecessor 10/t allowance. -/
theorem R36_tube_state_saddles (a y : ℝ) (t : ℕ)
    (ht : 960≤t) (ha : 0≤a) (ha3 : a≤3)
    (hy : |y-saddleMean a 0|≤1/192) :
    let r := ((t+1:ℕ):ℝ)*y
    ∃ θ η : ℝ, y=saddleMean a θ ∧ r=(t:ℝ)*saddleMean a η ∧
      |θ|≤2*|y-saddleMean a 0| ∧ |η|≤2*|y-saddleMean a 0|+10/(t:ℝ) ∧
      |θ|≤1/48 ∧ |η|≤1/32 ∧ θ≤η ∧
      ∀ ℓ : ℝ, |saddleMean a η-ℓ|≤|y-ℓ|+5/(t:ℝ) := by
  intro r
  let e := 2*|y-saddleMean a 0|
  have he : 0≤e := by unfold e; positivity
  have he' : e≤1/96 := by unfold e; linarith only [hy]
  have hlow := R36_signed_mean_window_lower a (-e) 0
    (by linarith only [he']) (by norm_num) (by linarith only [he])
  have hhigh := R36_signed_mean_window_lower a 0 e
    (by norm_num) (by linarith only [he']) he
  have hCont : ContinuousOn (saddleMean a) (Icc (-e) e) := by
    intro x hx
    have hxx : x<1 := hx.2.trans_lt (he'.trans_lt (by norm_num))
    exact (R41_saddleMean_hasDerivAt_variance a x hxx).continuousAt.continuousWithinAt
  have ha₁ : saddleMean a (-e)≤y := by
    unfold e at hlow
    linarith only [hlow,neg_abs_le (y-saddleMean a 0)]
  have ha₂ : y≤ saddleMean a e := by
    unfold e at hhigh
    linarith only [hhigh,le_abs_self (y-saddleMean a 0)]
  obtain ⟨θ,hθ,hY⟩ := intermediate_value_Icc (show -e≤e by linarith only [he]) hCont ⟨ha₁,ha₂⟩
  have hθe : |θ|≤e := abs_le.mpr hθ
  have hθ₁ : |θ|≤1/48 := hθe.trans (he'.trans (by norm_num))
  obtain ⟨η,hθη,hηθ,_,hr⟩ := R36_predecessor_signed_saddle_exists a θ t (by omega) ha ha3 hθ₁
  have hT : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hT' : (960:ℝ)≤(t:ℝ) := by exact_mod_cast ht
  have hηe : |η|≤e+10/(t:ℝ) := by
    have i := abs_le.mp hθe
    have hN : 0≤10/(t:ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith only [i.1,hθη,hN],by linarith only [i.2,hηθ]⟩
  have hη₁ : |η|≤1/32 := by
    have h := (div_le_iff₀ hT).2 (show 10≤(1/96:ℝ)*(t:ℝ) by linarith only [hT'])
    exact hηe.trans (by linarith only [h,he'])
  have hr' : r=(t:ℝ)*saddleMean a η := by unfold r; rw [← hY]; exact hr
  refine ⟨θ,η,hY.symm,hr',hθe,hηe,hθ₁,hη₁,hθη,?_⟩
  intro ℓ
  have hηy : saddleMean a η-y=y/(t:ℝ) := by
    apply (eq_div_iff hT.ne').2
    unfold r at hr'
    push_cast at hr'
    nlinarith only [hr']
  have hy5 : |y|≤5 := by
    rw [← hY]
    exact R36_signed_saddle_abs_le_five a θ ha ha3 ((le_abs_self θ).trans (hθ₁.trans (by norm_num)))
  rw [show saddleMean a η-ℓ=(saddleMean a η-y)+(y-ℓ) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [hηy,abs_div,abs_of_pos hT]
  exact (add_le_add (div_le_div_of_nonneg_right hy5 hT.le) le_rfl).trans_eq (add_comm _ _)

#print axioms R36_tube_state_saddles
end StrongMaximalEndpoint
