import StrongMaximal.ChangedActionR36AdjacentSaddleGeometry
import StrongMaximal.ChangedActionR36LayerActionLead

namespace StrongMaximalEndpoint
open Set
open scoped ENNReal

theorem R36_action_likelihood_exponential (a θ r : ℝ) (t : ℕ) (hθ : θ<1) :
    (actionMGF a θ^t*weightExp (-θ*r)).toReal=
      Real.exp ((t:ℝ)*actionLogMGF a θ-θ*r) := by
  have hP : 0 < (actionMGF a θ).toReal :=
    ENNReal.toReal_pos (actionMGF_pos a θ hθ).ne' (actionMGF_ne_top a θ hθ)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,← Real.exp_log hP,← Real.exp_nat_mul]
  unfold weightExp
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),← Real.exp_add]
  unfold actionLogMGF actionMGF weightExp
  congr 1
  ring

theorem R36_predecessor_saddle_likelihood (a θ η r : ℝ) (t : ℕ)
    (ha : 0≤a) (ha' : a≤3) (hθ : |θ|≤1/12) (hθη : θ≤η) (hη : η<1)
    (hr : r=(t:ℝ)*saddleMean a η) :
    (actionMGF a η^t*weightExp (-η*r)).toReal≤
      2*(actionMGF a θ^(t+1)*weightExp (-θ*r)).toReal := by
  let T := (t:ℝ)
  let F := fun x => T*actionLogMGF a x-x*r
  have hd (x : ℝ) (hx : x∈Icc θ η) : HasDerivAt F (T*saddleMean a x-r) x := by
    have H := ((saddleMean_hasDerivAt a x (hx.2.trans_lt hη)).const_mul T).sub ((hasDerivAt_id x).mul_const r)
    convert H using 1
    · rfl
    · simp only [one_mul]
  have ho : AntitoneOn F (Icc θ η) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have h' := interior_subset hx
    rw [(hd x h').deriv,hr]
    have h := R36_saddle_mean_mono a (show x∈Iio 1 from h'.2.trans_lt hη) (show η∈Iio 1 from hη) h'.2
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left h (by unfold T; positivity))
  have H := Real.exp_le_exp.mpr (ho ⟨le_rfl,hθη⟩ ⟨hθη,le_rfl⟩ hθη)
  have ht : θ<1 := hθη.trans_lt hη
  change Real.exp (T*actionLogMGF a η-η*r)≤Real.exp (T*actionLogMGF a θ-θ*r) at H
  rw [← R36_action_likelihood_exponential a η r t hη,← R36_action_likelihood_exponential a θ r t ht] at H
  have hM := R36_signed_mgf_half a θ ha ha' hθ
  refine H.trans ?_
  let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hc : A≤2*(A*(actionMGF a θ).toReal) := by
    have H := mul_le_mul_of_nonneg_left hM hA
    nlinarith only [H]
  refine hc.trans_eq ?_
  unfold A
  rw [pow_succ]
  simp only [ENNReal.toReal_mul]
  ring

/-- The centered signed mean increment has its correct linear coefficient
and a uniform quadratic error on the entire signed band. -/
theorem R36_signed_saddle_mean_linear_error (a θ : ℝ) (ha : |a|≤3) (hθ : |θ|≤1/12) :
    |tiltedVariance a 0*θ-(saddleMean a θ-actionMean a)|≤43*θ^2 := by
  let S := Icc (min 0 θ) (max 0 θ)
  have hθ₀ := abs_le.mp hθ
  have hU : max 0 θ≤1/12 := max_le (by norm_num) hθ₀.2
  have h0S : (0:ℝ)∈S := ⟨min_le_left _ _,le_max_left _ _⟩
  have hθS : θ∈S := ⟨min_le_right _ _,le_max_right _ _⟩
  have hlt (x : ℝ) (hx : x∈S) : x<1 := hx.2.trans_lt (hU.trans_lt (by norm_num))
  have vdiff (x : ℝ) (hx : x∈S) : |tiltedVariance a x-tiltedVariance a 0|≤43*|x| := by
    have H := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y (hy : y∈S) => (R41_tiltedVariance_hasDerivAt_third a y (hlt y hy)).differentiableAt)
      (fun y (hy : y∈S) => by
        rw [(R41_tiltedVariance_hasDerivAt_third a y (hlt y hy)).deriv,Real.norm_eq_abs]
        exact tiltedThird_abs_le_43 a y ha (hy.2.trans hU))
      (convex_Icc _ _) h0S hx
    simpa only [Real.norm_eq_abs,sub_zero] using H
  let F := fun x => saddleMean a x-tiltedVariance a 0*x
  have hd (x : ℝ) (hx : x∈S) : HasDerivAt F (tiltedVariance a x-tiltedVariance a 0) x := by
    have H := (R41_saddleMean_hasDerivAt_variance a x (hlt x hx)).sub ((hasDerivAt_id x).const_mul (tiltedVariance a 0))
    convert H using 1
    · rfl
    · simp only [mul_one]
  have hdist (x : ℝ) (hx : x∈S) : |x|≤|θ| := by
    have h₀ : min 0 θ≤x := hx.1
    have h₁ : x ≤ max 0 θ := hx.2
    by_cases h : 0≤θ
    · rw [min_eq_left h] at h₀
      rw [max_eq_right h] at h₁
      rwa [abs_of_nonneg h₀,abs_of_nonneg h]
    · have h' := (lt_of_not_ge h).le
      rw [min_eq_right h'] at h₀
      rw [max_eq_left h'] at h₁
      rw [abs_of_nonpos h₁,abs_of_nonpos h']
      exact neg_le_neg h₀
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (hx : x∈S) => (hd x hx).differentiableAt)
    (fun x (hx : x∈S) => by
      rw [(hd x hx).deriv,Real.norm_eq_abs]
      exact (vdiff x hx).trans (mul_le_mul_of_nonneg_left (hdist x hx) (by norm_num)))
    (convex_Icc _ _) h0S hθS
  simp only [Real.norm_eq_abs,sub_zero] at H
  have he : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
  have e : F θ-F 0= -(tiltedVariance a 0*θ-(saddleMean a θ-actionMean a)) := by unfold F; rw [he]; ring
  rw [e,abs_neg,show (43:ℝ)*|θ| * |θ|=43*θ^2 by rw [← sq_abs θ]; ring] at H
  exact H

#print axioms R36_predecessor_saddle_likelihood
#print axioms R36_signed_saddle_mean_linear_error
end StrongMaximalEndpoint
