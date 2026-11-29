import StrongMaximal.ChangedActionDoobExponential

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology

theorem R41_taylor_two_on_interval {f : ℝ→ℝ} {l r b x B : ℝ}
    (hb : b∈Icc l r) (hx : x∈Icc l r) (hB : 0≤B)
    (hC : ∀ u∈Icc l r, ContDiffAt ℝ 3 f u)
    (h3 : ∀ u∈Icc l r, |iteratedDeriv 3 f u|≤B) :
    |f x-(f b+deriv f b*(x-b)+iteratedDeriv 2 f b/2*(x-b)^2)|≤B/6*|x-b|^3 := by
  by_cases h : b=x
  · subst x; simp
  have hsub : uIcc b x⊆Icc l r := uIcc_subset_Icc hb hx
  have hfC : ContDiffOn ℝ 3 f (uIcc b x) :=
    fun u hu => (hC u (hsub hu)).contDiffWithinAt
  have ef (j : ℕ) (hj : j≤2) :
      iteratedDerivWithin j f (uIcc b x) b = iteratedDeriv j f b :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
      ((hC b hb).of_le (by exact_mod_cast (hj.trans (by decide : (2:ℕ)≤3)))) left_mem_uIcc
  have hp : taylorWithinEval f 2 (uIcc b x) b x =
      f b+deriv f b*(x-b)+iteratedDeriv 2 f b/2*(x-b)^2 := by
    change taylorWithinEval f (1+1) (uIcc b x) b x=_
    rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,
      ef 1 (by decide),ef 2 (by decide),iteratedDeriv_one]
    norm_num [smul_eq_mul,Nat.factorial]
    ring
  obtain ⟨u,hu,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) h hfC
  rw [← hp,he,abs_div,abs_mul,abs_pow]
  norm_num [Nat.factorial]
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h3 u (hsub (uIoo_subset_uIcc_self hu)))
    (by norm_num)) (pow_nonneg (abs_nonneg _) _)

theorem R41_phase_tail_scalar (T θ : ℝ) (hT : 0<T) (hθ : 0<θ)
    (hs : 1≤T*θ) (hwidth : 1≤T*θ^2) :
    (1+T*θ)*θ^2*Real.exp (-(T*θ)/32) ≤ (12*32^3)*θ^4 := by
  let x := T*θ
  have hx : 0<x := mul_pos hT hθ
  have h := (div_le_iff₀ (by norm_num : (0:ℝ)<(3:ℕ).factorial)).mp
    (Real.pow_div_factorial_le_exp (x:=x/32) (by positivity) 3)
  norm_num [Nat.factorial] at h
  have hM : x^3≤(6*32^3)*Real.exp (x/32) := by nlinarith only [h]
  have hE : x^3*Real.exp (-(x/32))≤6*32^3 := by
    have H := mul_le_mul_of_nonneg_right hM (Real.exp_nonneg (-(x/32)))
    rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at H
    exact H
  have hw : 1≤x*θ := by unfold x; nlinarith only [hwidth]
  have hw2 : 1≤x^2*θ^2 := by
    have H := pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) hw 2
    norm_num [mul_pow] at H
    exact H
  have h1 : (1+x)≤2*x := by linarith
  change (1+x)*θ^2*Real.exp (-x/32)≤_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg θ))
    (Real.exp_nonneg _)).trans ?_
  have hpos := sq_pos_of_pos hx
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [neg_div]
  have h24 := mul_le_mul_of_nonneg_left hE (show 0≤2*θ^2 by positivity)
  have hw' := mul_le_mul_of_nonneg_left hw2 (show 0≤(12*32^3)*θ^2 by positivity)
  nlinarith only [h24,hw']

#print axioms R41_taylor_two_on_interval
#print axioms R41_phase_tail_scalar
end StrongMaximalEndpoint
