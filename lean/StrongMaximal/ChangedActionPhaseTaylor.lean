import StrongMaximal.ChangedActionDoob

open MeasureTheory Set
namespace StrongMaximalEndpoint

/-- Global signed quadratic remainder, without replacing the negative part by
a potentially large exponential of its absolute value. -/
theorem R41_exp_quadratic_upper (x : ℝ) :
    Real.exp x ≤ 1+x + x^2*Real.exp (max 0 x)/2 := by
  by_cases hx : x=0
  · subst x; norm_num
  have hc : ContDiff ℝ 2 Real.exp := Real.contDiff_exp
  have hr : iteratedDeriv 2 Real.exp = Real.exp := by
    change iteratedDeriv (1+1) Real.exp = Real.exp
    rw [iteratedDeriv_succ,iteratedDeriv_one,Real.deriv_exp,Real.deriv_exp]
  have hp : taylorWithinEval Real.exp 1 (uIcc 0 x) 0 x = 1+x := by
    rw [taylorWithinEval_succ,taylor_within_zero_eval]
    have he : iteratedDerivWithin 1 Real.exp (uIcc 0 x) 0 = iteratedDeriv 1 Real.exp 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx))
        (hc.of_le (by norm_num)).contDiffAt left_mem_uIcc
    rw [he,iteratedDeriv_one,Real.deriv_exp,Real.exp_zero]
    norm_num [smul_eq_mul]
  obtain ⟨z,hz,he⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) (Ne.symm hx) hc.contDiffOn
  rw [hp,hr] at he
  have hz' : z ≤ max 0 x := (uIoo_subset_uIcc_self hz).2
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz') (sq_nonneg x)
  norm_num [Nat.factorial] at he
  linarith only [he,hh]

/-- Reduce the Jensen defect to one weighted second moment centered at any
constant; the center need not be the mean. -/
theorem R41_phase_jensen_defect {α : Type*} [MeasurableSpace α]
    (νlaw : Measure α) [IsProbabilityMeasure νlaw] (f : α → ℝ) (b : ℝ)
    (hf : Integrable f νlaw) (hE : Integrable (fun z => Real.exp (f z-b)) νlaw)
    (hR : Integrable (fun z => (f z-b)^2*Real.exp (max 0 (f z-b))/2) νlaw) :
    Real.log (∫ z, Real.exp (f z) ∂νlaw) - ∫ z, f z ∂νlaw ≤
      ∫ z, (f z-b)^2*Real.exp (max 0 (f z-b))/2 ∂νlaw := by
  let D := fun z => f z-b
  let R := fun z => (D z)^2*Real.exp (max 0 (D z))/2
  let M := ∫ z, Real.exp (D z) ∂νlaw
  have hD : Integrable D νlaw := hf.sub (integrable_const _)
  have hMP : 0 < M := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos (D z)).le) hE).2
    have hs : Function.support (fun z => Real.exp (D z)) = Set.univ := by
      ext z
      simp [Function.mem_support, (Real.exp_pos (D z)).ne']
    rw [hs,measure_univ]
    exact zero_lt_one
  have hdec : (∫ z, D z ∂νlaw) = (∫ z, f z ∂νlaw)-b := by
    unfold D
    rw [integral_sub hf (integrable_const _),integral_const]
    simp
  have hshift : (∫ z, Real.exp (f z) ∂νlaw) = Real.exp b*M := by
    have heq : (fun z => Real.exp (f z)) = fun z => Real.exp b*Real.exp (D z) := by
      funext z
      rw [← Real.exp_add, show b + D z = f z by unfold D; ring]
    rw [heq,integral_const_mul]
  have hm : M ≤ 1+(∫ z, D z ∂νlaw)+(∫ z, R z ∂νlaw) := by
    have h1 : Integrable (fun _ : α => (1:ℝ)) νlaw := integrable_const _
    have h1D : Integrable (fun z => 1+D z) νlaw := h1.add hD
    have hR' : Integrable R νlaw := hR
    have hsum : Integrable (fun z => 1+D z+R z) νlaw := h1D.add hR'
    have H := integral_mono hE hsum (fun z => R41_exp_quadratic_upper (D z))
    exact H.trans_eq (by rw [integral_add h1D hR',integral_add h1 hD,integral_const]; simp)
  rw [hshift, Real.log_mul (Real.exp_pos b).ne' hMP.ne', Real.log_exp]
  have hb := Real.log_le_sub_one_of_pos hMP
  change b+Real.log M-(∫ z, f z ∂νlaw) ≤ ∫ z, R z ∂νlaw
  linarith only [hb,hm,hdec]

#print axioms R41_exp_quadratic_upper
#print axioms R41_phase_jensen_defect

theorem R41_square_exp_decay_le {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    x^2*Real.exp (-d*x) ≤ 2/d^2 := by
  have h := Real.pow_div_factorial_le_exp (x := d*x) (mul_nonneg hd.le hx) 2
  have h' : (d*x)^2 ≤ 2*Real.exp (d*x) := by
    norm_num [Nat.factorial] at h
    linarith only [h]
  rw [show -d*x=-(d*x) by ring,Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hd 2)).mpr
  nlinarith only [h']

/-- The long-jump scalar error is uniformly of order θ⁴, not merely
pointwise little-o along a particular sequence of tilts. -/
theorem R41_phase_large_jump {t θ B q : ℝ}
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hq : 0 < q) (hgate : B*θ^2 ≤ q/2) :
    t^2*θ^6*Real.exp (B*t*θ^3-q*t*θ) ≤ (8/q^2)*θ^4 := by
  let x := t*θ
  let d := q/2
  have hx : 0 ≤ x := mul_nonneg ht hθ
  have hd : 0 < d := by dsimp [d]; positivity
  have hh := mul_le_mul_of_nonneg_right hgate hx
  have hE : Real.exp (B*t*θ^3-q*t*θ) ≤ Real.exp (-d*x) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = (B*θ^2)*x-q*x := by unfold x; ring
      _ ≤ _ := by dsimp [d]; linarith only [hh]
  calc
    _ ≤ t^2*θ^6*Real.exp (-d*x) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (x^2*Real.exp (-d*x))*θ^4 := by unfold x; ring
    _ ≤ (2/d^2)*θ^4 := mul_le_mul_of_nonneg_right (R41_square_exp_decay_le hx hd)
      (by positivity)
    _ = _ := by unfold d; ring

#print axioms R41_phase_large_jump
end StrongMaximalEndpoint
