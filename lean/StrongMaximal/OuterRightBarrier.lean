import StrongMaximal.UpperSupersolution
import StrongMaximal.AdaptiveMGF

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The optimized exponential moment in the manuscript, before taking its
Legendre envelope. The action set is exactly the finite c >= 0 set. -/
noncomputable def optimalActionMGF (θ : ℝ) : ℝ≥0∞ :=
  ⨆ a : ℝ, ⨆ (_ : 0 ≤ a), ∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂incrementLaw a

/-- Round 34/formula (5), on the full admissible tilt range [1/N,1). -/
noncomputable def outerRightBarrier (N t : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ θ : ℝ, ⨅ (_ : 1/(N:ℝ) ≤ θ), ⨅ (_ : θ < 1),
    ENNReal.ofReal (Real.exp (-θ*x)) * optimalActionMGF θ ^ t

theorem optimalActionMGF_le {θ : ℝ} (hθ : θ < 1) :
    optimalActionMGF θ ≤ 2 * ENNReal.ofReal ((1-θ)⁻¹) := by
  unfold optimalActionMGF
  refine iSup_le fun a => iSup_le fun ha => ?_
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂((2 : ℝ≥0∞) • expMeasure 1) :=
      lintegral_mono_fn' (incrementLaw_le_two_exp ha) (fun _ => le_rfl)
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul, expOne_mgf hθ]

theorem quantileLog_mgf_le_optimal {r θ : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (θ * quantileLog r u)) ∂unitRankUniform)
      ≤ optimalActionMGF θ := by
  obtain ⟨a,ha,he⟩ := quantile_logLaw hr hr1
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (θ*z))) := by fun_prop
  rw [← lintegral_map hm (measurable_quantileLog r), he]
  exact le_iSup_of_le a (le_iSup (fun _ : 0 ≤ a =>
    ∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂incrementLaw a) ha)

/-- Exact global one-step right-barrier estimate, for every spatial state,
time, dimension, and actual action. The coarse numeric error is zero. -/
theorem outerRightBarrier_step (N t : ℕ) (x r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    residualKernel r (outerRightBarrier N t) x ≤ outerRightBarrier N (t+1) x := by
  unfold outerRightBarrier
  refine le_iInf fun θ => le_iInf fun hθ0 => le_iInf fun hθ1 => ?_
  let M := optimalActionMGF θ
  have hb (y : ℝ) : outerRightBarrier N t y ≤ ENNReal.ofReal (Real.exp (-θ*y)) * M^t :=
    iInf_le_of_le θ (iInf_le_of_le hθ0 (iInf_le _ hθ1))
  have hm : Measurable (fun u : ℝ =>
      ENNReal.ofReal (Real.exp (θ*quantileLog r u))) :=
    (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (θ*z)))).comp
      (measurable_quantileLog r)
  have hp (u : ℝ) :
      ENNReal.ofReal (Real.exp (-θ*(x-quantileLog r u))) * M^t =
      (ENNReal.ofReal (Real.exp (-θ*x)) * M^t) *
        ENNReal.ofReal (Real.exp (θ*quantileLog r u)) := by
    rw [show -θ*(x-quantileLog r u) = -θ*x+θ*quantileLog r u by ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ac_rfl
  change residualKernel r (outerRightBarrier N t) x ≤
    ENNReal.ofReal (Real.exp (-θ*x)) * M ^ (t+1)
  calc
    _ ≤ ∫⁻ u, (ENNReal.ofReal (Real.exp (-θ*x)) * M^t) *
        ENNReal.ofReal (Real.exp (θ*quantileLog r u)) ∂unitRankUniform := by
      apply lintegral_mono
      intro u
      exact (hb (x-quantileLog r u)).trans_eq (hp u)
    _ = (ENNReal.ofReal (Real.exp (-θ*x)) * M^t) *
          (∫⁻ u, ENNReal.ofReal (Real.exp (θ*quantileLog r u)) ∂unitRankUniform) :=
      lintegral_const_mul _ hm
    _ ≤ _ := by
      rw [pow_succ, ← mul_assoc]
      gcongr
      exact quantileLog_mgf_le_optimal hr hr1

theorem upperPayoffModel_le_outerRight_zero (N : ℕ) (x : ℝ) :
    upperPayoffModel N x ≤ outerRightBarrier N 0 x := by
  unfold outerRightBarrier
  refine le_iInf fun θ => le_iInf fun hθ0 => le_iInf fun hθ1 => ?_
  rw [pow_zero, mul_one]
  unfold upperPayoffModel
  apply ENNReal.ofReal_le_ofReal
  split_ifs with hx
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ1.le) hx.le]
  · have hneg : 0 ≤ -x := neg_nonneg.mpr (le_of_not_gt hx)
    have hm := mul_le_mul_of_nonneg_right hθ0 hneg
    calc
      1-x/(N:ℝ) ≤ 1+(-θ*x) := by rw [div_eq_mul_inv]; rw [one_div] at hm; nlinarith
      _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _

theorem outerRightBarrier_supersolution (N : ℕ) :
    rankActionSupersolution (outerRightBarrier N) :=
  fun t x r hr hr1 => outerRightBarrier_step N t x r hr hr1

#print axioms optimalActionMGF_le
#print axioms outerRightBarrier_step
#print axioms upperPayoffModel_le_outerRight_zero
#print axioms outerRightBarrier_supersolution
end StrongMaximalEndpoint
