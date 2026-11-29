import StrongMaximal.TiltedPayoffPhysical
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped Topology ENNReal

set_option maxHeartbeats 1200000 in
private theorem kernelHasDeriv {w f f' : ℝ → ℝ} (hw : Integrable w)
    (hF : Continuous f) (hF' : Continuous f')
    (hD : ∀ x, HasDerivAt f (f' x) x) (B C : ℝ)
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |f' x| ≤ C) (x : ℝ) :
    HasDerivAt (fun y => ∫ u : ℝ, w u * f (y-u))
      (∫ u : ℝ, w u * f' (x-u)) x := by
  have hm (g : ℝ → ℝ) (hg : Continuous g) (y : ℝ) :
      AEStronglyMeasurable (fun u : ℝ => w u * g (y-u)) :=
    hw.aestronglyMeasurable.mul (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hInt : Integrable (fun u : ℝ => w u * f (x-u)) := by
    refine (hw.norm.mul_const B).mono' (hm f hF x) (Eventually.of_forall fun u => ?_)
    rw [norm_mul,Real.norm_eq_abs (f _)]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=(volume:Measure ℝ)) (s:=univ) (F:=fun y u : ℝ => w u*f (y-u)) (F':=fun y u : ℝ => w u*f' (y-u)) (x₀:=x)
    (bound:=fun u => ‖w u‖ * C) univ_mem (Eventually.of_forall (hm f hF))
    hInt (hm f' hF' x) ?_ (hw.norm.mul_const C) ?_).2
  · exact Eventually.of_forall fun u y _ => by
      rw [norm_mul,Real.norm_eq_abs (f' _)]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact Eventually.of_forall fun u y _ => by
      have h := ((hD (y-u)).comp y ((hasDerivAt_id y).sub_const u)).const_mul (w u)
      simpa [Function.comp_def] using h

theorem iteratedDeriv_integrable_kernel {w f : ℝ → ℝ} (hw : Integrable w)
    (n : ℕ) (hf : ContDiff ℝ n f) (B : ℕ → ℝ)
    (hB : ∀ j ≤ n, ∀ x, |iteratedDeriv j f x| ≤ B j) :
    ∀ j ≤ n, iteratedDeriv j (fun x => ∫ u : ℝ, w u*f (x-u)) =
      fun x => ∫ u : ℝ, w u*iteratedDeriv j f (x-u) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hj' : j ≤ n := by omega
    have hc (k : ℕ) (hk : k ≤ n) : Continuous (iteratedDeriv k f) :=
      hf.continuous_iteratedDeriv k (by exact_mod_cast hk)
    rw [iteratedDeriv_succ,ih hj']
    funext x
    refine (kernelHasDeriv hw (hc j hj') (hc (j+1) hj) ?_ (B j) (B (j+1))
       (hB j hj') (hB (j+1) hj) x).deriv
    intro y
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast (show j < n by omega)) y).hasDerivAt

theorem contDiff_integrable_kernel {w f : ℝ → ℝ} (hw : Integrable w)
    (n : ℕ) (hf : ContDiff ℝ n f) (B : ℕ → ℝ)
    (hB : ∀ j ≤ n, ∀ x, |iteratedDeriv j f x| ≤ B j) :
    ContDiff ℝ n (fun x => ∫ u : ℝ, w u*f (x-u)) := by
  have hc (k : ℕ) (hk : k ≤ n) : Continuous (iteratedDeriv k f) :=
    hf.continuous_iteratedDeriv k (by exact_mod_cast hk)
  apply contDiff_nat_iff_iteratedDeriv.2
  constructor
  · intro j hj
    rw [iteratedDeriv_integrable_kernel hw n hf B hB j hj]
    apply continuous_iff_continuousAt.mpr
    intro x
    refine continuousAt_of_dominated (F:=fun y u : ℝ => w u*iteratedDeriv j f (y-u)) (bound:=fun u => ‖w u‖*B j) ?_ ?_ (hw.norm.mul_const _) ?_
    · exact Eventually.of_forall fun y => hw.aestronglyMeasurable.mul
        ((hc j hj).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => Eventually.of_forall fun u => by
        rw [norm_mul,Real.norm_eq_abs (iteratedDeriv j f _)]
        exact mul_le_mul_of_nonneg_left (hB j hj _) (norm_nonneg _)
    · exact Eventually.of_forall fun u => (continuous_const.mul
        ((hc j hj).comp (continuous_id.sub continuous_const))).continuousAt
  · intro m hm
    have hm' := hm
    rw [iteratedDeriv_integrable_kernel hw n hf B hB m hm'.le]
    intro x
    refine (kernelHasDeriv hw (hc m hm'.le) (hc (m+1) hm') ?_ (B m) (B (m+1))
      (hB m hm'.le) (hB (m+1) hm') x).differentiableAt
    intro y
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv m (by exact_mod_cast hm') y).hasDerivAt

#print axioms iteratedDeriv_integrable_kernel
#print axioms contDiff_integrable_kernel
end StrongMaximalEndpoint
