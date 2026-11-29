import StrongMaximal.ChangedActionR43SignedMoments
import StrongMaximal.ChangedActionR36PhysicalTubeScale

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology

/-- Differentiation under the fixed-tilt signed convolution, using the
absolute integrable weight rather than falsely making it a probability. -/
theorem R43_signed_left_convolution_derivative (N : ℕ) (q x C B : ℝ)
    (hq : 0<q) (hC : 0≤C) (hB : 0≤B) (g G : ℝ→ℝ)
    (hg : Continuous g) (hG : Continuous G)
    (hDeriv : ∀ y, HasDerivAt g (G y) y)
    (hM : ∀ y, |g y|≤C) (hD : ∀ y, |G y|≤B) :
    HasDerivAt (fun y => ∫ u : ℝ in Ioi 0,R43_signedLeftWeight N q u*g (y-u))
      (∫ u : ℝ in Ioi 0,R43_signedLeftWeight N q u*G (x-u)) x := by
  let ν := (volume:Measure ℝ).restrict (Ioi 0)
  let W := R43_signedLeftWeight N q
  let F := fun (y u : ℝ) => W u*g (y-u)
  let D := fun (y u : ℝ) => W u*G (y-u)
  have hW : Continuous W := by unfold W R43_signedLeftWeight; fun_prop
  have hWi : Integrable (fun u => |W u|) ν := by
    have H := (R43_signedLeft_abs_moment N 0 hq).1
    simpa only [pow_zero,one_mul,W,ν,IntegrableOn] using H
  have hF (y : ℝ) : Continuous (F y) := hW.mul (hg.comp (by fun_prop))
  have hD' (y : ℝ) : Continuous (D y) := hW.mul (hG.comp (by fun_prop))
  have hI : Integrable (F x) ν := by
    refine (hWi.mul_const C).mono' (hF x).aestronglyMeasurable ?_
    filter_upwards with u
    unfold F
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=ν) (F:=F) (F':=D) (bound:=fun u => |W u| *B) (univ_mem : (univ:Set ℝ)∈𝓝 x)
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable) hI (hD' x).aestronglyMeasurable
    (Eventually.of_forall fun u y _ => by
      unfold D
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)) (hWi.mul_const B)
    (Eventually.of_forall fun u y _ => ((hDeriv (y-u)).comp_sub_const y u).const_mul (W u))).2

#print axioms R43_signed_left_convolution_derivative
end StrongMaximalEndpoint
