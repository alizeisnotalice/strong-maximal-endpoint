import StrongMaximal.ChangedActionTiltOuterTime
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter
open scoped ContDiff

noncomputable def R41_outerInvSquare : ℝ→ℝ :=
  {u : ℝ | 1 < |u|}.indicator fun u => |u|⁻¹^2

theorem R41_outerInvSquare_nonneg (u : ℝ) : 0≤R41_outerInvSquare u := by
  unfold R41_outerInvSquare
  by_cases hu : u∈{u : ℝ | 1 < |u|}
  · rw [indicator_of_mem hu]; positivity
  · rw [indicator_of_notMem hu]

theorem R41_outerInvSquare_integrable : Integrable R41_outerInvSquare := by
  let D := {u : ℝ | 1 < |u|}
  let f := fun u : ℝ => |u|⁻¹^2
  have hD : MeasurableSet D := measurableSet_lt measurable_const (by fun_prop : Measurable (fun u : ℝ => |u|))
  have hpos' := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (by norm_num : (0:ℝ)<1)
  have hpos : IntegrableOn f (Ioi 1) := by
    refine hpos'.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0<x := by have h : 1<x := hx; linarith
    unfold f
    rw [abs_of_pos hx0]
    change x^(-2:ℝ)=x⁻¹^2
    rw [Real.rpow_neg hx0.le, inv_pow, show (2:ℝ)=((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hneg : IntegrableOn f (Iio (-1)) := by
    rw [← (Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [Function.comp_def,neg_preimage,neg_Iio,neg_neg,f,abs_neg] using hpos
  have hpart : D = Iio (-1) ∪ Ioi 1 := by
    ext x
    simp only [D,mem_ofPred_eq,mem_union,mem_Iio,mem_Ioi]
    rw [lt_abs]
    constructor
    · intro h; rcases h with h|h
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · intro h; rcases h with h|h
      · exact Or.inr (by linarith)
      · exact Or.inl h
  unfold R41_outerInvSquare
  apply IntegrableOn.integrable_indicator _ hD
  rw [hpart]
  exact hneg.union hpos

/-- The exact derivatives of the Fourier kernels have a common L¹ majorant
for all tilts in a neighborhood of every interior point. -/
theorem R41_fourier_parameter_majorant (t k : ℕ) (ht : k+12≤t) :
    ∃ G : ℝ→ℝ, Integrable G ∧
      ∀ (a θ u : ℝ) (j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → j≤3 →
      |u|^k*‖iteratedDeriv j (fun η => (R41_trueCenteredFactor a η u)^t) θ‖≤G u := by
  obtain ⟨M,hM,hLow⟩ := R41_actual_power_direct_all
  obtain ⟨C,hC,hHigh⟩ := R41_actual_power_outer_weighted
  have hM0 : 0≤M := by linarith
  let m := t-4
  let n := t-(k+12)
  have hm : 0 < m := by unfold m; omega
  have ht' : m+4=t := by unfold m; omega
  have hn : (n+k+8)+4=t := by unfold n; omega
  let B := R41_powerTailConstant C t n
  let G := fun x => 5*R41_n_gaussianWeight M m k x+B*R41_outerInvSquare x
  have hB : 0≤B := by
    have hC0 : 0≤C := by linarith
    unfold B R41_powerTailConstant
    positivity
  have hP (u : ℝ) : 0≤R41_n_gaussianWeight M m k u := by
    unfold R41_n_gaussianWeight
    positivity
  refine ⟨G,((R41_n_gaussianWeight_integral hM0 hm k).1.const_mul 5).add
    (R41_outerInvSquare_integrable.const_mul B),?_⟩
  intro a θ u j ha hθ0 hθ1 hj
  by_cases hu : |u|≤1
  · have h := hLow a θ u m j ha hθ0 hθ1 hu hj
    rw [ht'] at h
    have hh := mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg u) k)
    have hL : |u|^k*‖iteratedDeriv j (fun η => (R41_trueCenteredFactor a η u)^t) θ‖≤
        5*R41_n_gaussianWeight M m k u := by
      unfold R41_n_gaussianWeight
      convert hh using 1
      ring
    change _≤5*R41_n_gaussianWeight M m k u+B*R41_outerInvSquare u
    linarith only [hL,mul_nonneg hB (R41_outerInvSquare_nonneg u)]
  · have hgt : 1 < |u| := lt_of_not_ge hu
    have h := hHigh a θ u n k j ha hθ0 hθ1 hgt.le hj
    dsimp only at h
    rw [hn] at h
    have hH : |u|^k*‖iteratedDeriv j (fun η => (R41_trueCenteredFactor a η u)^t) θ‖≤
        B*R41_outerInvSquare u := by
      unfold R41_outerInvSquare
      rw [indicator_of_mem (show u∈{x:ℝ | 1 < |x|} from hgt)]
      exact h
    change _≤5*R41_n_gaussianWeight M m k u+B*R41_outerInvSquare u
    linarith only [hH,hP u]

#print axioms R41_fourier_parameter_majorant
end StrongMaximalEndpoint
