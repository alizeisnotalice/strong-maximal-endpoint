import StrongMaximal.ChangedActionLeftConvolution

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal

theorem R41_realDensityConv_split_left {f g : ℝ→ℝ}
    (hfI : Integrable f) (hgI : Integrable g) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    {A B : ℝ} (hA : ∀ x, f x ≤ A) (hB : ∀ x, g x ≤ B) (x : ℝ) :
    R41_realDensityConv f g (-x) ≤
      B*(∫ y in Iic (-x/2), f y) + A*(∫ y in Iic (-x/2), g y) := by
  let S := Iic (-x/2)
  let F := S.indicator f
  let G := S.indicator g
  have hS : MeasurableSet S := measurableSet_Iic
  have hF : Integrable F := hfI.indicator hS
  have hG : Integrable G := hgI.indicator hS
  have hGh : Integrable (fun y => G (-x-y)) := by
    have hm := (measurePreserving_add_left (volume:Measure ℝ) (-x)).integrable_comp_of_integrable hG
    have hn := (Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable hm
    simp only [sub_eq_add_neg]
    exact hn
  have hI := R41_realDensityConv_integrable hfI hg (B:=B)
    (fun y => by rw [Real.norm_of_nonneg (hg0 y)]; exact hB y) (-x)
  have hA0 := (hf0 0).trans (hA 0)
  have hB0 := (hg0 0).trans (hB 0)
  have hPoint (y : ℝ) : f y*g (-x-y) ≤ B*F y+A*G (-x-y) := by
    by_cases hy : y ∈ S
    · have H := mul_le_mul_of_nonneg_left (hB (-x-y)) (hf0 y)
      have hg' : 0 ≤ G (-x-y) := by
        by_cases h : -x-y ∈ S
        · rw [show G (-x-y)=g (-x-y) from indicator_of_mem h _]; exact hg0 _
        · rw [show G (-x-y)=0 from indicator_of_notMem h _]
      rw [show F y=f y from indicator_of_mem hy _]
      nlinarith only [H,mul_nonneg hA0 hg']
    · have hyy : y > -x/2 := lt_of_not_ge hy
      have hy' : -x-y ∈ S := by change -x-y ≤ -x/2; linarith
      have H := mul_le_mul_of_nonneg_right (hA y) (hg0 (-x-y))
      rw [show F y=0 from indicator_of_notMem hy _,show G (-x-y)=g (-x-y) from indicator_of_mem hy' _,
        mul_zero,zero_add]
      exact H
  refine (integral_mono hI ((hF.const_mul B).add (hGh.const_mul A)) hPoint).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hF.const_mul B) (hGh.const_mul A),integral_const_mul,integral_const_mul,
    integral_sub_left_eq_self G volume (-x),integral_indicator hS,integral_indicator hS]

theorem R41_setIntegral_actualCenteredDensity (a θ : ℝ) {k : ℕ} (hk : 0 < k) (hθ : θ < 1)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ x in S, actualCenteredTiltedDensity a θ k x) = (centeredTiltedSum a θ (k+1) S).toReal := by
  rw [centeredTiltedSum_actual_density a θ hk hθ, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal (R41_actualCenteredDensity_integrable a θ hk hθ).integrableOn
      (Eventually.of_forall (R41_actualCenteredDensity_nonneg a θ k hθ))]
  exact (ENNReal.toReal_ofReal (integral_nonneg (R41_actualCenteredDensity_nonneg a θ k hθ))).symm

#print axioms R41_realDensityConv_split_left
#print axioms R41_setIntegral_actualCenteredDensity
end StrongMaximalEndpoint
