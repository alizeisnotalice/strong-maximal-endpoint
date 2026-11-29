import StrongMaximal.ChangedActionPoissonUnroll
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal MeasureTheory

theorem R36_integrable_compact_test {g F : ℝ → ℝ}
    (hg : Measurable g) (hF : Measurable F) {L R C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hB : ∀ r, |F r| ≤ L) (hT : ∀ r > R, F r=0)
    (hg0 : ∀ r < 0, g r = 0) (hgB : ∀ r ∈ Icc 0 R, |g r| ≤ C) :
    Integrable (fun r => g r*F r) := by
  let H := (Icc (0:ℝ) R).indicator (fun _ : ℝ => C*L)
  have hH : Integrable H := by
    apply IntegrableOn.integrable_indicator
    · exact integrable_const _
    · exact measurableSet_Icc
  refine hH.mono' (hg.mul hF).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ Icc 0 R
  · rw [Real.norm_eq_abs, abs_mul, show H r = C*L from indicator_of_mem hr _]
    exact mul_le_mul (hgB r hr) (hB r) (abs_nonneg _) hC
  · rw [show H r = 0 from indicator_of_notMem hr _]
    by_cases hx : r < 0
    · simp [hg0 r hx]
    · have hy : R < r := lt_of_not_ge fun h => hr ⟨le_of_not_gt hx,h⟩
      simp [hT r hy]

theorem R36_suffix_real_integrable {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (t i : ℕ)
    {F : ℝ → ℝ} (hF : Measurable F) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hB : ∀ r, |F r| ≤ L) (hT : ∀ r > R, F r=0) :
    Integrable (fun z => (actionP a/8)*
      ((∑ j ∈ R36_suffixSet t i, z j)/((i:ℝ)+1)-ℓ)^2*F (R36_total z)) (R36_iid a t) := by
  have : IsProbabilityMeasure (R36_iid a t) := by unfold R36_iid; infer_instance
  have hβ := (actionP_pos a).le
  let H := fun z : Fin t → ℝ => ∑ j ∈ R36_suffixSet t i, z j
  have hm : Measurable (fun z : Fin t → ℝ => (actionP a/8)*
      (H z/((i:ℝ)+1)-ℓ)^2*F (R36_total z)) := by unfold H R36_total; fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable ((actionP a/8)*(R+|ℓ|)^2*L)
  filter_upwards [R36_iid_all_nonnegative ha t] with z hz
  by_cases hr : R36_total z ≤ R
  · have h0 : 0 ≤ H z := Finset.sum_nonneg (fun j _ => hz j)
    have hle : H z ≤ R :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hz j)).trans hr
    have hd : 0 ≤ H z/((i:ℝ)+1) := by positivity
    have hdc : H z/((i:ℝ)+1) ≤ R := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hle, mul_nonneg hR (Nat.cast_nonneg (α:=ℝ) i)]
    have habs : |H z/((i:ℝ)+1)-ℓ| ≤ R+|ℓ| := by
      calc
        _ ≤ |H z/((i:ℝ)+1)|+|ℓ| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg hd]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (actionP a/8)*
      (H z/((i:ℝ)+1)-ℓ)^2 by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2) (by positivity))
      (hB _) (abs_nonneg _) (by positivity)
  · rw [hT _ (lt_of_not_ge hr), mul_zero, norm_zero]
    positivity

theorem R36_poisson_real_unroll {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (t : ℕ)
    {F : ℝ → ℝ} (hF : Measurable F) (hP : ∀ r, 0 ≤ F r)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hB : ∀ r, |F r| ≤ L) (hT : ∀ r > R, F r=0) :
    (∫ r : ℝ, R41_poisson a ℓ t r*F r) =
      ∑ i ∈ Finset.range t, (actionP a/8)*(∫ z,
        F (R36_total z)*((∑ j ∈ R36_suffixSet t i, z j)/((i:ℝ)+1)-ℓ)^2 ∂R36_iid a t) := by
  have hβ : 0 ≤ actionP a/8 := by positivity [(actionP_pos a).le]
  let J := R41_poisson a ℓ t
  have hJ0 (r) : 0 ≤ J r := (R41_poisson_bounds ha ℓ t r).1
  have hJI : Integrable (fun r => J r*F r) := by
    apply R36_integrable_compact_test (R41_poisson_measurable a ℓ t) hF hL
      (C:=(actionP a/8)*(t:ℝ)*(R+|ℓ|)^2) (by positivity) hB hT
      (fun r hr => (R41_poisson_bounds ha ℓ t r).2.2 hr)
    intro r hr
    rw [abs_of_nonneg (hJ0 r)]
    exact ((R41_poisson_bounds ha ℓ t r).2.1).trans (by
      rw [max_eq_left hr.1]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg hr.1 (abs_nonneg ℓ)) (add_le_add_left hr.2 |ℓ|) 2) (by positivity))
  let V := fun i (z : Fin t → ℝ) =>
    (actionP a/8)*((∑ j ∈ R36_suffixSet t i, z j)/((i:ℝ)+1)-ℓ)^2*F (R36_total z)
  have hVI (i : ℕ) : Integrable (V i) (R36_iid a t) :=
    R36_suffix_real_integrable ha ℓ t i hF hL hR hB hT
  have hVp (i : ℕ) (z : Fin t → ℝ) : 0 ≤ V i z := by unfold V; positivity [hP (R36_total z)]
  have hV (i : ℕ) :
      (∫⁻ z, R36_suffixPay a ℓ i z*ENNReal.ofReal (F (R36_total z)) ∂R36_iid a t) =
      ENNReal.ofReal (∫ z, V i z ∂R36_iid a t) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hVI i) (Eventually.of_forall (hVp i))]
    apply lintegral_congr
    intro z
    unfold R36_suffixPay V
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (actionP a/8)*
      ((∑ j ∈ R36_suffixSet t i, z j)/((i:ℝ)+1)-ℓ)^2)]
  have hS := R36_poisson_test_unroll ha ℓ t hF.ennreal_ofReal
  change (∫⁻ r, ENNReal.ofReal (J r)*ENNReal.ofReal (F r)) = _ at hS
  simp_rw [← ENNReal.ofReal_mul (hJ0 _)] at hS
  rw [← ofReal_integral_eq_lintegral_ofReal hJI
    (Eventually.of_forall fun r => mul_nonneg (hJ0 r) (hP r))] at hS
  simp_rw [hV] at hS
  have hIs (i : ℕ) : 0 ≤ ∫ z, V i z ∂R36_iid a t := integral_nonneg (hVp i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hIs i)] at hS
  have hA : 0 ≤ ∫ r : ℝ, J r*F r := integral_nonneg (fun r => mul_nonneg (hJ0 r) (hP r))
  have hC : 0 ≤ ∑ i ∈ Finset.range t, ∫ z, V i z ∂R36_iid a t :=
    Finset.sum_nonneg (fun i _ => hIs i)
  have hE := congrArg ENNReal.toReal hS
  rw [ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hC] at hE
  refine hE.trans (Finset.sum_congr rfl fun i _ => ?_)
  unfold V
  rw [show (fun z : Fin t → ℝ =>
    (actionP a/8)*((∑ j ∈ R36_suffixSet t i, z j)/((i:ℝ)+1)-ℓ)^2*F (R36_total z)) =
    (fun z => (actionP a/8)*(F (R36_total z)*
      ((∑ j ∈ R36_suffixSet t i, z j)/((i:ℝ)+1)-ℓ)^2)) by funext z; ring,
    integral_const_mul]

theorem R36_actual_poisson_closed_test {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (n : ℕ)
    {F : ℝ → ℝ} (hF : Measurable F) (hP : ∀ r, 0 ≤ F r)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hB : ∀ r, |F r| ≤ L) (hT : ∀ r > R, F r=0) :
    (∫ r : ℝ, R41_poisson a ℓ (n+3) r*F r) =
      (actionP a/8)*(((n+3:ℕ):ℝ)*(∫ r : ℝ, R41_referenceDensity a (n+3) r*
        (F r*(r/((n+3:ℕ):ℝ)-ℓ)^2)) +
      (∫ r : ℝ, R36_actualPairFullDensity a n r*F r)*(R36_harmonic (n+3)-1)) := by
  rw [R36_poisson_real_unroll ha ℓ (n+3) hF hP hL hR hB hT]
  exact R36_actual_weighted_prefix_sum a ℓ (actionP a/8) n ha hF hL hR hB hT
    (R36_suffixSet (n+3)) (fun _ hi => R36_suffixSet_card hi)

#print axioms R36_actual_poisson_closed_test
#print axioms R36_poisson_real_unroll
end StrongMaximalEndpoint
