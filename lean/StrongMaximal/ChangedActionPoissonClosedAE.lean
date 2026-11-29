import StrongMaximal.ChangedActionPoissonClosedTest

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal MeasureTheory

theorem R36_mixedDensity_continuous (j k : ℕ) (a p : ℝ) :
    Continuous (R36_mixedDensity j k a p) := by
  unfold R36_mixedDensity
  exact continuous_finsetSum _ (fun _ _ => continuous_const.mul
    ((continuous_positiveGammaDensity j).comp (by fun_prop)))

theorem R36_pairFullDensity_continuous (a : ℝ) (n : ℕ) :
    Continuous (R36_actualPairFullDensity a n) := by
  unfold R36_actualPairFullDensity
  exact (R36_mixedDensity_continuous _ _ _ _).add
    (continuous_const.mul ((R36_mixedDensity_continuous _ _ _ _).comp (by fun_prop)))

noncomputable def R36_closedPoisson (a ℓ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (actionP a/8)*(((n+3:ℕ):ℝ)*(R41_referenceDensity a (n+3) r*
    (r/((n+3:ℕ):ℝ)-ℓ)^2) +
    R36_actualPairFullDensity a n r*(R36_harmonic (n+3)-1))

theorem R36_closedPoisson_continuous (a ℓ : ℝ) (n : ℕ) :
    Continuous (R36_closedPoisson a ℓ n) := by
  have hF : Continuous (R41_referenceDensity a (n+3)) :=
    R41_physicalDensity_continuous a 0 (show 0 < n+2 by omega)
  have hD := R36_pairFullDensity_continuous a n
  unfold R36_closedPoisson
  fun_prop

theorem R36_integral_mul_indicator {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℝ) :
    (∫ r : ℝ, f r*S.indicator (fun _ => (1:ℝ)) r) = ∫ r in S, f r := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall (fun r => by by_cases hr : r ∈ S <;> simp [hr])

theorem R36_local_closed_setIntegral {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (n : ℕ)
    {K : ℝ} (hK : 0 ≤ K) {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Icc (-K) K) :
    (∫ r in S, R41_poisson a ℓ (n+3) r) = ∫ r in S, R36_closedPoisson a ℓ n r := by
  let F := S.indicator (fun _ => (1:ℝ))
  have hF : Measurable F := measurable_const.indicator hS
  have hP (r : ℝ) : 0 ≤ F r := by by_cases hr : r ∈ S <;> simp [F,hr]
  have hB (r : ℝ) : |F r| ≤ 1 := by by_cases hr : r ∈ S <;> simp [F,hr]
  have hT (r : ℝ) (hr : K < r) : F r = 0 := by
    exact indicator_of_notMem (fun h => (not_le.mpr hr) (hsub h).2) _
  have h := R36_actual_poisson_closed_test ha ℓ n hF hP zero_le_one hK hB hT
  let U := fun r : ℝ => R41_referenceDensity a (n+3) r*(r/((n+3:ℕ):ℝ)-ℓ)^2
  let V := R36_actualPairFullDensity a n
  have hUc : Continuous U := by
    have hD : Continuous (R41_referenceDensity a (n+3)) :=
      R41_physicalDensity_continuous a 0 (show 0<n+2 by omega)
    unfold U
    fun_prop
  have hUi : IntegrableOn U S := hUc.integrableOn_Icc.mono_set hsub
  have hVi : IntegrableOn V S := (R36_pairFullDensity_continuous a n).integrableOn_Icc.mono_set hsub
  have he : (∫ r : ℝ, R41_referenceDensity a (n+3) r*(F r*(r/((n+3:ℕ):ℝ)-ℓ)^2)) =
      ∫ r in S, U r := by
    rw [← R36_integral_mul_indicator hS U]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by change _ = U r*F r; unfold U; ring)
  rw [he] at h
  change (∫ r : ℝ, _*S.indicator (fun _ => (1:ℝ)) r) =
    (actionP a/8)*(((n+3:ℕ):ℝ)*(∫ r in S, U r) +
      (∫ r : ℝ, V r*S.indicator (fun _ => (1:ℝ)) r)*(R36_harmonic (n+3)-1)) at h
  rw [R36_integral_mul_indicator hS, R36_integral_mul_indicator hS] at h
  calc
    _ = _ := h
    _ = _ := by
      change _ = ∫ r in S, (actionP a/8)*(((n+3:ℕ):ℝ)*U r +
        V r*(R36_harmonic (n+3)-1))
      rw [integral_const_mul, integral_add (hUi.const_mul _) (hVi.mul_const _),
        integral_const_mul, integral_mul_const]

theorem R36_poisson_closed_ae {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (n : ℕ) :
    R41_poisson a ℓ (n+3) =ᵐ[volume] R36_closedPoisson a ℓ n := by
  let J := R41_poisson a ℓ (n+3)
  let P := R36_closedPoisson a ℓ n
  let I := fun k : ℕ => Icc (-(k:ℝ)) (k:ℝ)
  have hI (k : ℕ) : J =ᵐ[(volume : Measure ℝ).restrict (I k)] P := by
    let ν := (volume : Measure ℝ).restrict (I k)
    have : IsFiniteMeasure ν := by unfold ν I; infer_instance
    have hJ : Integrable J ν := by
      apply Integrable.of_bound (R41_poisson_measurable a ℓ (n+3)).aestronglyMeasurable
        ((actionP a/8)*((n+3:ℕ):ℝ)*((k:ℝ)+|ℓ|)^2)
      apply ae_restrict_of_forall_mem measurableSet_Icc
      intro r hr
      obtain ⟨hp,hu,_⟩ := R41_poisson_bounds ha ℓ (n+3) r
      change ‖J r‖ ≤ _
      rw [Real.norm_of_nonneg hp]
      apply hu.trans
      have hk : 0 ≤ (k:ℝ) := by positivity
      have hm : max r 0 ≤ (k:ℝ) := max_le hr.2 hk
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add_left hm |ℓ|) 2)
        (by positivity [(actionP_pos a).le])
    have hP : Integrable P ν := (R36_closedPoisson_continuous a ℓ n).integrableOn_Icc
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hJ.integrableOn)
      (fun _ _ _ => hP.integrableOn)
    intro S hS _
    unfold ν
    rw [Measure.restrict_restrict hS]
    exact R36_local_closed_setIntegral ha ℓ n (by positivity)
      (hS.inter measurableSet_Icc) inter_subset_right
  have hL (k : ℕ) : ∀ᵐ r : ℝ ∂volume, r∈I k → J r=P r :=
    (ae_restrict_iff' measurableSet_Icc).mp (hI k)
  filter_upwards [ae_all_iff.mpr hL] with r hr
  obtain ⟨k,hk⟩ := exists_nat_gt |r|
  exact hr k ⟨by linarith [neg_abs_le r],by linarith [le_abs_self r]⟩

#print axioms R36_poisson_closed_ae
end StrongMaximalEndpoint
