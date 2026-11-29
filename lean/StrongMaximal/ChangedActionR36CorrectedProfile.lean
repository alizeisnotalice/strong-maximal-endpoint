import StrongMaximal.ChangedActionR36ActualProfile

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

noncomputable def R36_correctedReal (a ℓ α : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ) : ℝ :=
  (referencePayoff a N t r).toReal*Real.exp (R41_actualPhase a ℓ α s N t r)

theorem R36_expPhasePayoff_toReal (a ℓ α : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ) :
    (R41_expPhasePayoff a ℓ α s N t r).toReal=R36_correctedReal a ℓ α s N t r := by
  unfold R41_expPhasePayoff R36_correctedReal weightExp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)]

theorem R36_density_continuous (a : ℝ) {t : ℕ} (ht : 2≤t) :
    Continuous (R41_referenceDensity a t) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,t=n+2 := ⟨t-2,by omega⟩
  exact R41_physicalDensity_continuous a 0 (by omega : 0<n+1)

theorem R36_actual_phase_continuous (a ℓ α μ : ℝ) (s : ℕ→ℝ) (ha : 0≤a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) :
    Continuous (R41_actualPhase a ℓ α s N t) := by
  have hp : Continuous (R41_poisson a ℓ t) := by
    obtain ⟨n,rfl⟩ : ∃ n : ℕ,t=n+2 := ⟨t-2,by omega⟩
    exact R36_poisson_continuous ha ℓ n
  have hd := R36_density_continuous a ht
  have hv := R36_reference_toReal_continuous a μ ha hμ hN t
  have hw : Continuous (R41_poissonPotential a ℓ α s t) :=
    (continuous_const.mul hp).add (continuous_const.mul hd)
  exact hw.div hv (fun r => (R36_reference_toReal_finite a hN t r).1.ne')

theorem R36_correctedReal_continuous (a ℓ α μ : ℝ) (s : ℕ→ℝ) (ha : 0≤a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) :
    Continuous (R36_correctedReal a ℓ α s N t) :=
  (R36_reference_toReal_continuous a μ ha hμ hN t).mul
    (R36_actual_phase_continuous a ℓ α μ s ha hμ hN ht).rexp

theorem R36_correctedReal_left_affine (a ℓ α μ : ℝ) (s : ℕ→ℝ) (ha : 0≤a)
    (hμ : μ=1+Real.exp (-μ)) {N : ℕ} (hN : 0<N) (t : ℕ) {r : ℝ} (hr : r<0) :
    R36_correctedReal a ℓ α s N t r=1-r/(N:ℝ)+(t:ℝ)*actionMean a/N := by
  unfold R36_correctedReal R41_actualPhase R41_poissonPotential
  rw [(R41_poisson_bounds ha ℓ t r).2.2 hr,(R41_referenceDensity_bounds ha t r).2.2 hr]
  simp only [mul_zero,add_zero,zero_div,Real.exp_zero,mul_one]
  exact R36_reference_left_affine a μ ha hμ hN t r hr.le

#print axioms R36_actual_phase_continuous
#print axioms R36_correctedReal_continuous
#print axioms R36_correctedReal_left_affine
end StrongMaximalEndpoint
