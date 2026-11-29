import StrongMaximal.ChangedActionBellmanLog
import StrongMaximal.ChangedActionEquation10

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R41_payoffDoob_nonneg_ae (a c : ℝ) (N t : ℕ) (r : ℝ) (hc : 0≤c) :
    ∀ᵐ z ∂R41_payoffDoob a c N t r, 0≤z := by
  unfold R41_payoffDoob
  exact (withDensity_absolutelyContinuous _ _).ae_le (R41_increment_nonneg_ae hc)

theorem R41_phase_integrable_under_envelope (a ℓ α c θ : ℝ) (s : ℕ→ℝ) {N : ℕ} (hN : 0<N)
    (t : ℕ) (r U : ℝ) (h0 : 0<θ) (h1 : θ<1) (hc : 0≤c)
    (hU : ∀ x≤r, 0≤R41_actualPhase a ℓ α s N t x ∧ R41_actualPhase a ℓ α s N t x≤U) :
    let w := fun z => R41_actualPhase a ℓ α s N t (r-z)
    Integrable w (R41_payoffDoob a c N t r) ∧
      Integrable (fun z => Real.exp (w z)) (R41_payoffDoob a c N t r) := by
  intro w
  let ν := R41_payoffDoob a c N t r
  letI : IsProbabilityMeasure ν := R41_payoffDoob_probability a c θ hN t r h0 h1
  have ha := R41_payoffDoob_nonneg_ae a c N t r hc
  have hm : Measurable w := (R41_actualPhase_measurable a ℓ α s N t).comp (by fun_prop)
  constructor
  · refine (integrable_const U).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ha] with z hz
    have H := hU (r-z) (sub_le_self _ hz)
    rw [Real.norm_of_nonneg H.1]
    exact H.2
  · refine (integrable_const (Real.exp U)).mono'
      (Real.continuous_exp.measurable.comp hm).aestronglyMeasurable ?_
    filter_upwards [ha] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hU (r-z) (sub_le_self _ hz)).2

/-- R41's exact one-step log reduction. It isolates action expectation
transport from the already verified Jensen and reference source statements. -/
theorem R41_bellman_log_reduction (a ℓ α c θ : ℝ) (s : ℕ→ℝ) {N : ℕ} (hN : 0<N)
    (t : ℕ) (r dRate dJensen dTransport dSource : ℝ) (h0 : 0<θ) (h1 : θ<1)
    (hExp : Integrable (fun z => Real.exp (R41_actualPhase a ℓ α s N t (r-z)))
      (R41_payoffDoob a c N t r))
    (hRate : Real.log (((∫⁻ z, referencePayoff a N t (r-z) ∂incrementLaw c) /
      referencePayoff a N (t+1) r).toReal) ≤ dRate)
    (hJ : Real.log (∫ z, Real.exp (R41_actualPhase a ℓ α s N t (r-z)) ∂R41_payoffDoob a c N t r) -
      (∫ z, R41_actualPhase a ℓ α s N t (r-z) ∂R41_payoffDoob a c N t r) ≤ dJensen)
    (hTr : (∫ z, R41_actualPhase a ℓ α s N t (r-z) ∂R41_payoffDoob a c N t r) -
      (∫ z, R41_actualPhase a ℓ α s N t (r-z) ∂R41_payoffDoob a a N t r) ≤ dTransport)
    (hSource : dSource ≤ R41_poissonSource a ℓ α s t r/
      (referencePayoff a N (t+1) r).toReal) :
    Real.log (((∫⁻ z, R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c) /
        R41_expPhasePayoff a ℓ α s N (t+1) r).toReal) ≤
      dRate+dJensen+dTransport-dSource := by
  rw [R41_expPhasePayoff_bellman_log a ℓ α c θ s hN t r h0 h1 hExp]
  have H := R41_reference_source_identity a θ hN t r h0 h1
    (R41_poissonPotential a ℓ α s t) (R41_poissonPotential a ℓ α s (t+1) r)
  change (∫ z, R41_actualPhase a ℓ α s N t (r-z) ∂R41_payoffDoob a a N t r) -
    R41_actualPhase a ℓ α s N (t+1) r =
      -(R41_poissonSource a ℓ α s t r)/(referencePayoff a N (t+1) r).toReal at H
  rw [neg_div] at H
  linarith only [hRate,hJ,hTr,hSource,H]

#print axioms R41_bellman_log_reduction
end StrongMaximalEndpoint
