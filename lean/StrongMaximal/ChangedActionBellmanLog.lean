import StrongMaximal.ChangedActionPhaseEq14Actual

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def R41_expPhasePayoff (a ℓ α : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ) : ℝ≥0∞ :=
  referencePayoff a N t r * weightExp (R41_actualPhase a ℓ α s N t r)

theorem R41_payoff_kernel_finite_pos (a c θ : ℝ) {N : ℕ} (hN : 0<N)
    (t : ℕ) (r : ℝ) (h0 : 0<θ) (h1 : θ<1) :
    let J := ∫⁻ z, referencePayoff a N t (r-z) ∂incrementLaw c
    J ≠ 0 ∧ J ≠ ⊤ := by
  intro J
  letI := R41_payoffDoob_probability a c θ hN t r h0 h1
  have h := R41_payoffDoob_test a c N t r (F:=fun _ => 1) measurable_const
  simp only [lintegral_const,one_mul,mul_one,measure_univ] at h
  change (1:ℝ≥0∞)=J/J at h
  constructor
  · intro he
    simp [he] at h
  · intro he
    simp [he] at h

/-- Exact logarithmic decomposition for the physical exponential phase payoff:
the ordinary payoff bridge and the Doob expectation are the only factors. -/
theorem R41_expPhasePayoff_bellman_log (a ℓ α c θ : ℝ) (s : ℕ→ℝ) {N : ℕ} (hN : 0<N)
    (t : ℕ) (r : ℝ) (h0 : 0<θ) (h1 : θ<1)
    (hExp : Integrable (fun z => Real.exp (R41_actualPhase a ℓ α s N t (r-z)))
      (R41_payoffDoob a c N t r)) :
    Real.log (((∫⁻ z, R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c) /
        R41_expPhasePayoff a ℓ α s N (t+1) r).toReal) =
      Real.log (((∫⁻ z, referencePayoff a N t (r-z) ∂incrementLaw c) /
        referencePayoff a N (t+1) r).toReal) +
      Real.log (∫ z, Real.exp (R41_actualPhase a ℓ α s N t (r-z)) ∂R41_payoffDoob a c N t r) -
      R41_actualPhase a ℓ α s N (t+1) r := by
  let ν := R41_payoffDoob a c N t r
  let J := ∫⁻ z, referencePayoff a N t (r-z) ∂incrementLaw c
  let V := referencePayoff a N (t+1) r
  let W := R41_actualPhase a ℓ α s N (t+1) r
  let E := fun z => Real.exp (R41_actualPhase a ℓ α s N t (r-z))
  let L := ∫⁻ z, R41_expPhasePayoff a ℓ α s N t (r-z) ∂incrementLaw c
  letI : IsProbabilityMeasure ν := R41_payoffDoob_probability a c θ hN t r h0 h1
  obtain ⟨hJ0,hJ1⟩ := R41_payoff_kernel_finite_pos a c θ hN t r h0 h1
  obtain ⟨hV0,hV1⟩ := R41_referencePayoff_finite_pos a θ hN (t+1) r h0 h1
  have hJ : 0<J.toReal := ENNReal.toReal_pos hJ0 hJ1
  have hV : 0<V.toReal := ENNReal.toReal_pos hV0 hV1
  have hE (z : ℝ) : 0<E z := Real.exp_pos _
  have hM : 0 < ∫ z, E z ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (hE z).le) hExp).2
    have h : Function.support E=univ := by ext z; simp [Function.mem_support,(hE z).ne']
    simp [h]
  have hmeas : Measurable (fun z => ENNReal.ofReal (E z)) :=
    (Real.continuous_exp.measurable.comp ((R41_actualPhase_measurable a ℓ α s N t).comp
      (by fun_prop : Measurable (fun z : ℝ => r-z)))).ennreal_ofReal
  have heq := R41_payoffDoob_test a c N t r hmeas
  change (∫⁻ z, ENNReal.ofReal (E z) ∂ν) = L/J at heq
  rw [← ofReal_integral_eq_lintegral_ofReal hExp (Eventually.of_forall fun z => (hE z).le)] at heq
  have hReal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal hM.le,ENNReal.toReal_div] at hReal
  have hmul : L.toReal = (∫ z, E z ∂ν)*J.toReal := ((eq_div_iff hJ.ne').mp hReal).symm
  have hRatio : L.toReal/(V*weightExp W).toReal =
      (J.toReal/V.toReal)*(∫ z, E z ∂ν)/Real.exp W := by
    rw [ENNReal.toReal_mul,show (weightExp W).toReal=Real.exp W by
      exact ENNReal.toReal_ofReal (Real.exp_pos _).le,hmul]
    ring
  change Real.log (L/(V*weightExp W)).toReal =
    Real.log (J/V).toReal+Real.log (∫ z, E z ∂ν)-W
  rw [ENNReal.toReal_div,ENNReal.toReal_div,hRatio,
    Real.log_div (mul_pos (div_pos hJ hV) hM).ne' (Real.exp_pos _).ne',
    Real.log_mul (div_pos hJ hV).ne' hM.ne',Real.log_exp]

#print axioms R41_expPhasePayoff_bellman_log
end StrongMaximalEndpoint
