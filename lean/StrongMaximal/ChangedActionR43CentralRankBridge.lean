import StrongMaximal.ChangedActionR43ExactEarlyLedger
import StrongMaximal.ChangedActionR36NaturalPhysicalStep

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ENNReal

/-- Bridge the real-valued central step to the complete rank kernel with
the actual increasing floor. -/
theorem R43_central_real_step_to_rank (a μ ℓ α κ r p : ℝ) (s : ℕ→ℝ) (N t : ℕ)
    (hN : 0<N) (ht : 2≤t) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (hκ : 0≤κ) (hp : 0≤p) (hp₁ : p≤1)
    (h : ∀ c≥0, (∫ z,R36_correctedReal a ℓ α s N t (r-z) ∂incrementLaw c)≤
      R36_correctedReal a ℓ α s N (t+1) r+κ) :
    residualKernel p (R43_innerPayoff a ℓ α κ s N t) r≤R43_innerPayoff a ℓ α κ s N (t+1) r := by
  obtain ⟨c,hc,he⟩ := R43_residualKernel_matches_increment p r _ (R43_innerPayoff_measurable a ℓ α κ s N t) hp hp₁
  rw [he]
  let v := R36_correctedReal a ℓ α s N
  have hv (t' : ℕ) (x : ℝ) : 0≤v t' x := by unfold v R36_correctedReal; positivity
  have E (t' : ℕ) (x : ℝ) : R43_innerPayoff a ℓ α κ s N t' x=ENNReal.ofReal (v t' x+κ*(t':ℝ)) := by
    unfold R43_innerPayoff
    have hfin : R41_expPhasePayoff a ℓ α s N t' x≠⊤ :=
      ENNReal.mul_ne_top (R36_reference_toReal_finite a hN t' x).2 (weightExp_ne_top _)
    rw [← ENNReal.ofReal_toReal hfin,R36_expPhasePayoff_toReal,ENNReal.ofReal_add (hv t' x) (by positivity)]
  simp_rw [E]
  have hI : Integrable (fun z => v t (r-z)) (incrementLaw c) :=
    R43_early_corrected_integrable a ℓ α μ c s ha hμ hN ht r hc
  have hI' : Integrable (fun z => v t (r-z)+κ*(t:ℝ)) (incrementLaw c) := hI.add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hI' (Eventually.of_forall fun z => add_nonneg (hv t _) (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  have H : (∫ z,v t (r-z)+κ*(t:ℝ) ∂incrementLaw c) =
      (∫ z,v t (r-z) ∂incrementLaw c)+κ*(t:ℝ) := by
    have he := integral_add hI (integrable_const (κ*(t:ℝ)))
    change (∫ z,v t (r-z)+κ*(t:ℝ) ∂incrementLaw c)=_ at he
    simpa [integral_const,Measure.real_def] using he
  rw [H]
  have hC := h c hc
  push_cast
  nlinarith only [hC]

#print axioms R43_central_real_step_to_rank
end StrongMaximalEndpoint
