import StrongMaximal.ChangedActionR36PotentialDerivative
import StrongMaximal.ChangedActionR36CentralJensen

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ENNReal

theorem R36_real_doob_to_weighted_integral (a c : ℝ) {N : ℕ} (hN : 0<N) (t : ℕ) (r : ℝ)
    (F : ℝ→ℝ) :
    let ν := R41_payoffDoob a c N t r
    let G := fun z => referencePayoff a N t (r-z)
    let J := ∫⁻ z,G z ∂incrementLaw c
    (∫ z,F z ∂ν)=(∫ z,(G z).toReal*F z ∂incrementLaw c)/J.toReal := by
  intro ν G J
  have hG : Measurable G := (measurable_referencePayoff a N t).comp (by fun_prop)
  have hW : Measurable (fun z => G z/J) := by
    simp_rw [div_eq_mul_inv]
    exact hG.mul measurable_const
  have hJ := R41_payoff_kernel_finite_pos a c (1/2) hN t r (by norm_num) (by norm_num)
  have hfin : ∀ᵐ z ∂incrementLaw c,G z/J<⊤ := Eventually.of_forall fun z =>
    lt_top_iff_ne_top.2 (ENNReal.div_ne_top (R36_reference_toReal_finite a hN t (r-z)).2 hJ.1)
  change (∫ z,F z ∂(incrementLaw c).withDensity (fun z => G z/J))=_
  rw [integral_withDensity_eq_integral_toReal_smul hW hfin,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_div,smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
/-- Jensen for the actual reference action, including the exact Poisson time
source; physical estimates enter only through the phase oscillation and moment. -/
theorem R36_reference_Jensen_source_bridge (a μ ℓ α : ℝ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ)) (hα : 0 ≤ α)
    {N t : ℕ} (hN : 0<N) (ht : 2≤t) (hs : 0 ≤ s t) (hs' : s t ≤ s (t+1))
    (r W L k M : ℝ) (hL : 0 ≤ L) :
    let ν := R41_payoffDoob a a N t r
    let v₁ := (referencePayoff a N (t+1) r).toReal
    let phase := R41_actualPhase a ℓ α s N t
    (∀ x≤r, 0 ≤ phase x ∧ phase x≤W) →
    (∀ z≥0, |phase (r-z)-phase r| ≤ L*z*Real.exp (k*z)) →
    Integrable (fun z => z^2*Real.exp (2*k*z)) ν →
    (∫ z,z^2*Real.exp (2*k*z) ∂ν)≤M →
    (∫ z,R36_correctedReal a ℓ α s N t (r-z) ∂incrementLaw a)+
      R41_poissonSource a ℓ α s t r ≤
      R36_correctedReal a ℓ α s N (t+1) r+v₁*(Real.exp W/2*L^2*M) := by
  intro ν v₁ phase hW hOsc hI hM
  let w := fun z => phase (r-z)
  let K := fun z => (referencePayoff a N t (r-z)).toReal
  let U := R41_poissonPotential a ℓ α s
  let V := R36_correctedReal a ℓ α s N
  let γ := R41_poissonSource a ℓ α s t r
  let η := ∫ z,U t (r-z) ∂incrementLaw a
  let J := ∫⁻ z,referencePayoff a N t (r-z) ∂incrementLaw a
  letI : IsProbabilityMeasure ν := R41_payoffDoob_probability a a (1/2) hN t r (by norm_num) (by norm_num)
  have hv : 0 < v₁ := (R36_reference_toReal_finite a hN (t+1) r).1
  have hj : J.toReal=v₁ := rfl
  have hMeas : Measurable w := (R41_actualPhase_measurable a ℓ α s N t).comp (by fun_prop)
  have hn := R41_payoffDoob_nonneg_ae a a N t r ha
  have hb := hW r le_rfl
  have q := R36_exp_jensen_weighted w hMeas (phase r) W L k M (hb.1.trans hb.2) hb.1 hb.2 hL
    (hn.mono fun z hz => hW _ (sub_le_self _ hz))
    (hn.mono fun z hz => ⟨hz,hOsc z hz⟩) hI hM
  have hEv : (∫ z,Real.exp (w z) ∂ν)=(∫ z,V t (r-z) ∂incrementLaw a)/v₁ := by
    have H := R36_real_doob_to_weighted_integral a a hN t r (fun z => Real.exp (w z))
    change (∫ z,Real.exp (w z) ∂ν)=(∫ z,K z*Real.exp (w z) ∂incrementLaw a)/J.toReal at H
    rw [hj] at H
    exact H
  have hEw : (∫ z,w z ∂ν)=η/v₁ := by
    have H := R36_real_doob_to_weighted_integral a a hN t r w
    change (∫ z,w z ∂ν)=(∫ z,K z*w z ∂incrementLaw a)/J.toReal at H
    rw [hj] at H
    rw [H]
    have e (z : ℝ) : K z*w z=U t (r-z) := by
      have hp : 0 < K z := (R36_reference_toReal_finite a hN t (r-z)).1
      change K z*(U t (r-z)/K z)=_
      field_simp [hp.ne']
    simp_rw [e]
    rfl
  rw [hEv,hEw] at q
  have hq := (div_le_iff₀ hv).mp (show
      (∫ z,V t (r-z) ∂incrementLaw a)/v₁≤Real.exp (η/v₁)+Real.exp W/2*L^2*M by linarith only [q])
  have hη : 0 ≤ η := by
    apply integral_nonneg
    intro z
    unfold U R41_poissonPotential
    exact add_nonneg (mul_nonneg hα (R41_poisson_bounds ha ℓ t (r-z)).1)
      (mul_nonneg hs (R41_referenceDensity_bounds ha t (r-z)).1)
  have hγ : 0 ≤ γ := by
    unfold γ
    rw [R36_exact_source a ℓ α ha s t ht r]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα (by positivity [actionP_pos a]))
      (R41_referenceDensity_bounds ha (t+1) r).1) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hs') (R41_referenceDensity_bounds ha (t+1) r).1)
  have hsrc : η+γ=U (t+1) r := by unfold η U γ R41_poissonSource; ring
  have hV : V (t+1) r=v₁*Real.exp ((η+γ)/v₁) := by rw [hsrc]; rfl
  have H := R36_exp_source_dominates hv hη hγ
  change (∫ z,V t (r-z) ∂incrementLaw a)+γ≤V (t+1) r+v₁*(Real.exp W/2*L^2*M)
  rw [hV]
  nlinarith only [H,hq]

#print axioms R36_real_doob_to_weighted_integral
#print axioms R36_reference_Jensen_source_bridge
end StrongMaximalEndpoint
