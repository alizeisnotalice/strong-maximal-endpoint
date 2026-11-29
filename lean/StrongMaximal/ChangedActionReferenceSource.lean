import StrongMaximal.ChangedActionDoobMeasure
import StrongMaximal.ChangedActionMillsInverse

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

theorem R41_referencePayoff_finite_pos (a θ : ℝ) {N : ℕ} (hN : 0 < N)
    (t : ℕ) (x : ℝ) (hθ0 : 0 < θ) (hθ : θ < 1) :
    referencePayoff a N t x ≠ 0 ∧ referencePayoff a N t x ≠ ⊤ := by
  rw [referencePayoff_centeredTilt a θ N t hθ]
  refine ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a θ hθ).ne')
    (weightExp_pos _).ne') (centeredPayoff_pos a θ t hθ _ (N:=N)).ne', ?_⟩
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a θ hθ))
    (weightExp_ne_top _)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (centeredPayoff_le a θ hN t hθ0 hθ _))

/-- Exact reference Doob expectation of a signed phase U/v. -/
theorem R41_reference_source_identity (a θ : ℝ) {N : ℕ} (hN : 0 < N)
    (t : ℕ) (r : ℝ) (hθ0 : 0 < θ) (hθ : θ < 1)
    (U : ℝ → ℝ) (u : ℝ) :
    let v := (referencePayoff a N (t+1) r).toReal
    let w := fun z => U (r-z)/(referencePayoff a N t (r-z)).toReal
    (∫ z, w z ∂R41_payoffDoob a a N t r) - u/v =
      -(u - ∫ z, U (r-z) ∂incrementLaw a)/v := by
  let G := fun z => referencePayoff a N t (r-z)
  let V := referencePayoff a N (t+1) r
  let w := fun z => U (r-z)/(G z).toReal
  change (∫ z, w z ∂(incrementLaw a).withDensity (fun z => G z/V)) -
    u/V.toReal = -(u - ∫ z, U (r-z) ∂incrementLaw a)/V.toReal
  have hG : Measurable G := (measurable_referencePayoff a N t).comp (by fun_prop)
  have hW : Measurable (fun z => G z/V) := by
    simp_rw [div_eq_mul_inv]
    exact hG.mul measurable_const
  have hV := R41_referencePayoff_finite_pos a θ hN (t+1) r hθ0 hθ
  have hwfin : ∀ᵐ z ∂incrementLaw a, G z/V < ⊤ := Filter.Eventually.of_forall fun z =>
    lt_top_iff_ne_top.mpr (ENNReal.div_ne_top
      (R41_referencePayoff_finite_pos a θ hN t (r-z) hθ0 hθ).2 hV.1)
  rw [integral_withDensity_eq_integral_toReal_smul hW hwfin w]
  have he : (fun z => (G z/V).toReal • w z) = fun z => U (r-z)/V.toReal := by
    funext z
    rw [ENNReal.toReal_div, smul_eq_mul]
    have hg := R41_referencePayoff_finite_pos a θ hN t (r-z) hθ0 hθ
    have hg' := (ENNReal.toReal_pos hg.1 hg.2).ne'
    have hv' := (ENNReal.toReal_pos hV.1 hV.2).ne'
    dsimp only [w]
    change (G z).toReal ≠ 0 at hg'
    change V.toReal ≠ 0 at hv'
    field_simp [hg', hv']
  rw [he, integral_div]
  ring

/-- The s-density correction contributes a nonnegative source if s increases
and the density really is propagated by the reference kernel. -/
theorem R41_poisson_source_from_recurrences (a r : ℝ) (J f : ℝ → ℝ)
    {J' f' s s' α β d : ℝ}
    (hJ : Integrable (fun z => J (r-z)) (incrementLaw a))
    (hf : Integrable (fun z => f (r-z)) (incrementLaw a))
    (hJ' : J' = (∫ z, J (r-z) ∂incrementLaw a) + β*f'*d^2)
    (hf' : f' = ∫ z, f (r-z) ∂incrementLaw a)
    (hss : s ≤ s') (hfn : 0 ≤ f') :
    α*β*f'*d^2 ≤ α*J' + s'*f' -
      (∫ z, α*J (r-z) + s*f (r-z) ∂incrementLaw a) := by
  rw [integral_add (hJ.const_mul α) (hf.const_mul s), integral_const_mul, integral_const_mul,
    ← hf', hJ']
  have hh : 0 ≤ (s'-s)*f' := mul_nonneg (sub_nonneg.mpr hss) hfn
  linarith only [hh]

/-- Explicit propagation of inverse-Mills error into the Eq. (15) rate.
Here β=p_a/8, d=y−ℓ, and v and f are physical payoff and density. -/
theorem R41_equation15_of_source {N : ℕ} {t θ α β d K M γ v f : ℝ}
    (ht : 0 < t) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (htN : t ≤ (N:ℝ))
    (hv : 0 < v) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hd : |d| ≤ M*θ) (hγ : α*β*f*d^2 ≤ γ)
    (hmills : |f/v-θ*(1-θ)| ≤ 1/(N:ℝ) + K/(t*θ)) :
    α*(β*θ*(1-θ)*d^2) - (α*β*M^2*(1+K))*θ/t ≤ γ/v := by
  have hn : 0 < (N:ℝ) := ht.trans_le htN
  have hd2 : d^2 ≤ (M*θ)^2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) hd _
  have he₀ : 0 ≤ 1/(N:ℝ)+K/(t*θ) := by positivity
  have hA : 0 ≤ α*β := mul_nonneg hα hβ
  have hmul := mul_le_mul_of_nonneg_right (abs_le.mp hmills).1
    (show 0 ≤ α*β*d^2 by positivity)
  have hdiv := div_le_div_of_nonneg_right hγ hv.le
  have hE : (1/(N:ℝ)+K/(t*θ))*(α*β*d^2) ≤
      (1/(N:ℝ)+K/(t*θ))*(α*β*(M*θ)^2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2 hA) he₀
  have hN' : 1/(N:ℝ) ≤ 1/(t*θ) := by
    apply one_div_le_one_div_of_le (mul_pos ht hθ0)
    calc t*θ ≤ t*1 := mul_le_mul_of_nonneg_left hθ1 ht.le
      _ ≤ (N:ℝ) := by simpa using htN
  have hE' := mul_le_mul_of_nonneg_right (add_le_add_left hN' (K/(t*θ)))
    (show 0 ≤ α*β*(M*θ)^2 by positivity)
  have hh : (1/(t*θ)+K/(t*θ))*(α*β*(M*θ)^2) =
      (α*β*M^2*(1+K))*θ/t := by field_simp [ht.ne', hθ0.ne'] <;> ring
  rw [hh] at hE'
  have hlast := hE.trans hE'
  have hd3 : α*β*f*d^2/v = (f/v)*(α*β*d^2) := by ring
  rw [hd3] at hdiv
  nlinarith only [hmul, hdiv, hlast]

#print axioms R41_reference_source_identity
#print axioms R41_poisson_source_from_recurrences
#print axioms R41_equation15_of_source
end StrongMaximalEndpoint
