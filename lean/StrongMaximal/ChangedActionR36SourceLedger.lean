import StrongMaximal.ChangedActionR36KernelCalculus

namespace StrongMaximalEndpoint
open MeasureTheory

theorem R36_exact_source (a ℓ α : ℝ) (ha : 0≤a) (s : ℕ→ℝ) (t : ℕ) (ht : 2≤t) (r : ℝ) :
    R41_poissonSource a ℓ α s t r =
      α*(actionP a/8)*R41_referenceDensity a (t+1) r*(r/((t+1:ℕ):ℝ)-ℓ)^2+
        (s (t+1)-s t)*R41_referenceDensity a (t+1) r := by
  have hJ := (R41_poisson_predecessor_integrable ha ℓ t r).const_mul α
  have hf := (R41_referenceDensity_predecessor_integrable ha t r).const_mul (s t)
  unfold R41_poissonSource R41_poissonPotential
  have hE : (∫ z,(α*R41_poisson a ℓ t (r-z)+s t*R41_referenceDensity a t (r-z)) ∂incrementLaw a) =
      (∫ z,α*R41_poisson a ℓ t (r-z) ∂incrementLaw a)+(∫ z,s t*R41_referenceDensity a t (r-z) ∂incrementLaw a) :=
    integral_add hJ hf
  rw [hE,integral_const_mul,integral_const_mul,← R41_referenceDensity_step a ht r]
  have H : R41_poisson a ℓ (t+1) r = (∫ z,R41_poisson a ℓ t (r-z) ∂incrementLaw a)+
      (actionP a/8)*R41_referenceDensity a (t+1) r*(r/((t+1:ℕ):ℝ)-ℓ)^2 := rfl
  rw [H]
  ring

theorem R36_exp_source_dominates {v u γ : ℝ} (hv : 0<v) (hu : 0≤u) (hγ : 0≤γ) :
    v*Real.exp (u/v)+γ≤v*Real.exp ((u+γ)/v) := by
  have hE : 1≤Real.exp (u/v) := Real.one_le_exp_iff.mpr (div_nonneg hu hv.le)
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (γ/v))
    (show 0≤v*Real.exp (u/v) by positivity)
  have e : (v*Real.exp (u/v))*(γ/v+1)=v*Real.exp (u/v)+Real.exp (u/v)*γ := by field_simp <;> ring
  rw [e,mul_assoc,← Real.exp_add,← add_div] at h1
  have h2 := mul_le_mul_of_nonneg_right hE hγ
  nlinarith only [h1,h2]

/-- Exact last step of R36: the Jensen and action errors can spend the
source and floor only once. The analytic error bounds are explicit. -/
theorem R36_natural_tube_ledger (v u γ ref act current floor0 floor1 loss jensen : ℝ)
    (hv : 0<v) (hu : 0≤u) (hγ : 0≤γ)
    (hCurrent : current=v*Real.exp ((u+γ)/v))
    (hRef : ref≤v*Real.exp (u/v)+jensen)
    (hAct : act≤ref+loss)
    (hSpend : jensen+loss≤γ+(floor1-floor0)) :
    act+floor0≤current+floor1 := by
  have H := R36_exp_source_dominates hv hu hγ
  rw [← hCurrent] at H
  linarith only [H,hRef,hAct,hSpend]

#print axioms R36_exact_source
#print axioms R36_exp_source_dominates
#print axioms R36_natural_tube_ledger
end StrongMaximalEndpoint
