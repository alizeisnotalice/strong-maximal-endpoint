import StrongMaximal.ChangedActionR43ActualLeftMills

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

noncomputable def R43_trueDeficit (a : ℝ) (N t : ℕ) (r : ℝ) : ℝ :=
  1-r/(N:ℝ)+(t:ℝ)*actionMean a/N-(referencePayoff a N t r).toReal

theorem R43_trueDeficit_space_jets (a μ : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r : ℝ) :
    let f := R41_referenceDensity a t
    HasDerivAt (R43_trueDeficit a N t)
      (R36_exponentialBackward f r-R43_leftPrimitive f r/(N:ℝ)) r ∧
    HasDerivAt (deriv (R43_trueDeficit a N t))
      ((1-1/(N:ℝ))*f r-R36_exponentialBackward f r) r := by
  intro f
  have eq : R43_finiteDeficitProfile N f=R43_trueDeficit a N t :=
    funext fun x => R43_finiteDeficitProfile_exact a μ ha hμ hN ht x
  rw [← eq]
  have hf := R36_density_continuous a ht
  have hs (x : ℝ) (hx : x<0) : f x=0 := (R41_referenceDensity_bounds ha t x).2.2 hx
  exact ⟨R43_finiteDeficitProfile_hasDerivAt N f hf hs r,R43_finiteDeficitProfile_second N f hf hs r⟩

theorem R43_trueDeficit_time (a μ : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    {N : ℕ} (hN : 0<N) (t : ℕ) (r : ℝ) :
    Integrable (fun z => R43_trueDeficit a N t (r-z)) (incrementLaw a) ∧
    (∫ z,R43_trueDeficit a N t (r-z) ∂incrementLaw a)= R43_trueDeficit a N (t+1) r := by
  let A := fun z : ℝ => (1-r/(N:ℝ)+(t:ℝ)*actionMean a/N)+(1/(N:ℝ))*z
  let V := fun z : ℝ => (referencePayoff a N t (r-z)).toReal
  have hA : Integrable A (incrementLaw a) := (R43_integral_affine a _ _).1
  have hV : Integrable V (incrementLaw a) := R43_ref_toReal_integrable a μ ha hμ N t r
  have eq : (fun z => R43_trueDeficit a N t (r-z))=A-V := by
    funext z
    unfold R43_trueDeficit A V
    simp only [Pi.sub_apply,sub_div]
    ring
  rw [eq]
  refine ⟨hA.sub hV,?_⟩
  have hMean : (∫ z,A z ∂incrementLaw a)=_ := (R43_integral_affine a _ _).2
  have hRef : (∫ z,V z ∂incrementLaw a)= (referencePayoff a N (t+1) r).toReal :=
    (R36_reference_toReal_step a μ ha hμ hN t r).symm
  calc
    _ = (∫ z,A z ∂incrementLaw a)-(∫ z,V z ∂incrementLaw a) := integral_sub hA hV
    _ = _ := by
      rw [hMean,hRef]
      unfold R43_trueDeficit
      push_cast
      ring

#print axioms R43_trueDeficit_space_jets
#print axioms R43_trueDeficit_time
end StrongMaximalEndpoint
