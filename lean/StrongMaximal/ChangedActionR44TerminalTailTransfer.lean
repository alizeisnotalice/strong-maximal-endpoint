import StrongMaximal.ChangedActionR44LeftTailEnvelope
import StrongMaximal.ChangedActionR44ExactTerminalPayoff

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 5000000 in
/-- Transfer from the actual centered iid law to the left-distance
coordinates of the true physical density, keeping strict CDF convention. -/
theorem R44_actual_left_integral_in_physical_coordinates (a r : ℝ) (k : ℕ) (hk : 0<k)
    (F : ℝ→ℝ) :
    let t : ℕ := k+1
    let μ := centeredTiltedSum a 0 t
    let d := r-(t:ℝ)*actionMean a
    (∫ z : ℝ in Iio d,F (d-z) ∂μ)=
      (∫ u : ℝ in Ioi 0,F u*R41_referenceDensity a t (r-u)) := by
  intro t μ d
  let g := actualCenteredTiltedDensity a 0 k
  let A := fun z : ℝ => F (d-z)
  let ρ := fun z : ℝ => ENNReal.ofReal (g z)
  have hρ : Measurable ρ := (R41_actualCenteredDensity_continuous a 0 hk).measurable.ennreal_ofReal
  have hρfin : ∀ᵐ z : ℝ, ρ z < ⊤ := Eventually.of_forall (fun z => ENNReal.ofReal_lt_top)
  have g₀ (z : ℝ) : 0≤g z := R41_actualCenteredDensity_nonneg a 0 k (by norm_num) z
  have he : R41_referenceDensity a t=R41_physicalDensity a 0 k := by
    cases k with
    | zero => omega
    | succ k => rfl
  have hh (u : ℝ) : R41_referenceDensity a t (r-u)=g (d-u) := by
    have hM : actionMGF a 0 = 1 := by simp [actionMGF,weightExp]
    have hq : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
    rw [he]
    simp only [R41_physicalDensity,hM,one_pow,neg_zero,zero_mul,weightExp,Real.exp_zero,
      ENNReal.ofReal_one,one_mul,ENNReal.toReal_one,hq]
    congr 1
    unfold d t
    ring
  have hW : μ=(volume:Measure ℝ).withDensity ρ := centeredTiltedSum_actual_density a 0 hk (by norm_num)
  calc
    _ = (∫ z : ℝ,(Iio d).indicator A z ∂μ) := (integral_indicator measurableSet_Iio).symm
    _ = (∫ z : ℝ,(Iio d).indicator (fun z => g z*A z) z) := by
      rw [hW,integral_withDensity_eq_integral_toReal_smul hρ hρfin]
      apply integral_congr_ae
      filter_upwards with z
      change ENNReal.toReal (ENNReal.ofReal (g z)) • (Iio d).indicator A z = _
      rw [ENNReal.toReal_ofReal (g₀ z),smul_eq_mul]
      by_cases hz : z∈Iio d <;> simp [hz]
    _ = (∫ z : ℝ in Iio d,g z*A z) := integral_indicator measurableSet_Iio
    _ = (∫ u : ℝ in Ioi 0,F u*R41_referenceDensity a t (r-u)) := by
      let Φ := fun u : ℝ => d-u
      have hm : MeasurableEmbedding Φ := (Homeomorph.subLeft d).toMeasurableEquiv.measurableEmbedding
      have hset : Φ ⁻¹' Iio d=Ioi (0:ℝ) := by ext u; change d-u<d ↔ 0<u; constructor <;> intro H <;> linarith only [H]
      have H := ((volume:Measure ℝ).measurePreserving_sub_left d).setIntegral_preimage_emb hm
        (fun z => g z*A z) (Iio d)
      rw [hset] at H
      rw [← H]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      change g (d-u)*F (d-(d-u))=F u*R41_referenceDensity a t (r-u)
      rw [show d-(d-u)=u by ring,hh,mul_comm]

/-- Exact terminal reference payoff in terms of the physical density
and elementary one-sided integrals. -/
theorem R44_actual_terminal_payoff_physical (a r : ℝ) (N k : ℕ) (hN : 0<N) (hk : 0<k) :
    let t : ℕ := k+1
    let f := R41_referenceDensity a t
    let d := r-(t:ℝ)*actionMean a
    (referencePayoff a N t r).toReal=1-d/(N:ℝ)-
      (∫ u : ℝ in Ioi 0,f (r-u))+
      (∫ u : ℝ in Ioi 0,Real.exp (-u)*f (r-u))+
      (∫ u : ℝ in Ioi 0,u*f (r-u))/(N:ℝ) := by
  intro t f d
  let μ := centeredTiltedSum a 0 t
  have H := R44_actual_terminal_reference_payoff a r N t hN
  change (referencePayoff a N t r).toReal=1-d/(N:ℝ)-μ.real (Iio d)+
    (∫ z : ℝ in Iio d,Real.exp (z-d) ∂μ)+(∫ z : ℝ,max (d-z) 0 ∂μ)/(N:ℝ) at H
  have hCDF := R44_actual_left_integral_in_physical_coordinates a r k hk (fun _ => 1)
  have hExp := R44_actual_left_integral_in_physical_coordinates a r k hk (fun u => Real.exp (-u))
  have hS := R44_actual_left_integral_in_physical_coordinates a r k hk (fun u => u)
  change (∫ z : ℝ in Iio d, (1:ℝ) ∂μ)=_ at hCDF
  simp only [integral_const,smul_eq_mul,mul_one,one_mul] at hCDF
  rw [show (μ.restrict (Iio d)).real univ=μ.real (Iio d) by simp [Measure.real]] at hCDF
  change (∫ z : ℝ in Iio d, Real.exp (-(d-z)) ∂μ)=_ at hExp
  simp only [neg_sub] at hExp
  change (∫ z : ℝ in Iio d, d-z ∂μ)=_ at hS
  have hMax : (fun z : ℝ => max (d-z) 0)=(Iio d).indicator (fun z => d-z) := by
    funext z
    by_cases hz : z∈Iio d
    · rw [indicator_of_mem hz,max_eq_left (sub_nonneg.mpr hz.le)]
    · rw [indicator_of_notMem hz,max_eq_right (sub_nonpos.mpr (le_of_not_gt hz))]
  rw [H,hCDF,hExp,hMax,integral_indicator measurableSet_Iio,hS]

#print axioms R44_actual_left_integral_in_physical_coordinates
#print axioms R44_actual_terminal_payoff_physical
end StrongMaximalEndpoint
