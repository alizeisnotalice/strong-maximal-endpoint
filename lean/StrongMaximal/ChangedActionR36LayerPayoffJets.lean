import StrongMaximal.ChangedActionR36ReferenceSaddleJets
import StrongMaximal.ChangedActionR36SmallReferenceThird

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem R36_exponential_backward_probability_bound (a : ℝ) (ha : 0 ≤ a) {t : ℕ} (ht : 2≤t) (x : ℝ) :
    0≤R36_exponentialBackward (R41_referenceDensity a t) x ∧
      R36_exponentialBackward (R41_referenceDensity a t) x≤1 := by
  let f := R41_referenceDensity a t
  let G := fun u : ℝ => Real.exp (-x)*Real.exp u*f u
  have hF (u : ℝ) : 0≤f u := (R41_referenceDensity_bounds ha t u).1
  obtain ⟨hI,h1⟩ := R43_density_integral_one a ht
  have E : R36_exponentialBackward f x=(∫ u in Iic x,G u) := by
    unfold R36_exponentialBackward
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    unfold G
    ring
  rw [E]
  have hG (u : ℝ) : 0≤G u := mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (hF u)
  refine ⟨setIntegral_nonneg measurableSet_Iic (fun u _ => hG u),?_⟩
  have h := integral_mono_of_nonneg (Eventually.of_forall hG) hI.integrableOn
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iic (a:=x))] with u hu
      have hu' : u≤x := hu
      unfold G
      rw [← Real.exp_add]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [hu'])) (hF u)).trans_eq
        (one_mul _))
  have h' := setIntegral_le_integral (s:=Iic x) hI (Eventually.of_forall hF)
  exact h.trans (h'.trans_eq h1)

theorem R36_reference_two_jets_uniform (a μ : ℝ) (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ))
    {N t : ℕ} (hN : 0<N) (ht : 2≤t) (x : ℝ) :
    let v := fun x => (referencePayoff a N t x).toReal
    |deriv v x|≤2 ∧ |deriv (deriv v) x|≤2 := by
  intro v
  let f := R41_referenceDensity a t
  let D := R36_exponentialBackward f x
  let H := R43_leftPrimitive f x
  obtain ⟨hD,hD1⟩ := R36_exponential_backward_probability_bound a ha ht x
  obtain ⟨hQ,_⟩ := R36_survival_le_actual_payoff a ha hN ht x
  have hH : 0≤H := setIntegral_nonneg measurableSet_Iic (fun u _ => (R41_referenceDensity_bounds ha t u).1)
  have hQ1 : 1-H≤1 := sub_le_self _ hH
  have hN' : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 0<(N:ℝ) := zero_lt_one.trans_le hN'
  have e : 1/(N:ℝ)≤1 := (div_le_one hp).mpr hN'
  have e' : 0≤1-1/(N:ℝ) := sub_nonneg.mpr e
  have hF := R41_referenceDensity_bounds ha t x
  obtain ⟨h₁,h₂⟩ := R36_reference_actual_derivatives a μ ha hμ hN ht x
  refine ⟨?_,?_⟩
  · rw [h₁.deriv]
    change |-D-(1-H)/(N:ℝ)|≤2
    have hI : (1-H)/(N:ℝ)≤1 := ((div_le_one hp).mpr (hQ1.trans hN'))
    have h₀ : 0≤(1-H)/(N:ℝ) := div_nonneg hQ hp.le
    rw [abs_of_nonpos (by linarith only [hD,h₀]),neg_sub,sub_neg_eq_add]
    linarith only [hI,hD1]
  · rw [h₂.deriv]
    change |D-(1-1/(N:ℝ))*f x|≤2
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hD,abs_of_nonneg (mul_nonneg e' hF.1)]
    have b := mul_le_mul (sub_le_self (1:ℝ) (one_div_pos.mpr hp).le)
      hF.2.1 hF.1 zero_le_one
    linarith only [hD1,b]

theorem R36_translate_integral_hasDerivAt (ν : Measure ℝ) [IsFiniteMeasure ν]
    (F D : ℝ→ℝ) (x B : ℝ) (hF : Continuous F) (hD : Continuous D)
    (hDiff : ∀ y, HasDerivAt F (D y) y) (hB : ∀ y, |D y|≤B)
    (hi : Integrable (fun z => F (x-z)) ν) :
    HasDerivAt (fun y => ∫ z,F (y-z) ∂ν) (∫ z,D (x-z) ∂ν) x := by
  let V := fun (y z : ℝ) => F (y-z)
  let W := fun (y z : ℝ) => D (y-z)
  have h_meas (y : ℝ) : AEStronglyMeasurable (V y) ν :=
    (hF.comp (by fun_prop : Continuous (fun z : ℝ => y-z))).aestronglyMeasurable
  have h_meas' : AEStronglyMeasurable (W x) ν :=
    (hD.comp (by fun_prop : Continuous (fun z : ℝ => x-z))).aestronglyMeasurable
  have H (z y : ℝ) : HasDerivAt (fun q => V q z) (W y z) y := (hDiff (y-z)).comp_sub_const y z
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=ν) (F:=V) (F':=W) (bound:=fun _ => B)
    (Eventually.of_forall (fun y : ℝ => show y∈univ from trivial))
    (Eventually.of_forall h_meas) hi h_meas'
    (Eventually.of_forall fun z y _ => by rw [Real.norm_eq_abs]; exact hB (y-z))
    (integrable_const _) (Eventually.of_forall fun z y _ => H z y)).2

set_option maxHeartbeats 2100000 in
theorem R36_reference_adjacent_layer_jets (a μ : ℝ) (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ))
    {N t : ℕ} (hN : 0<N) (ht : 2≤t) (x : ℝ) :
    let v₀ := fun x => (referencePayoff a N t x).toReal
    let v₁ := fun x => (referencePayoff a N (t+1) x).toReal
    deriv v₁ x=(∫ z,deriv v₀ (x-z) ∂incrementLaw a) ∧
    deriv (deriv v₁) x=(∫ z,deriv (deriv v₀) (x-z) ∂incrementLaw a) := by
  intro v₀ v₁
  let ν := incrementLaw a
  have hV : Continuous v₀ := R36_reference_toReal_continuous a μ ha hμ hN t
  have hD (x : ℝ) := R36_reference_actual_derivatives a μ ha hμ hN ht x
  have h₀ (x : ℝ) : HasDerivAt v₀ (deriv v₀ x) x := (hD x).1.differentiableAt.hasDerivAt
  have h₁ (x : ℝ) : HasDerivAt (deriv v₀) (deriv (deriv v₀) x) x :=
    (hD x).2.differentiableAt.hasDerivAt
  have hC : Continuous (deriv v₀) := continuous_iff_continuousAt.mpr (fun x => (h₁ x).continuousAt)
  have hC' : Continuous (deriv (deriv v₀)) := by
    have E : deriv (deriv v₀)=fun y => R36_exponentialBackward (R41_referenceDensity a t) y-
        (1-1/(N:ℝ))*R41_referenceDensity a t y := funext fun y => (hD y).2.deriv
    rw [E]
    let f := R41_referenceDensity a t
    have hf : Continuous f := R36_density_continuous a ht
    have hI := R43_positive_support_left_integrable (Real.continuous_exp.mul hf) (fun y hy => by
      change Real.exp y*f y=0
      have e : f y=0 := (R41_referenceDensity_bounds ha t y).2.2 hy
      rw [e,mul_zero])
    have hB : Continuous (R36_exponentialBackward f) := continuous_iff_continuousAt.mpr
      (fun y => (R36_backward_hasDerivAt f hf hI y).continuousAt)
    exact hB.sub (continuous_const.mul hf)
  have HB (y : ℝ) := R36_reference_two_jets_uniform a μ ha hμ hN ht y
  have e : v₁=fun y => ∫ z,v₀ (y-z) ∂ν := funext fun y => R36_reference_toReal_step a μ ha hμ hN t y
  have e₁ : deriv v₁=fun y => ∫ z, deriv v₀ (y-z) ∂ν := by
    funext y
    rw [e]
    exact (R36_translate_integral_hasDerivAt ν v₀ (deriv v₀) y 2 hV hC h₀ (fun x => (HB x).1)
      (R43_ref_toReal_integrable a μ ha hμ N t y)).deriv
  constructor
  · exact congrFun e₁ x
  rw [e₁]
  have hI : Integrable (fun z => deriv v₀ (x-z)) ν := by
    refine (integrable_const (2:ℝ)).mono' (hC.comp (by fun_prop : Continuous (fun z : ℝ => x-z))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact (HB (x-z)).1
  exact (R36_translate_integral_hasDerivAt ν (deriv v₀) (deriv (deriv v₀)) x 2 hC hC' h₁
    (fun y => (HB y).2) hI).deriv

#print axioms R36_reference_adjacent_layer_jets
end StrongMaximalEndpoint
