import StrongMaximal.ChangedActionR43EarlyExactTime
import StrongMaximal.ChangedActionR36CentralJensen

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

noncomputable def R43_earlyRemainder (a ℓ α : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ) : ℝ :=
  R36_correctedReal a ℓ α s N t r-(referencePayoff a N t r).toReal-
    R41_poissonPotential a ℓ α s t r

noncomputable def R43_earlyGap (a ℓ α μ g : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ) : ℝ :=
  (1-r/N+(t:ℝ)*μ/N)-(R36_correctedReal a ℓ α s N t r+g*(t:ℝ)/N)

theorem R43_earlyGap_decompose (a ℓ α μ g : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ) :
    R43_earlyGap a ℓ α μ g s N t r =
      R43_trueDeficit a N t r-R41_poissonPotential a ℓ α s t r-
      R43_earlyRemainder a ℓ α s N t r-(g-(μ-actionMean a))*(t:ℝ)/N := by
  unfold R43_earlyGap R43_trueDeficit R43_earlyRemainder
  ring

theorem R43_early_corrected_integrable (a ℓ α μ c : ℝ) (s : ℕ→ℝ) (ha : 0 ≤ a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r : ℝ) (hc : 0 ≤ c) :
    Integrable (fun z => R36_correctedReal a ℓ α s N t (r-z)) (incrementLaw c) := by
  refine R36_left_affine_increment_integrable
    (R36_correctedReal_continuous a ℓ α μ s ha hμ hN ht)
    (1+(t:ℝ)*actionMean a/N) (-(1/(N:ℝ))) ?_ r c hc
  intro u hu
  rw [R36_correctedReal_left_affine a ℓ α μ s ha hμ hN t hu]
  ring

theorem R43_earlyGap_ref_integral (a ℓ α μ g : ℝ) (s : ℕ→ℝ) (ha : 0 ≤ a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r : ℝ) :
    let E := R43_earlyRemainder a ℓ α s N
    let F := R43_earlyGap a ℓ α μ g s N
    (∫ z,F t (r-z) ∂incrementLaw a)-F (t+1) r =
      R41_poissonSource a ℓ α s t r+
      (E (t+1) r-(∫ z,E t (r-z) ∂incrementLaw a))+(g-(μ-actionMean a))/N := by
  intro E F
  let k := g-(μ-actionMean a)
  let A := fun z => R43_trueDeficit a N t (r-z)
  let U := fun z => R41_poissonPotential a ℓ α s t (r-z)
  let T := fun z => E t (r-z)
  obtain ⟨hA,hEqA⟩ := R43_trueDeficit_time a μ ha hμ hN t r
  have hU : Integrable U (incrementLaw a) :=
    ((R41_poisson_predecessor_integrable ha ℓ t r).const_mul α).add
      ((R41_referenceDensity_predecessor_integrable ha t r).const_mul (s t))
  have hT : Integrable T (incrementLaw a) :=
    ((R43_early_corrected_integrable a ℓ α μ a s ha hμ hN ht r ha).sub
      (R43_ref_toReal_integrable a μ ha hμ N t r)).sub hU
  have hE1 : (fun z => F t (r-z))=(A-U-T)-(fun _ => k*(t:ℝ)/N) := by
    funext z
    exact R43_earlyGap_decompose a ℓ α μ g s N t (r-z)
  have hE2 : F (t+1) r = _ := R43_earlyGap_decompose a ℓ α μ g s N (t+1) r
  have hA' : Integrable A (incrementLaw a) := hA
  let C := fun _ : ℝ => k*(t:ℝ)/N
  have hC : Integrable C (incrementLaw a) := integrable_const _
  have eI : (∫ z,F t (r-z) ∂incrementLaw a) =
      (∫ z,A z ∂incrementLaw a)-(∫ z,U z ∂incrementLaw a)-
      (∫ z,T z ∂incrementLaw a)-(∫ z,C z ∂incrementLaw a) := by
    rw [hE1]
    change integral (incrementLaw a) ((A-U-T)-C)=_
    have e₁ : integral (incrementLaw a) ((A-U-T)-C) =
        integral (incrementLaw a) (A-U-T)-integral (incrementLaw a) C :=
      integral_sub ((hA'.sub hU).sub hT) hC
    have e₂ : integral (incrementLaw a) (A-U-T) =
        integral (incrementLaw a) (A-U)-integral (incrementLaw a) T :=
      integral_sub (hA'.sub hU) hT
    have e₃ : integral (incrementLaw a) (A-U) =
        integral (incrementLaw a) A-integral (incrementLaw a) U :=
      integral_sub hA' hU
    rw [e₁,e₂,e₃]
  rw [eI,hE2]
  unfold C
  rw [integral_const]
  rw [Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]
  change (∫ z,A z ∂incrementLaw a)=_ at hEqA
  rw [hEqA]
  unfold R41_poissonSource
  change _ = (R41_poissonPotential a ℓ α s (t+1) r-(∫ z,U z ∂incrementLaw a))+
    (E (t+1) r-(∫ z,T z ∂incrementLaw a))+k/(N:ℝ)
  unfold E k
  push_cast
  ring

theorem R43_early_clip_of_gap_step (a ℓ α μ g c : ℝ) (s : ℕ→ℝ) (ha : 0 ≤ a)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t) (r : ℝ) (hc : 0 ≤ c) :
    let L := fun m : ℕ => fun x : ℝ => 1-x/(N:ℝ)+(m:ℝ)*μ/N
    let I := fun m : ℕ => fun x : ℝ => R36_correctedReal a ℓ α s N m x+g*(m:ℝ)/N
    let F := R43_earlyGap a ℓ α μ g s N
    (0 < F (t+1) r → F (t+1) r ≤ (∫ z,F t (r-z) ∂incrementLaw c)) →
      (∫ z,min (L t (r-z)) (I t (r-z)) ∂incrementLaw c) ≤ min (L (t+1) r) (I (t+1) r) := by
  intro L I F hStep
  let K := fun V : ℝ→ℝ => ∫ z,V (r-z) ∂incrementLaw c
  have hI : Integrable (fun z => I t (r-z)) (incrementLaw c) :=
    (R43_early_corrected_integrable a ℓ α μ c s ha hμ hN ht r hc).add (integrable_const _)
  let P := 1-r/(N:ℝ)+(t:ℝ)*μ/N
  have hLA : (fun z => L t (r-z))=fun z => P+(1/(N:ℝ))*z := by
    funext z
    unfold L P
    ring
  have hL : Integrable (fun z => L t (r-z)) (incrementLaw c) := by
    rw [hLA]
    exact (R43_integral_affine c P _).1
  have hLI : K (L t)≤L (t+1) r := by
    unfold K
    rw [hLA,(R43_integral_affine c P _).2]
    have hcμ : actionMean c≤μ := mean_action_le_mu hμ c
    have H := mul_le_mul_of_nonneg_left hcμ (by positivity : 0≤1/(N:ℝ))
    unfold P L
    push_cast
    simp only [div_eq_mul_inv,one_mul] at H ⊢
    linarith only [H]
  have hClip : Integrable (fun z => min (L t (r-z)) (I t (r-z))) (incrementLaw c) := by
    have hEq (x y : ℝ) : (1/2:ℝ)*(x+y-|x-y|)=min x y := by
      rcases le_total x y with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
    have hi := ((hL.add hI).sub (hL.sub hI).abs).const_mul (1/2:ℝ)
    change Integrable (fun z => (1/2:ℝ)*(L t (r-z)+I t (r-z)-|L t (r-z)-I t (r-z)|)) (incrementLaw c) at hi
    simpa only [hEq] using hi
  have hLowL := integral_mono hClip hL (fun z => min_le_left (L t (r-z)) (I t (r-z)))
  have hLowI := integral_mono hClip hI (fun z => min_le_right (L t (r-z)) (I t (r-z)))
  change K (L t)≤_ at hLI
  refine le_min (hLowL.trans hLI) ?_
  have he : F (t+1) r=L (t+1) r-I (t+1) r := rfl
  by_cases hpos : 0 < F (t+1) r
  · have H := hStep hpos
    have hF : (fun z => F t (r-z))=(fun z => L t (r-z))-(fun z => I t (r-z)) := rfl
    have hFI : (∫ z,F t (r-z) ∂incrementLaw c)=K (L t)-K (I t) := by
      rw [hF]
      exact integral_sub hL hI
    rw [hFI,he] at H
    change L (t+1) r-I (t+1) r≤K (L t)-K (I t) at H
    change _ ≤ K (I t) at hLowI
    exact hLowI.trans (by linarith only [H,hLI])
  · exact (hLowL.trans hLI).trans (by linarith only [le_of_not_gt hpos,he])

#print axioms R43_earlyGap_ref_integral
#print axioms R43_early_clip_of_gap_step
end StrongMaximalEndpoint
