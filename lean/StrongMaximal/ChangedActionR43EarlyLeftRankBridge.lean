import StrongMaximal.ChangedActionR43OuterSwitch
import StrongMaximal.ChangedActionR43CentralRankBridge

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 12000000 in
/-- The actual global outer is no larger than the affine left barrier
throughout every reachable early predecessor. A real clipped left step
therefore gives the all-action rank inequality needed by finite assembly. -/
theorem R43_real_early_left_clip_to_rank (a μ ℓ α g r p : ℝ) (N t : ℕ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (hμ : μ=1+Real.exp (-μ)) (hN : 0<N) (ht : 2 ≤ t)
    (hg : 0 ≤ g) (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : r ≤ (N:ℝ)-1) :
    let L := fun k : ℕ => fun x : ℝ => 1-x/(N:ℝ)+(k:ℝ)*μ/N
    let I := fun k : ℕ => fun x : ℝ => R36_correctedReal a ℓ α s N k x+g*(k:ℝ)/N
    let O := R43_outer μ N
    let V := R43_innerPayoff a ℓ α (g/(N:ℝ)) s N
    (∀ c≥0, (∫ z,min (L t (r-z)) (I t (r-z)) ∂incrementLaw c) ≤ min (L (t+1) r) (I (t+1) r)) →
    residualKernel p (fun x => min (O t x) (V t x)) r ≤ V (t+1) r := by
  intro L I O V H
  have hμ₀ : 0 ≤ μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hv (j : ℕ) (x : ℝ) : 0 ≤ R36_correctedReal a ℓ α s N j x := by unfold R36_correctedReal; positivity
  have hI (j : ℕ) (x : ℝ) : V j x=ENNReal.ofReal (I j x) := by
    unfold V R43_innerPayoff
    have hfin : R41_expPhasePayoff a ℓ α s N j x≠⊤ :=
      ENNReal.mul_ne_top (R36_reference_toReal_finite a hN j x).2 (weightExp_ne_top _)
    rw [← ENNReal.ofReal_toReal hfin,R36_expPhasePayoff_toReal,← ENNReal.ofReal_add (hv j x) (by positivity)]
    congr 1
    unfold I
    ring
  let O₁ := R43_leftOuter μ N
  have hCompare : (fun x => min (O t x) (V t x)) ≤ (fun x => min (O₁ t x) (V t x)) := by
    intro x
    exact min_le_min (min_le_left _ _) le_rfl
  refine (residualKernel_mono p r hCompare).trans ?_
  have hMe : Measurable (fun x => min (O₁ t x) (V t x)) :=
    (R43_leftOuter_measurable μ N t).min (R43_innerPayoff_measurable a ℓ α (g/(N:ℝ)) s N t)
  obtain ⟨c,hc,he⟩ := R43_residualKernel_matches_increment p r _ hMe hp hp'
  rw [he]
  have hLA : Integrable (fun z => L t (r-z)) (incrementLaw c) := by
    have e : (fun z => L t (r-z))=fun z => (1-r/(N:ℝ)+(t:ℝ)*μ/N)+(1/(N:ℝ))*z := by
      funext z; unfold L; ring
    rw [e]
    exact (R43_integral_affine c _ _).1
  have hIA : Integrable (fun z => I t (r-z)) (incrementLaw c) :=
    (R43_early_corrected_integrable a ℓ α μ c s ha hμ hN ht r hc).add (integrable_const _)
  have hMin : Integrable (fun z => min (L t (r-z)) (I t (r-z))) (incrementLaw c) := by
    have hEq (x y : ℝ) : (1/2:ℝ)*(x+y-|x-y|)=min x y := by
      rcases le_total x y with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
    have hi := ((hLA.add hIA).sub (hLA.sub hIA).abs).const_mul (1/2:ℝ)
    change Integrable (fun z => (1/2:ℝ)*(L t (r-z)+I t (r-z)-|L t (r-z)-I t (r-z)|)) (incrementLaw c) at hi
    simpa only [hEq] using hi
  have hL₀ (x : ℝ) (hx : x ≤ (N:ℝ)-1) : 0 ≤ L t x := by
    unfold L
    have H : x/(N:ℝ) ≤ 1 := (div_le_iff₀ (by exact_mod_cast hN)).2 (by linarith only [hx])
    linarith only [H,show 0 ≤ (t:ℝ)*μ/N by positivity]
  have hMin₀ : ∀ᵐ z ∂incrementLaw c, 0 ≤ min (L t (r-z)) (I t (r-z)) := by
    filter_upwards [R41_increment_nonneg_ae hc] with z hz
    exact le_min (hL₀ _ ((sub_le_self _ hz).trans hr)) (by unfold I; exact add_nonneg (hv t _) (by positivity))
  have hDom : (∫⁻ z,min (O₁ t (r-z)) (V t (r-z)) ∂incrementLaw c) ≤
      ∫⁻ z,ENNReal.ofReal (min (L t (r-z)) (I t (r-z))) ∂incrementLaw c := by
    apply lintegral_mono_ae
    filter_upwards [R41_increment_nonneg_ae hc] with z hz
    have hb := R43_gammaBump_vanish_before_N_sub_one N t (r-z) ((sub_le_self _ hz).trans hr)
    have hEq : R43_leftOuter μ N t (r-z)=ENNReal.ofReal (L t (r-z)) := by
      unfold R43_leftOuter R43_leftOuterReal L
      rw [hb,add_zero]
    have hO : O₁ t (r-z) ≤ ENNReal.ofReal (L t (r-z)) := hEq.le
    rw [hI,ENNReal.ofReal_min]
    exact min_le_min hO le_rfl
  refine hDom.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hMin hMin₀,hI]
  exact ENNReal.ofReal_le_ofReal ((H c hc).trans (min_le_right _ _))

#print axioms R43_real_early_left_clip_to_rank
end StrongMaximalEndpoint
