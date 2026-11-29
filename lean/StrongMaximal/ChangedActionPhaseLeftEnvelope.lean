import StrongMaximal.ChangedActionLeftPhase
import StrongMaximal.ChangedActionPredecessorPayoff

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

noncomputable def R41_actualPhase (a ℓ α : ℝ) (s : ℕ→ℝ) (N t : ℕ) (r : ℝ) : ℝ :=
  R41_poissonPotential a ℓ α s t r/(referencePayoff a N t r).toReal

theorem R41_phase_left_envelope (α S K : ℝ) (hα : 0 ≤ α) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a ℓ θ r : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0 < N → 0 ≤ a → a ≤ 3 → 0 < θ → 8 ≤ n →
      0 ≤ s (n+16) → s (n+16) ≤ S →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      r ≤ ((n+16:ℕ):ℝ)*saddleMean a 0 →
      |saddleMean a 0-ℓ| ≤ K*θ →
      1+Real.log ((n+16:ℕ):ℝ) ≤ ((n+16:ℕ):ℝ)*θ^2 →
      0 ≤ R41_actualPhase a ℓ α s N (n+16) r ∧
      R41_actualPhase a ℓ α s N (n+16) r ≤ C*((n+16:ℕ):ℝ)*θ^3 := by
  obtain ⟨D,hD,hD'⟩ := R41_poisson_left_source_bound
  let A := 4*R41_densityConst 0
  let c := R41_zeroTiltFloorConst/2
  let B := α*D*(1+K^2)+S*A
  have hA : 0 ≤ A := by unfold A R41_densityConst; positivity
  have hc : 0 < c := div_pos R41_zeroTiltFloorConst_pos (by norm_num)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B/c,by positivity,?_⟩
  intro a ℓ θ r s N n hN ha0 ha hθ hn hs hsS hCut hSkew hErr hr hd hgate
  let t := n+16
  let T := (t:ℝ)
  let x := T*saddleMean a 0-r
  let V := (referencePayoff a N t r).toReal
  let F := R41_referenceDensity a t r
  let J := R41_poisson a ℓ t r
  have hT : 0 < T := by unfold T t; positivity
  have hsT := Real.sqrt_pos.mpr hT
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by unfold T t; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hgate1 : 1 ≤ T*θ^2 := by linarith
  have hroot : 1 ≤ Real.sqrt T*θ := by
    have e : (Real.sqrt T*θ)^2 = T*θ^2 := by rw [mul_pow,Real.sq_sqrt hT.le]
    have h := Real.le_sqrt (by norm_num : (0:ℝ)≤1) (show 0≤T*θ^2 by positivity)
    have h' := h.mpr (by simpa using hgate1)
    rwa [← e,Real.sqrt_sq (by positivity)] at h'
  have hbridge : T*θ^2/Real.sqrt T ≤ T*θ^3 := by
    apply (div_le_iff₀ hsT).mpr
    have h := mul_le_mul_of_nonneg_left hroot (show 0≤T*θ^2 by positivity)
    nlinarith only [h]
  have hV := R41_true_payoff_below_mean a N (p:=n+13) (by omega)
    (by rwa [abs_of_nonneg ha0]) (by simpa only [show n+13+3=n+16 by omega] using hCut)
    (by simpa only [show n+13+3=n+16 by omega] using hSkew)
    (by simpa only [show n+13+3=n+16 by omega] using hErr)
    (by simpa only [show n+13+3=n+16 by omega] using hr)
  have hfin := (R41_referencePayoff_finite_pos a (1/2) hN t r (by norm_num) (by norm_num)).2
  have hVc : c ≤ V := by
    have h' := ENNReal.toReal_mono hfin (by simpa only [show n+13+3=n+16 by omega] using hV :
      ENNReal.ofReal c ≤ referencePayoff a N t r)
    simpa only [ENNReal.toReal_ofReal hc.le,V] using h'
  have hx : 0 ≤ x := sub_nonneg.mpr hr
  have hf := R41_referenceDensity_left_gaussian a x n ha0 ha hx hn
  change R41_referenceDensity a t (T*saddleMean a 0-x) ≤ _ at hf
  rw [show T*saddleMean a 0-x=r by unfold x; ring] at hf
  have hF : F ≤ A/Real.sqrt T := by
    refine hf.trans ?_
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)))
  obtain ⟨hJ0,hJ⟩ := hD' a ℓ r n ha0 ha hn hr
  have hd2 : (saddleMean a 0-ℓ)^2 ≤ (K*θ)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    simpa only [sq_abs] using h
  have hJT : J ≤ D*(1+K^2)*(T*θ^2)/Real.sqrt T := by
    refine hJ.trans ?_
    apply div_le_div_of_nonneg_right _ hsT.le
    have H := mul_le_mul_of_nonneg_left hd2 hT.le
    apply le_trans (mul_le_mul_of_nonneg_left (show 1+T*(saddleMean a 0-ℓ)^2+Real.log T ≤
      (1+K^2)*(T*θ^2) by nlinarith only [H,hgate]) hD)
    ring_nf
    exact le_rfl
  have hFT : F ≤ A*(T*θ^2)/Real.sqrt T := by
    exact hF.trans (div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hgate1 hA]) hsT.le)
  have hF0 : 0 ≤ F := (R41_referenceDensity_bounds ha0 t r).1
  have hU : α*J+s t*F ≤ B*(T*θ^2/Real.sqrt T) := by
    have H := add_le_add (mul_le_mul_of_nonneg_left hJT hα)
      ((mul_le_mul_of_nonneg_right hsS hF0).trans (mul_le_mul_of_nonneg_left hFT hS))
    exact H.trans_eq (by unfold B; ring)
  have hU0 : 0 ≤ α*J+s t*F := add_nonneg (mul_nonneg hα hJ0) (mul_nonneg hs hF0)
  change 0 ≤ (α*J+s t*F)/V ∧ (α*J+s t*F)/V ≤ _
  refine ⟨div_nonneg hU0 (hc.le.trans hVc),?_⟩
  calc
    _ ≤ (α*J+s t*F)/c := div_le_div_of_nonneg_left hU0 hc hVc
    _ ≤ (B*(T*θ^2/Real.sqrt T))/c := div_le_div_of_nonneg_right hU hc.le
    _ ≤ (B*(T*θ^3))/c := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbridge hB) hc.le
    _ = _ := by ring

#print axioms R41_phase_left_envelope
end StrongMaximalEndpoint
