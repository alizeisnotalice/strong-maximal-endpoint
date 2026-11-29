import StrongMaximal.ChangedActionR43SourcePhaseLower
import StrongMaximal.ChangedActionR43ActualWindowActionLoss

namespace StrongMaximalEndpoint
open MeasureTheory

set_option maxHeartbeats 12000000 in
/-- Early-left physical clipping, retaining the actual finite payoff,
monotone density source, and the terminal floor. All analytic correction
remainders are proved here; the single scalar source-spend inequality
and the quantitative action-loss bound are explicit. -/
theorem R43_physical_early_left_clip_of_uniform_loss (P₀ D S : ℝ)
    (hP₀ : 0 ≤ P₀) (hD : 0 ≤ D) (hS : 0 ≤ S) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
    ∀ (a μ q ℓ α g d M : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0<N → 0<n → 0 ≤ a → μ=1+Real.exp (-μ) → 0<q → q ≤ 1/12 →
      1 ≤ (N:ℝ)*q → |(1+q)*a| ≤ 3 →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let y := saddleMean a (-q)
      let r := ((t+1:ℕ):ℝ)*y
      let f := R41_referenceDensity a (t+1) r
      let P := α*(actionP a/8)
      let G := R43_earlyLinearGap a ℓ α μ g s N t
      let L := fun k : ℕ => fun x : ℝ => 1-x/(N:ℝ)+(k:ℝ)*μ/N
      let I := fun k : ℕ => fun x : ℝ => R36_correctedReal a ℓ α s N k x+g*(k:ℝ)/N
      let e := 4*(86*q+d)
      0 ≤ P → P ≤ P₀ → 0 ≤ s t → s t ≤ S → s t ≤ s (t+1) → 0 ≤ g-(μ-actionMean a) →
      |y-ℓ| ≤ D → 0 ≤ d → |actionMean a-ℓ| ≤ d*q → e ≤ 1 →
      1 ≤ T*q^2 → 10 ≤ T*q → 32*Real.log T ≤ T*q^2 → B/T^7 ≤ R41_zeroTiltFloorConst/2 →
      M+C/T^5 ≤ α*(actionP a*(tiltedVariance a (-q))^2/8)*(1-e)^2 →
      (∀ c≥0, (∫ z,G (r-z) ∂incrementLaw a)-(∫ z,G (r-z) ∂incrementLaw c) ≤ M*(f*q^2)) →
      ∀ c≥0, (∫ z,min (L t (r-z)) (I t (r-z)) ∂incrementLaw c) ≤ min (L (t+1) r) (I (t+1) r) := by
  obtain ⟨C,B,hC,hB,HE⟩ := R43_all_left_predecessor_remainder_bound P₀ D S hP₀ hD hS
  refine ⟨C,B,hC,hB,?_⟩
  intro a μ q ℓ α g d M N n s hN hn ha hμ hq hq' hGate hsc hCut hSkew hErr
    t T y r f P G L I e hP hP' hs hs' hClock hg hPhase hd hTr he hSq hStep hLog hB' hM hLoss c hc
  have ht : 2 ≤ t := by unfold t; omega
  have hα : 0 ≤ α := by
    by_contra h
    exact (not_lt_of_ge hP) (mul_neg_of_neg_of_pos (lt_of_not_ge h) (by positivity [actionP_pos a]))
  have ha' : |a| ≤ 3 := by
    rw [abs_of_nonneg ha]
    have H := (abs_le.mp hsc).2
    nlinarith only [H,mul_nonneg ha hq.le]
  have hS₁ : 0 ≤ s (t+1) := hs.trans hClock
  have hf : 0 ≤ f := (R41_referenceDensity_bounds ha (t+1) r).1
  have hSrc := R43_actual_signed_phase_source_floor a q ℓ α d s t ha ha' hα hq hq' hd ht hClock hTr he
  let J := M*(f*q^2)
  let W := (C/T^5)*f*q^2
  have hE (z : ℝ) (hz : 0 ≤ z) : R43_earlyRemainder a ℓ α s N t (r-z) ≤ W :=
    (HE a μ q z ℓ α N n s ha hμ hN hn hq hq' hz hGate hsc hCut hSkew hErr
      hP hP' hs hs' hPhase hSq hStep hLog hB').2
  have hSpend : J+W ≤ R41_poissonSource a ℓ α s t r+(g-(μ-actionMean a))/N := by
    have H := mul_le_mul_of_nonneg_right hM (show 0 ≤ f*q^2 by positivity)
    have F : 0 ≤ (g-(μ-actionMean a))/(N:ℝ) := by positivity
    change α*(actionP a*(tiltedVariance a (-q))^2/8)*(1-e)^2*(f*q^2) ≤ _ at hSrc
    unfold J W
    nlinarith only [H,hSrc,F]
  have hStep := R43_early_physical_action_settlement a ℓ α μ g r J W s ha hμ hα hN ht hS₁
    (by rwa [← R36_exact_source a ℓ α ha s t ht r]) hLoss hE c hc
  exact R43_early_clip_of_gap_step a ℓ α μ g c s ha hμ hN ht r hc (fun _ => hStep)

#print axioms R43_physical_early_left_clip_of_uniform_loss
end StrongMaximalEndpoint
