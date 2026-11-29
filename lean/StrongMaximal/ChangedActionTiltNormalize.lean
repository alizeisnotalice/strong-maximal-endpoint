import StrongMaximal.ChangedActionTiltFourierTaylor
import StrongMaximal.ChangedActionZeroTiltFloor

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R41_fourierJet_eta_continuousAt (a : ℝ) (t k j : ℕ) (x θ : ℝ)
    (ht : k+12 ≤ t) (hj : j ≤ 3) (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) :
    ContinuousAt (R41_centeredFourierJet a t k j x) θ := by
  obtain ⟨G,hG,hB⟩ := R41_fourier_parameter_majorant t k ht
  have H : ∀ᶠ η in 𝓝 θ, η∈Ioo (0:ℝ) (1/12) := Ioo_mem_nhds h0 h1
  unfold R41_centeredFourierJet
  refine ContinuousAt.const_smul (g := fun η => ∫ u : ℝ, R41_fourierJetKernel a t k j x η u) ?_ ((2*Real.pi)⁻¹:ℝ)
  apply continuousAt_of_dominated
    (H.mono (fun η hη => (R41_fourierJet_continuous_freq a t k j x η
      (hη.2.trans (by norm_num))).aestronglyMeasurable))
    (H.mono (fun η hη => Eventually.of_forall fun u => by
      rw [R41_fourierJet_norm]; exact hB a η u j ha hη.1.le hη.2.le hj)) hG
  exact Eventually.of_forall fun u =>
    (R41_fourierKernel_eta_hasDerivAt a t k j x θ u (h1.trans (by norm_num))).continuousAt

theorem R41_fourierJet_eta_contDiffOn (a : ℝ) (t k j r : ℕ) (x : ℝ)
    (ht : k+12 ≤ t) (hjr : j+r ≤ 3) :
    |a| ≤ 3 → ContDiffOn ℝ r (R41_centeredFourierJet a t k j x) (Ioo 0 (1/12)) := by
  intro ha
  induction r generalizing j with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun θ hθ => (R41_fourierJet_eta_continuousAt a t k j x θ ht (by omega)
      ha hθ.1 hθ.2).continuousWithinAt
  | succ r ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun θ hθ => ?_, by simp, ?_⟩
    · exact (R41_centeredFourierJet_eta_hasDerivAt a t k j x θ ht (by omega)
        ha hθ.1 hθ.2).differentiableAt.differentiableWithinAt
    · apply (ih (j+1) (by omega)).congr
      intro θ hθ
      exact (R41_centeredFourierJet_eta_hasDerivAt a t k j x θ ht (by omega)
        ha hθ.1 hθ.2).deriv

theorem R41_actualDensity_eta_contDiffAt (a θ : ℝ) (n : ℕ) (x : ℝ)
    (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) :
    ContDiffAt ℝ 3 (fun η => (actualCenteredTiltedDensity a η (n+13) x:ℂ)) θ := by
  let S := Ioo (0:ℝ) (1/12)
  have H : ∀ᶠ η in 𝓝 θ, η∈S := Ioo_mem_nhds h0 h1
  have c := R41_fourierJet_eta_contDiffOn a (n+14) 0 0 3 x (by omega) (by decide) ha
  have c' := (c θ ⟨h0,h1⟩).contDiffAt H
  apply c'.congr_of_eventuallyEq
  filter_upwards [H] with η hη
  exact R41_actualCenteredDensity_fourier_value a η (by omega) ha hη.1.le hη.2.le x

theorem R41_actual_center_floor (a θ : ℝ) (n : ℕ)
    (ha : |a| ≤ 3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/12) (hn : 0 < n)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    halfNormalFloor/28/Real.sqrt (n:ℝ) ≤ actualCenteredTiltedDensity a θ (n+13) 0 := by
  let p := n+11
  let t := p+3
  let s := tiltedStandardDeviation a θ t
  have ht : 0 < t := by dsimp [t,p]; omega
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast ht
  have hθ1 : θ < 1 := by linarith
  have hs : 0 < s := tiltedStandardDeviation_pos a θ ht hθ1
  have hst : (t:ℝ) ≤ s^2 := by
    rw [show s^2 = (t:ℝ)*tiltedVariance a θ from tiltedStd_sq a θ t hθ1]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (tiltedVariance_one_le a θ h0 hθ1) ht0.le
  have h43 : 43 ≤ s := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < 43+s by positivity)
    exact (by nlinarith only [hprod,hSkew,hst] : False)
  have hk : |tiltedSkewness a θ t| ≤ 1 :=
    (tiltedSkewness_abs_le_invStd a θ ht ha h0 h1).trans
      ((div_le_iff₀ hs).mpr (by simpa using h43))
  have hb : tiltedZeroBudget a θ p ≤ Real.pi*halfNormalFloor :=
    (R41_tiltedZeroBudget_le a θ p (by dsimp [p]; omega) ha h1).trans
      ((div_le_iff₀ ht0).mpr hErr)
  have hc := R41_tail_cutoff_one_le hCut
  have hmid := actualCenteredTiltedDensity_mid_floor a θ p ha h0 h1 hc hk hb
    (show |(0:ℝ)| ≤ s/2 by simpa only [abs_zero] using div_nonneg hs.le (by norm_num : (0:ℝ) ≤ 2))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hts : (t:ℝ) ≤ 15*(n:ℝ) := by dsimp [t,p]; push_cast; linarith
  have hν := tiltedVariance_le_thirteen a θ ha h1
  have hsq : s^2 ≤ 196*(n:ℝ) := by
    rw [show s^2 = (t:ℝ)*tiltedVariance a θ from tiltedStd_sq a θ t hθ1]
    have H := mul_le_mul_of_nonneg_left hν ht0.le
    linarith
  have hroot : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by linarith)
  have hroot2 := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hsup : s ≤ 14*Real.sqrt (n:ℝ) := by
    by_contra! h
    have HH := mul_pos (sub_pos.mpr h) (show 0 < s+14*Real.sqrt (n:ℝ) by positivity)
    nlinarith only [HH,hsq,hroot2]
  calc
    _ = halfNormalFloor/(28*Real.sqrt (n:ℝ)) := by ring
    _ ≤ halfNormalFloor/(2*s) :=
      div_le_div_of_nonneg_left halfNormalFloor_pos.le (by positivity) (by linarith)
    _ ≤ _ := hmid

#print axioms R41_actualDensity_eta_contDiffAt
#print axioms R41_actual_center_floor
end StrongMaximalEndpoint
