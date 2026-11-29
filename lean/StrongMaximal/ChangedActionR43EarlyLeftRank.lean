import StrongMaximal.ChangedActionR43EarlyLeftBand
import StrongMaximal.ChangedActionR43EarlyLeftRankBridge

namespace StrongMaximalEndpoint
open scoped ENNReal

set_option maxHeartbeats 9200000 in
/-- Actual finite-rank version of the entire matched early-left band.
No interface, slope, or error-budget premise is left in this branch. -/
theorem R43_early_left_rank_band_matched
    (μ α Λ U Sb Ss SΔ : ℝ) (hμ : μ=1+Real.exp (-μ)) (hα : 1<α)
    (hΛ : 0 ≤ Λ) (hU : 0 ≤ U) (hSb : 0 ≤ Sb) (hSs : 0 ≤ Ss) (hSΔ : 0 ≤ SΔ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ (a q p : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      let t := n+16
      let T := (t:ℝ)
      let b := actionMean a-a
      let ℓ := actionMean a-2*b
      let g := Λ*b^2
      let r := ((t+1:ℕ):ℝ)*saddleMean a (-q)
      let O := R43_outer μ N
      let I := R43_innerPayoff a ℓ α (g/(N:ℝ)) s N
      T₀ ≤ T → T^2 ≤ (N:ℝ) → 0 ≤ a → a ≤ μ → 0<q →
      36*Real.log T ≤ T*q^2 → T*q^3 ≤ U^3 →
      0 ≤ b → b^2 ≤ Sb*Real.log (N:ℝ)/(N:ℝ) →
      g ≥ μ-actionMean a →
      0 ≤ s t → s t ≤ s (t+1) → s (t+1) ≤ Ss →
      |s t-s (t+1)| ≤ SΔ*(Real.log T)^6/(Real.sqrt T)^3 →
      0 ≤ p → p ≤ 1 →
      residualKernel p (fun x => min (O t x) (I t x)) r ≤ I (t+1) r := by
  obtain ⟨T₀,hT₀,H⟩ := R43_early_left_band_matched μ α Λ U Sb Ss SΔ hμ hα hΛ hU hSb hSs hSΔ
  refine ⟨T₀,hT₀,?_⟩
  intro a q p N n s t T b ℓ g r O I hLarge hNT ha haμ hq hLower hUpper hb hDrift hG hs hMon hS' hΔ hp hp'
  have ht16 : (16:ℝ) ≤ T := by unfold T t; exact_mod_cast (show 16 ≤ n+16 by omega)
  have hTpos : 0<T := by linarith only [ht16]
  have hN : 0<N := by exact_mod_cast ((show 0<T^2 by positivity).trans_le hNT)
  have hμ₁ : 1<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₂ : μ ≤ 2 := by
    have H := Real.exp_le_one_iff.mpr (by linarith only [hμ₁] : -μ ≤ 0)
    linarith only [H,hμ]
  have ha₃ : a ≤ 3 := by linarith only [haμ,hμ₂]
  have hy := (le_abs_self _).trans (R36_signed_saddle_abs_le_five a (-q) ha ha₃ (by linarith only [hq]))
  have hr : r ≤ (N:ℝ)-1 := by
    have H := mul_le_mul_of_nonneg_left hy (show 0 ≤ ((t+1:ℕ):ℝ) by positivity)
    have ee : ((t+1:ℕ):ℝ)=T+1 := by unfold T; push_cast; rfl
    rw [ee] at H
    have J : r ≤ (T+1)*5 := by unfold r; rw [ee]; exact H
    have K := mul_nonneg (show 0 ≤ T-16 by linarith only [ht16]) (show 0 ≤ T+11 by positivity)
    nlinarith only [J,hNT,K]
  exact R43_real_early_left_clip_to_rank a μ ℓ α g r p N t s ha hμ hN (by unfold t; omega)
    (by unfold g; positivity) hp hp' hr
    (H a q N n s hLarge hNT ha haμ hq hLower hUpper hb hDrift hG hs hMon hS' hΔ)

#print axioms R43_early_left_rank_band_matched
end StrongMaximalEndpoint
