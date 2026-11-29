import StrongMaximal.ChangedActionR43BandSaddleCoverage
import StrongMaximal.ChangedActionR43RightInterfaceCap

namespace StrongMaximalEndpoint
open Set

set_option maxHeartbeats 8000000 in
theorem R43_log_div_antitone_for_large {T N : ℝ}
    (hT : Real.exp 1 ≤ T) (hN : T ≤ N) :
    Real.log N/N ≤ Real.log T/T := by
  let F := fun x : ℝ => Real.log x/x
  have hP (x : ℝ) (hx : x∈Icc T N) : 0<x := (Real.exp_pos 1).trans_le (hT.trans hx.1)
  have hD (x : ℝ) (hx : x∈Icc T N) :
      HasDerivAt F ((1-Real.log x)/x^2) x := by
    have H := (Real.hasDerivAt_log (hP x hx).ne').div (hasDerivAt_id x) (hP x hx).ne'
    convert H using 1
    · rfl
    · dsimp
      field_simp [(hP x hx).ne'] <;> ring
  have hM : AntitoneOn F (Icc T N) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc T N)
    · intro x hx; exact (hD x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have H := interior_subset hx
      rw [(hD x H).deriv]
      have h := Real.log_le_log (Real.exp_pos 1) (hT.trans H.1)
      rw [Real.log_exp] at h
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)
  exact hM ⟨le_rfl,hN⟩ ⟨hN,le_rfl⟩ hN

/-- Matching drift fits the same natural tube at all times T≤N,
including after the early/late split. -/
theorem R43_global_matched_drift_natural_scale (b Sb T N : ℝ)
    (hSb : 0 ≤ Sb) (hT : Real.exp 1 ≤ T) (hN : T ≤ N) (hb : b^2 ≤ Sb*Real.log N/N) :
    |b| ≤ Real.sqrt Sb*Real.sqrt ((1+Real.log T)/T) := by
  have hT₀ : 0<T := (Real.exp_pos 1).trans_le hT
  have hL : 1≤Real.log T := by
    have H := Real.log_le_log (Real.exp_pos 1) hT
    rwa [Real.log_exp] at H
  have H := mul_le_mul_of_nonneg_left (R43_log_div_antitone_for_large hT hN) hSb
  have Hb : b^2 ≤ Sb*(Real.log T/T) := hb.trans ((show Sb*Real.log N/N=Sb*(Real.log N/N) by ring).le.trans H)
  have H' : Sb*(Real.log T/T) ≤ Sb*((1+Real.log T)/T) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hT₀.le) hSb
  have hSq : (|b|)^2 ≤ (Real.sqrt Sb*Real.sqrt ((1+Real.log T)/T))^2 := by
    rw [sq_abs,mul_pow,Real.sq_sqrt hSb,Real.sq_sqrt (by positivity : 0 ≤ (1+Real.log T)/T)]
    exact Hb.trans H'
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).1 hSq

/-- After the early/late split, N≤(T+1)² makes the left outer switch
available as soon as the spatial deviation leaves a fixed natural tube. -/
theorem R43_late_left_tube_overlap (T N A d : ℝ)
    (hT : 2 ≤ T) (hN : 0<N) (hNT : N ≤ (T+1)^2)
    (hA : 60 ≤ A) (hd : A*Real.sqrt ((1+Real.log T)/T) ≤ d) :
    N ≤ (T+1)^3 ∧ 72*(T+1)*Real.log N ≤ ((T+1)*d)^2 := by
  have hTp : 0<T := by linarith only [hT]
  have hT₁ : 1 ≤ T+1 := by linarith only [hT]
  have hT₂ : T+1 ≤ T^2 := by nlinarith only [mul_nonneg (show 0 ≤ T-2 by linarith only [hT]) hTp.le,hT]
  have hLog := Real.log_le_log hN hNT
  have hLog' := Real.log_le_log (show 0<T+1 by positivity) hT₂
  rw [Real.log_pow] at hLog'
  -- The previous rewrite turns only the right-hand logarithm into a power.
  have hR : Real.log N ≤ 4*Real.log T := by
    rw [Real.log_pow] at hLog
    norm_num only [Nat.cast_ofNat] at hLog hLog'
    linarith only [hLog,hLog']
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith only [hT])
  have hβ : 0 ≤ (1+Real.log T)/T := by positivity
  have hC := pow_le_pow_left₀ (show 0 ≤ A*Real.sqrt ((1+Real.log T)/T) by positivity) hd 2
  rw [mul_pow,Real.sq_sqrt hβ] at hC
  have hA₂ : 3600 ≤ A^2 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 60) hA 2
    norm_num at H
    exact H
  have H₁ := mul_le_mul_of_nonneg_right hA₂ hβ
  have H₂ := (div_le_iff₀ hTp).1 (show (288*Real.log T)/T ≤ d^2 from
    (div_le_div_of_nonneg_right (by nlinarith only [hL]) hTp.le).trans
      ((show 3600*(1+Real.log T)/T=3600*((1+Real.log T)/T) by ring).le.trans (H₁.trans hC)))
  have hDT := mul_le_mul_of_nonneg_right (show T ≤ T+1 by linarith) (sq_nonneg d)
  have H3 := mul_le_mul_of_nonneg_left hR (show (0:ℝ)≤72 by norm_num)
  have H4 : 72*Real.log N ≤ (T+1)*d^2 := by nlinarith only [H₂,hDT,H3]
  refine ⟨hNT.trans (pow_le_pow_right₀ hT₁ (by decide)),?_⟩
  have H := mul_le_mul_of_nonneg_left H4 (show 0 ≤ T+1 by positivity)
  nlinarith only [H]

#print axioms R43_log_div_antitone_for_large
#print axioms R43_global_matched_drift_natural_scale
#print axioms R43_late_left_tube_overlap
end StrongMaximalEndpoint
