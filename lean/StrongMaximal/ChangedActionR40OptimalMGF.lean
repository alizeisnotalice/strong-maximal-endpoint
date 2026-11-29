import StrongMaximal.ChangedActionMiddleAbsorb
import StrongMaximal.ChangedActionMGFFar
import StrongMaximal.OuterRightBarrier

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 1700000 in
/-- Uniform near/middle/far comparison for the *ordinary* tilted moment,
before the Bellman payoff terms. This avoids constructing a Legendre
maximizer when proving the fixed-tilt interface. -/
theorem R40_all_action_logMGF (K₀ : ℝ) (hK₀ : 0≤K₀) :
    ∃ E C : ℝ, 0≤E ∧ 0≤C ∧ ∀ (a c θ μ : ℝ),
      μ=1+Real.exp (-μ) → 0≤c → 0<θ → θ≤1/12 → E*θ≤1 → |a-μ|≤K₀*θ →
      Real.log (actionMGF c θ/actionMGF a θ).toReal ≤
        exactSaddleCorrection a θ+C*θ^4 := by
  let q := 5/18*actionP 3
  have hq : 0<q := by unfold q; positivity [actionP_pos 3]
  let H := 2*K₀^2+152+2107
  have hH : 0≤H := by unfold H; positivity
  let Q := max (max 1 K₀) (8*H/q)
  have hQ₁ : 1≤Q := (le_max_left _ _).trans (le_max_left _ _)
  have hQ₀ : 0≤Q := zero_le_one.trans hQ₁
  obtain ⟨C,hC,hNear⟩ := R41_equation17_actual Q hQ₀
  let F := 2*(2*K₀^2+18)/q
  have hF : 0≤F := by unfold F; positivity
  let E := Q+F
  refine ⟨E,C,by unfold E; positivity,hC,?_⟩
  intro a c θ μ hμ hc0 hθ ht hE ha
  have hθ₁ : θ≤1 := by linarith
  have hKQ : K₀≤Q := (le_max_right _ _).trans (le_max_left _ _)
  have hQθ : Q*θ≤1 := (mul_le_mul_of_nonneg_right (show Q≤E by unfold E; linarith) hθ.le).trans hE
  have hax : |a-μ|≤Q*θ := ha.trans (mul_le_mul_of_nonneg_right hKQ hθ.le)
  have hD : 0≤exactSaddleCorrection a θ := by
    unfold exactSaddleCorrection
    have h := sub_nonneg.mpr hθ₁
    positivity [actionP_pos a]
  let d := |c-μ|
  by_cases h : d≤Q*θ
  · have hB := hNear a c θ μ hμ hθ ht hQθ hax h
    have hNeg : -actionP μ/8*(μ*θ-2*(c-μ))^2*θ≤0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [actionP_pos μ]) (sq_nonneg _)) hθ.le
    linarith only [hB,hNeg]
  · apply le_trans (b:=0) ?_ (by positivity)
    have hd : Q*θ≤d := le_of_not_ge h
    have hθd : θ≤d := by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hQ₁ hθ.le).trans hd
    have hd0 : 0≤d := abs_nonneg _
    have h1 : 2*θ*|a-μ|^2≤(2*K₀^2)*θ^3 := by
      have HH := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 2) (show 0≤2*θ by positivity)
      nlinarith only [HH]
    by_cases hd₁ : d≤1
    · have hM := R41_middle_MGF_mixed hμ hθ.le ht (hax.trans hd) hd₁
      dsimp only at hM
      have hQ' : 8*H*θ≤q*d := by
        have T := (mul_le_mul_of_nonneg_right (le_max_right (max 1 K₀) (8*H/q)) hθ.le).trans hd
        rw [div_mul_eq_mul_div] at T
        have G := (div_le_iff₀ hq).mp T
        linarith only [G]
      have u := mul_le_mul_of_nonneg_right hQ' (show 0≤θ*d by positivity)
      have hA : H*(θ^2*d)≤q/8*θ*d^2 := by nlinarith only [u]
      have h2 : (181/3:ℝ)*θ^3*d≤(181/3:ℝ)*θ^2*d := by
        have T := mul_le_mul_of_nonneg_left hθ₁ (show 0≤(181/3:ℝ)*θ^2*d by positivity)
        nlinarith only [T]
      have h3 : θ^3≤θ^2*d := by
        have T := mul_le_mul_of_nonneg_left hθd (sq_nonneg θ)
        nlinarith only [T]
      have h4 : θ^4≤θ^2*d := by
        have T := mul_le_mul_of_nonneg_left hθ₁ (show 0≤θ^3 by positivity)
        nlinarith only [T,h3]
      have hH₁ := mul_le_mul_of_nonneg_left h3 (show 0≤2*K₀^2 by positivity)
      have hH₂ := mul_le_mul_of_nonneg_left h4 (show 0≤(2107:ℝ) by norm_num)
      have h₀ := mul_nonneg (sq_nonneg θ) hd0
      have h₀' : 0≤q*θ*d^2 := by positivity
      change Real.log (actionMGF c θ/actionMGF a θ).toReal≤
        -q*θ*d^2+2*θ*|a-μ|^2+91*θ^2*d+(181/3:ℝ)*θ^3*d+2107*θ^4 at hM
      unfold H at hA
      nlinarith only [hM,hA,h1,h2,hH₁,hH₂,h₀,h₀']
    · have hM := R41_far_MGF_gap hμ hc0 hθ.le (by linarith) (hax.trans hQθ) (le_of_not_ge hd₁)
      change Real.log (actionMGF c θ/actionMGF a θ).toReal≤
        -q*θ+2*θ*(a-μ)^2+18*θ^2 at hM
      rw [sq_abs] at h1
      have T := (mul_le_mul_of_nonneg_right (show F≤E by unfold E; linarith) hθ.le).trans hE
      unfold F at T
      rw [div_mul_eq_mul_div] at T
      have HH := mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mp T) hθ.le
      have H' := mul_le_mul_of_nonneg_left hθ₁ (show 0≤2*K₀^2*θ^2 by positivity)
      have hqθ := mul_nonneg hq.le hθ.le
      nlinarith only [hM,h1,HH,H',hqθ]

theorem R40_optimalMGF_le_reference (a θ D : ℝ) (hθ : θ<1)
    (h : ∀ c≥0, Real.log (actionMGF c θ/actionMGF a θ).toReal≤D) :
    optimalActionMGF θ≤actionMGF a θ*ENNReal.ofReal (Real.exp D) := by
  unfold optimalActionMGF
  refine iSup_le fun c => iSup_le fun hc => ?_
  change actionMGF c θ≤_
  have hp (u : ℝ) : 0<(actionMGF u θ).toReal :=
    ENNReal.toReal_pos (actionMGF_pos u θ hθ).ne' (actionMGF_ne_top u θ hθ)
  have H := h c hc
  rw [ENNReal.toReal_div] at H
  have hPos := div_pos (hp c) (hp a)
  have he := Real.exp_le_exp.mpr H
  rw [Real.exp_log hPos] at he
  have hm := (div_le_iff₀ (hp a)).mp he
  apply (ENNReal.toReal_le_toReal (actionMGF_ne_top c θ hθ)
    (ENNReal.mul_ne_top (actionMGF_ne_top a θ hθ) ENNReal.ofReal_ne_top)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact hm.trans_eq (mul_comm _ _)

#print axioms R40_all_action_logMGF
#print axioms R40_optimalMGF_le_reference
end StrongMaximalEndpoint
