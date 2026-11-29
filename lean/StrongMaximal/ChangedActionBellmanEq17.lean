import StrongMaximal.ChangedActionBellmanEq16

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

theorem R41_actionMGF_log_ratio (a c θ : ℝ) (hθ : θ<1) :
    Real.log (actionMGF c θ/actionMGF a θ).toReal =
      actionLogMGF c θ-actionLogMGF a θ := by
  have hp (b : ℝ) : 0 < (actionMGF b θ).toReal :=
    ENNReal.toReal_pos (actionMGF_pos b θ hθ).ne' (actionMGF_ne_top b θ hθ)
  rw [ENNReal.toReal_div, Real.log_div (hp c).ne' (hp a).ne']
  rfl

theorem R41_equation17_actual (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a c θ μ : ℝ),
      μ=1+Real.exp (-μ) → 0<θ → θ≤1/12 → K*θ≤1 →
      |a-μ|≤K*θ → |c-μ|≤K*θ →
      Real.log (actionMGF c θ/actionMGF a θ).toReal - exactSaddleCorrection a θ ≤
        -actionP μ/8*(μ*θ-2*(c-μ))^2*θ+C*θ^4 := by
  let L := 83+2*K^2+91*K
  let Q := 2+2*K
  let C := 2107+(22/9:ℝ)*K^3+90*K^2+(181/3:ℝ)*K+
    (L*(L+2*Q)+(1+2*K)*Q^2)/8
  refine ⟨C, by unfold C L Q; positivity, ?_⟩
  intro a c θ μ hμ hθ ht hKθ ha hc
  let u := (a-μ)/θ
  let v := (c-μ)/θ
  have hu' : u*θ=a-μ := div_mul_cancel₀ _ hθ.ne'
  have hv' : v*θ=c-μ := div_mul_cancel₀ _ hθ.ne'
  have hAu : |u| *θ=|a-μ| := by rw [← hu',abs_mul,abs_of_pos hθ]
  have hAv : |v| *θ=|c-μ| := by rw [← hv',abs_mul,abs_of_pos hθ]
  have huK : |u|≤K := (le_of_mul_le_mul_right (hAu.trans_le ha) hθ)
  have hvK : |v|≤K := (le_of_mul_le_mul_right (hAv.trans_le hc) hθ)
  have hu : |u| *θ≤1 := (hAu.trans_le ha).trans hKθ
  have hv : |v| *θ≤1 := (hAv.trans_le hc).trans hKθ
  have h := actionLogMGF_matched_exactSaddle hμ hθ.le ht hu hv
  have ha' : μ+u*θ=a := by rw [hu']; ring
  have hc' : μ+v*θ=c := by rw [hv']; ring
  rw [ha',hc'] at h
  have hm0 : 0≤μ := by linarith [Real.exp_pos (-μ)]
  have hm2 : μ≤2 := by
    have E := Real.exp_le_exp.mpr (neg_nonpos.mpr hm0)
    rw [Real.exp_zero] at E
    linarith
  have hq : |μ-2*u|≤Q := by
    calc
      _ ≤ |μ|+|2*u| := abs_sub _ _
      _ = μ+2*|u| := by rw [abs_of_nonneg hm0,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      _ ≤ Q := by unfold Q; linarith
  have hU2 : u^2≤K^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) huK 2
  have hV2 : v^2≤K^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hvK 2
  have hU3 := pow_le_pow_left₀ (abs_nonneg u) huK 3
  have hV3 := pow_le_pow_left₀ (abs_nonneg v) hvK 3
  have hL : saddleOffsetConstant u ≤ L := by
    unfold saddleOffsetConstant L
    nlinarith only [hU2,huK]
  have hL0 : 0≤ saddleOffsetConstant u := by unfold saddleOffsetConstant; positivity
  have hErr : saddleErrorConstant μ u≤(L*(L+2*Q)+(1+2*K)*Q^2)/8 := by
    have h1 := mul_le_mul hL (by linarith only [hL,hq] :
      saddleOffsetConstant u+2*|μ-2*u|≤L+2*Q) (by positivity) (hL0.trans hL)
    have h2 := mul_le_mul (by linarith only [huK] : 1+2*|u|≤1+2*K)
      (pow_le_pow_left₀ (abs_nonneg _) hq 2) (by positivity) (by positivity)
    rw [sq_abs] at h2
    unfold saddleErrorConstant
    linarith only [h1,h2]
  have hcoef : 2107+(11/9:ℝ)*(|u|^3+|v|^3)+45*(u^2+v^2)+(181/6:ℝ)*(|u|+|v|)+
      saddleErrorConstant μ u≤C := by
    unfold C
    linarith only [hU2,hV2,hU3,hV3,huK,hvK,hErr]
  rw [R41_actionMGF_log_ratio a c θ (by linarith)]
  refine h.trans ?_
  have he : -actionP μ/8*(μ-2*v)^2*θ^3 =
      -actionP μ/8*(μ*θ-2*(c-μ))^2*θ := by rw [← hv']; ring
  rw [he]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hcoef (show 0 ≤ θ^4 by positivity))

/-- A strict cubic deficit absorbs both the time and tilt errors. -/
theorem R41_near_absorb {X D θ T α δ C E : ℝ}
    (hθ : 0<θ) (hT : 0<T) (hδ : 0<δ) (hα : 1<α)
    (hD : δ*θ^3≤D) (hC : 0≤C) (hE : 0≤E)
    (htilt : (C+E)*θ≤(α-1)*δ/4) (hwidth : 4*C/((α-1)*δ)≤T*θ^2)
    (hX : X≤D+E*θ^4-α*D+C*(θ/T+θ^4)) :
    X ≤ -((α-1)*δ/2)*θ^3 := by
  have hA : 0<(α-1)*δ := mul_pos (sub_pos.mpr hα) hδ
  have h1 := mul_le_mul_of_nonneg_right htilt (show 0≤θ^3 by positivity)
  have h2 : C*(θ/T)≤((α-1)*δ/4)*θ^3 := by
    have hW := (div_le_iff₀ hA).mp hwidth
    have H := mul_le_mul_of_nonneg_right hW hθ.le
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hT).mpr
    nlinarith only [H]
  have h3 := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hα.le)
  nlinarith only [hX,h1,h2,h3]

#print axioms R41_actionMGF_log_ratio
#print axioms R41_equation17_actual
#print axioms R41_near_absorb
end StrongMaximalEndpoint
