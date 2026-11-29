import StrongMaximal.ChangedActionMGFMiddle

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

theorem R41_incrementLaw_mgf_refined {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1/2) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂incrementLaw a) ≤
      ENNReal.ofReal (Real.exp (actionMean a*θ+18*θ^2)) := by
  let p := (1+Real.exp a)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a])
  have hpe : p ≤ Real.exp (-a) := by
    dsimp [p]
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (show 0 < 1+Real.exp a by positivity) (Real.exp_pos a)).2 (by linarith)
  have hθa : θ*a ≤ a/2 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hθ1)]
  have htail : p*a^2*Real.exp (θ*a) ≤ 16 := by
    calc
      _ ≤ Real.exp (-a)*a^2*Real.exp (a/2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpe (sq_nonneg a))
          (Real.exp_le_exp.mpr hθa) (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (sq_nonneg a))
      _ = a^2*(Real.exp (-a)*Real.exp (a/2)) := by ring
      _ = a^2*Real.exp (-a/2) := by
        rw [← Real.exp_add, show -a+a/2 = -a/2 by ring]
      _ ≤ _ := a_sq_exp_tail_bound ha
  have hNum : (1-p)+p*Real.exp (θ*a) ≤ Real.exp (a*p*θ+16*θ^2) := by
    have hh := mul_le_mul_of_nonneg_left (exp_le_quadratic_exp (mul_nonneg hθ ha)) hp
    have hb : p*(θ*a)^2*Real.exp (θ*a) ≤ (16:ℝ)*θ^2 := by
      have h := mul_le_mul_of_nonneg_right htail (sq_nonneg θ)
      nlinarith
    exact (show (1-p)+p*Real.exp (θ*a) ≤ 1+(a*p*θ+16*θ^2) by nlinarith).trans
      (by rw [add_comm (1:ℝ)]; exact Real.add_one_le_exp _)
  have hθlt : θ < 1 := by linarith
  rw [incrementLaw_mgf a hθlt]
  apply ENNReal.ofReal_le_ofReal
  change (1-θ)⁻¹*((1-p)+p*Real.exp (θ*a)) ≤ _
  have hNum0 : 0 ≤ (1-p)+p*Real.exp (θ*a) := add_nonneg (sub_nonneg.mpr hp1)
    (mul_nonneg hp (Real.exp_pos _).le)
  calc
    _ ≤ Real.exp (θ+2*θ^2) * Real.exp (a*p*θ+16*θ^2) :=
      mul_le_mul (expGeom_mgf_bound hθ hθ1) hNum hNum0 (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change θ+2*θ^2+(a*p*θ+16*θ^2) ≤ (1+a*p)*θ+18*θ^2
      ring_nf
      rfl

theorem R41_actionMean_deriv_sign {μ : ℝ} (hμ : μ=1+Real.exp (-μ)) (a : ℝ) :
    (a<μ → 0<deriv actionMean a) ∧ (μ<a → deriv actionMean a<0) := by
  rw [(actionMean_hasDerivAt a).deriv]
  have hq : 1-actionP a=Real.exp a*actionP a := by
    unfold actionP
    field_simp
    <;> ring
  rw [hq]
  have h : actionP a-a*actionP a*(Real.exp a*actionP a) =
      (actionP a)^2*Real.exp a*(1+Real.exp (-a)-a) := by
    rw [Real.exp_neg]
    unfold actionP
    field_simp [show Real.exp a ≠ 0 from (Real.exp_pos _).ne']
    <;> ring
  rw [h]
  have hp : 0<actionP a^2*Real.exp a := by positivity [actionP_pos a]
  constructor
  · intro ha
    apply mul_pos hp
    have H := Real.exp_le_exp.mpr (show -μ≤ -a by linarith)
    linarith
  · intro ha
    apply mul_neg_of_pos_of_neg hp
    have H := Real.exp_le_exp.mpr (show -a≤ -μ by linarith)
    linarith

theorem R41_far_mean_gap {c μ : ℝ} (hμ : μ=1+Real.exp (-μ)) (hd : 1≤ |c-μ|) :
    (5/18*actionP 3)≤μ-actionMean c := by
  have hμ2 : μ≤2 := by
    have h0 : 0≤μ := by linarith [Real.exp_pos (-μ)]
    have H := Real.exp_le_exp.mpr (neg_nonpos.mpr h0)
    rw [Real.exp_zero] at H
    linarith
  have hDiff : Differentiable ℝ actionMean := fun a => (actionMean_hasDerivAt a).differentiableAt
  have hM : StrictMonoOn actionMean (Iic μ) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic μ) hDiff.continuous.continuousOn
    intro x hx
    rw [interior_Iic] at hx
    exact (R41_actionMean_deriv_sign hμ x).1 hx
  have hA : StrictAntiOn actionMean (Ici μ) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici μ) hDiff.continuous.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    exact (R41_actionMean_deriv_sign hμ x).2 hx
  by_cases hc : c≤μ
  · have he : c≤μ-1 := by rwa [abs_of_nonpos (sub_nonpos.mpr hc),neg_sub,le_sub_comm] at hd
    have h1 := R41_actionMean_quadratic_loss (show μ-1≤3 by linarith) hμ
      (show |μ-1-μ|≤1 by rw [show μ-1-μ = -1 by ring]; norm_num)
    have h2 := hM.monotoneOn (show c∈Iic μ from hc) (show μ-1∈Iic μ by simp) he
    rw [show μ-1-μ = -1 by ring] at h1
    linarith only [h1,h2]
  · have h' : μ≤c := le_of_not_ge hc
    have he : μ+1≤c := by rw [abs_of_nonneg (sub_nonneg.mpr h')] at hd; linarith
    have h1 := R41_actionMean_quadratic_loss (show μ+1≤3 by linarith) hμ
      (show |μ+1-μ|≤1 by rw [show μ+1-μ=1 by ring]; norm_num)
    have h2 := hA.antitoneOn (show μ+1∈Ici μ by simp) (show c∈Ici μ from h') he
    rw [show μ+1-μ=1 by ring] at h1
    linarith only [h1,h2]

theorem R41_actionLogMGF_global_upper {a θ : ℝ} (ha : 0≤a) (hθ : 0≤θ) (ht : θ≤1/2) :
    actionLogMGF a θ≤actionMean a*θ+18*θ^2 := by
  have E := ENNReal.toReal_mono ENNReal.ofReal_ne_top (R41_incrementLaw_mgf_refined ha hθ ht)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at E
  change (actionMGF a θ).toReal ≤ _ at E
  have hp := ENNReal.toReal_pos (actionMGF_pos a θ (by linarith)).ne'
    (actionMGF_ne_top a θ (by linarith))
  have H := Real.strictMonoOn_log.monotoneOn (show (actionMGF a θ).toReal∈Ioi 0 from hp)
    (show Real.exp (actionMean a*θ+18*θ^2)∈Ioi 0 from Real.exp_pos _) E
  rw [Real.log_exp] at H
  exact H


theorem R41_actionLogMGF_global_lower (a θ : ℝ) (hθ : 0≤θ) (ht : θ<1) :
    θ*actionMean a≤actionLogMGF a θ := by
  have hz : saddleMean a 0=actionMean a := by simp [saddleMean,actionMean,tiltedActionP]
  have hN : MonotoneOn (saddleMean a) (Iio 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iio (1:ℝ))
    · exact fun x hx => (R41_saddleMean_hasDerivAt_variance a x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Iio] at hx
      exact (R41_saddleMean_hasDerivAt_variance a x hx).differentiableAt.differentiableWithinAt
    intro x hx
    rw [interior_Iio] at hx
    rw [(R41_saddleMean_hasDerivAt_variance a x hx).deriv]
    unfold tiltedVariance
    have hp := tiltedActionP_nonneg a x
    have hq := sub_nonneg.mpr (tiltedActionP_le_one a x)
    positivity
  let f := fun x : ℝ => actionLogMGF a x-x*actionMean a
  have hd (x : ℝ) (hx : x<1) : HasDerivAt f (saddleMean a x-actionMean a) x := by
    have H := (saddleMean_hasDerivAt a x hx).sub ((hasDerivAt_id x).mul_const (actionMean a))
    convert H using 1
    · rfl
    · simp
  have hMo : MonotoneOn f (Icc 0 θ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) θ)
    · exact fun x hx => (hd x (hx.2.trans_lt ht)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (hx.2.trans ht)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    have hx1 := hx.2.trans ht
    rw [(hd x hx1).deriv]
    exact sub_nonneg.mpr (hz ▸ hN (by simp) hx1 hx.1.le)
  have H := hMo (show 0∈Icc 0 θ from ⟨le_rfl,hθ⟩) (show θ∈Icc 0 θ from ⟨hθ,le_rfl⟩) hθ
  have h0 : actionLogMGF a 0=0 := by rw [actionLogMGF_split a 0 (by norm_num)]; simp
  dsimp [f] at H
  rw [h0] at H
  linarith

theorem R41_far_MGF_gap {a c θ μ : ℝ} (hμ : μ=1+Real.exp (-μ))
    (hc : 0≤c) (hθ : 0≤θ) (ht : θ≤1/2)
    (ha : |a-μ|≤1) (hd : 1≤ |c-μ|) :
    Real.log (actionMGF c θ/actionMGF a θ).toReal≤
      -(5/18*actionP 3)*θ+2*θ*(a-μ)^2+18*θ^2 := by
  rw [R41_actionMGF_log_ratio a c θ (by linarith)]
  have H := R41_far_mean_gap hμ hd
  have hA := (abs_le.mp (actionMean_quadratic_remainder hμ ha)).2
  have hp := mul_le_mul_of_nonneg_right (actionP_le_one μ) (sq_nonneg (a-μ))
  have hs : |a-μ|^3 ≤ (a-μ)^2 := by
    rw [pow_succ,sq_abs]
    simpa using mul_le_mul_of_nonneg_left ha (sq_nonneg (a-μ))
  have hA' : μ-actionMean a≤2*(a-μ)^2 := by
    linarith only [hA,hs,hp,sq_nonneg (a-μ)]
  have hLoss := mul_le_mul_of_nonneg_right
    (show actionMean c-actionMean a≤ -(5/18*actionP 3)+2*(a-μ)^2 by linarith only [H,hA']) hθ
  have hU := R41_actionLogMGF_global_upper hc hθ ht
  have hL := R41_actionLogMGF_global_lower a θ hθ (by linarith)
  nlinarith only [hLoss,hU,hL]

#print axioms R41_far_mean_gap
#print axioms R41_actionLogMGF_global_upper
#print axioms R41_far_MGF_gap
end StrongMaximalEndpoint
