import StrongMaximal.MatchedCubicJet
import BernoulliLogCubic

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def actionLogMGF (a θ : ℝ) : ℝ :=
  Real.log ((∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂incrementLaw a).toReal)

theorem actionLogMGF_split (a θ : ℝ) (hθ : θ < 1) :
    actionLogMGF a θ =
      Real.log (1+actionP a*(Real.exp (a*θ)-1))-Real.log (1-θ) := by
  have hB : 0 < (1-actionP a)+actionP a*Real.exp (a*θ) :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr (actionP_le_one a))
      (mul_pos (actionP_pos a) (Real.exp_pos _))
  have hd : 0 < 1-θ := sub_pos.mpr hθ
  unfold actionLogMGF
  rw [incrementLaw_mgf a hθ]
  change Real.log (ENNReal.ofReal ((1-θ)⁻¹ *
    ((1-actionP a)+actionP a*Real.exp (θ*a)))).toReal = _
  rw [mul_comm θ a, ENNReal.toReal_ofReal (mul_nonneg (inv_pos.mpr hd).le hB.le),
    Real.log_mul (inv_ne_zero hd.ne') hB.ne', Real.log_inv]
  rw [show 1+actionP a*(Real.exp (a*θ)-1) =
      (1-actionP a)+actionP a*Real.exp (a*θ) by ring]
  ring

/-- Actual real log MGF, not the imaginary-axis characteristic function:
explicit quartic error including both independent increment factors. -/
theorem actionLogMGF_cubic_remainder (a θ : ℝ) (hθ : |θ| ≤ 1/2) (haθ : |a*θ| ≤ 1/4) :
    |actionLogMGF a θ-logMGFCubicJet a θ| ≤ |θ|^4/2+13*|a*θ|^4 := by
  let p := actionP a
  let w := a*θ
  have hp : 0 ≤ p := (actionP_pos a).le
  have h1 : ‖(p : ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg hp]; exact actionP_le_one a
  have ht : θ < 1 := by linarith [le_abs_self θ]
  have hB : 0 ≤ 1+p*(Real.exp w-1) := by
    have hh := mul_nonneg hp (Real.exp_pos w).le
    linarith [actionP_le_one a]
  have Hbern := bernoulli_log_cubic (p:=(p:ℂ)) (w:=(w:ℂ)) h1
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact haθ)
  have HB : |Real.log (1+p*(Real.exp w-1)) -
        (p*w+p*(1-p)*w^2/2+p*(1-p)*(1-2*p)*w^3/6)| ≤ 13*|w|^4 := by
    rw [← Complex.ofReal_exp] at Hbern
    have he : (((1+p*(Real.exp w-1):ℝ):ℂ)) =
        1+(p:ℂ)*((Real.exp w:ℝ)-1) := by push_cast; rfl
    rw [← he, ← Complex.ofReal_log hB] at Hbern
    have hpw : (((p*w+p*(1-p)*w^2/2+p*(1-p)*(1-2*p)*w^3/6:ℝ):ℂ)) =
        (p:ℂ)*(w:ℂ)+(p:ℂ)*(1-p)*(w:ℂ)^2/2+
          (p:ℂ)*(1-p)*(1-2*(p:ℂ))*(w:ℂ)^3/6 := by push_cast; rfl
    rw [← hpw, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at Hbern
    exact Hbern
  have HElog := log_one_add_cubic (z:=((-θ:ℝ):ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hθ)
  have HE : |-Real.log (1-θ)-(θ+θ^2/2+θ^3/3)| ≤ |θ|^4/2 := by
    have hpos : 0 ≤ 1-θ := by linarith
    have hx : (((1-θ:ℝ):ℂ)) = 1+((-θ:ℝ):ℂ) := by push_cast; ring
    have hy : (((-θ-(-θ)^2/2+(-θ)^3/3:ℝ):ℂ)) =
        ((-θ:ℝ):ℂ)-((-θ:ℝ):ℂ)^2/2+((-θ:ℝ):ℂ)^3/3 := by push_cast; rfl
    rw [← hx, ← Complex.ofReal_log hpos, ← hy, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at HElog
    rw [show -Real.log (1-θ)-(θ+θ^2/2+θ^3/3) =
       -(Real.log (1-θ)-(-θ-(-θ)^2/2+(-θ)^3/3)) by ring, abs_neg]
    exact HElog
  rw [actionLogMGF_split a θ ht]
  have he : Real.log (1+actionP a*(Real.exp (a*θ)-1))-Real.log (1-θ) -
      logMGFCubicJet a θ =
      (-Real.log (1-θ)-(θ+θ^2/2+θ^3/3)) +
      (Real.log (1+p*(Real.exp w-1)) -
        (p*w+p*(1-p)*w^2/2+p*(1-p)*(1-2*p)*w^3/6)) := by
    unfold logMGFCubicJet actionMean actionVariance actionThird
    dsimp [p,w]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add HE HB)

#print axioms actionLogMGF_split
#print axioms actionLogMGF_cubic_remainder

/-- Near-reference genuine real MGF R41 remainder relative to the cubic
leading term of D_ex. No analytic Taylor remainder is assumed. -/
theorem actionLogMGF_matched_quartic {μ u v η : ℝ}
    (hμ : μ = 1+Real.exp (-μ)) (hη : 0 ≤ η) (hη1 : η ≤ 1/12)
    (hu : |u| * η ≤ 1) (hv : |v| * η ≤ 1) :
    actionLogMGF (μ+v*η) η - actionLogMGF (μ+u*η) η -
      actionP μ/8*(μ-2*u)^2*η^3 ≤
      -actionP μ/8*(μ-2*v)^2*η^3 +
      (2107+(11/9:ℝ)*(|u|^3+|v|^3)+45*(u^2+v^2)+(181/6:ℝ)*(|u|+|v|))*η^4 := by
  have hm0 : 0 ≤ μ := by linarith [Real.exp_pos (-μ)]
  have hm2 : |μ| ≤ 2 := by
    have hh := Real.exp_le_exp.mpr (show -μ ≤ 0 by linarith)
    rw [Real.exp_zero] at hh
    rw [abs_of_nonneg hm0]
    linarith
  have one_side (x : ℝ) (hx : |x| * η ≤ 1) :
      |actionLogMGF (μ+x*η) η-logMGFCubicJet (μ+x*η) η| ≤ (2107/2:ℝ)*η^4 := by
    have ha : |μ+x*η| ≤ 3 := by
      have hh := abs_add_le μ (x*η)
      rw [abs_mul, abs_of_nonneg hη] at hh
      linarith
    have hprod : |(μ+x*η)*η| ≤ 3*η := by
      rw [abs_mul, abs_of_nonneg hη]
      exact mul_le_mul_of_nonneg_right ha hη
    have ht : |η| ≤ 1/2 := by rw [abs_of_nonneg hη]; linarith
    have ht' : |(μ+x*η)*η| ≤ 1/4 := hprod.trans (by linarith)
    have hbound := actionLogMGF_cubic_remainder (μ+x*η) η ht ht'
    have hp := pow_le_pow_left₀ (abs_nonneg _) hprod 4
    have hp' := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 13)
    rw [abs_of_nonneg hη] at hbound
    calc
      _ ≤ _ := hbound
      _ ≤ η^4/2+13*(3*η)^4 := add_le_add (le_refl (η^4/2)) hp'
      _ = _ := by ring
  have ha := (abs_le.mp (one_side u hu)).1
  have hc := (abs_le.mp (one_side v hv)).2
  have hpoly := logMGFCubicJet_matched_quartic hμ hη hu hv
  linarith only [ha,hc,hpoly]

#print axioms actionLogMGF_matched_quartic
end StrongMaximalEndpoint
