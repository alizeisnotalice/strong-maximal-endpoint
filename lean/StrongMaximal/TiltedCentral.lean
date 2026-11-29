import StrongMaximal.TiltedSpectrum
import BernoulliLogCubic

namespace StrongMaximalEndpoint
open MeasureTheory ProbabilityTheory

noncomputable def tiltedVariance (a θ : ℝ) : ℝ :=
  (1-θ)⁻¹^2+a^2*tiltedActionP a θ*(1-tiltedActionP a θ)

noncomputable def tiltedThird (a θ : ℝ) : ℝ :=
  2*(1-θ)⁻¹^3+a^3*tiltedActionP a θ*(1-tiltedActionP a θ)*(1-2*tiltedActionP a θ)

noncomputable def tiltedSpectralLog (a θ ξ : ℝ) : ℂ :=
  let p := tiltedActionP a θ
  let u := ((ξ/(1-θ):ℝ):ℂ)*Complex.I
  let v := ((a*ξ:ℝ):ℂ)*Complex.I
  Complex.log (1+(p:ℂ)*(Complex.exp v-1))-Complex.log (1-u)

noncomputable def tiltedSpectralCubic (a θ ξ : ℝ) : ℂ :=
  let w := (ξ:ℂ)*Complex.I
  (saddleMean a θ:ℂ)*w+(tiltedVariance a θ:ℂ)*w^2/2+(tiltedThird a θ:ℂ)*w^3/6

theorem tiltedVariance_pos (a θ : ℝ) (hθ : θ < 1) : 0 < tiltedVariance a θ := by
  unfold tiltedVariance
  have h0 := tiltedActionP_nonneg a θ
  have h1 := sub_nonneg.mpr (tiltedActionP_le_one a θ)
  exact add_pos_of_pos_of_nonneg (pow_pos (inv_pos.mpr (sub_pos.mpr hθ)) _)
    (mul_nonneg (mul_nonneg (sq_nonneg a) h0) h1)

theorem tiltedSpectralLog_cubic (a θ ξ : ℝ) (hθ : θ < 1)
    (hu : |ξ/(1-θ)| ≤ 1/2) (hv : |a*ξ| ≤ 1/4) :
    ‖tiltedSpectralLog a θ ξ - tiltedSpectralCubic a θ ξ‖ ≤
      |ξ/(1-θ)|^4/2+13*|a*ξ|^4 := by
  let p := tiltedActionP a θ
  let r := 1-θ
  let u := ((ξ/r:ℝ):ℂ)*Complex.I
  let v := ((a*ξ:ℝ):ℂ)*Complex.I
  have hp : ‖(p:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (tiltedActionP_nonneg a θ)]
    exact tiltedActionP_le_one a θ
  have hn : ‖v‖ = |a*ξ| := by unfold v; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul]
  have he := exponential_characteristic_log_cubic hu
  have hb := bernoulli_log_cubic (p:=(p:ℂ)) (w:=v) hp (hn ▸ hv)
  rw [hn] at hb
  change ‖-Complex.log (1-u)-(u+u^2/2+u^3/3)‖ ≤ _ at he
  have hsum : tiltedSpectralCubic a θ ξ =
      (u+u^2/2+u^3/3) +
      ((p:ℂ)*v+(p:ℂ)*(1-p)*v^2/2+(p:ℂ)*(1-p)*(1-2*(p:ℂ))*v^3/6) := by
    unfold tiltedSpectralCubic saddleMean tiltedVariance tiltedThird
    dsimp [u,v,p,r]
    push_cast
    ring
  unfold tiltedSpectralLog
  change ‖Complex.log (1+(p:ℂ)*(Complex.exp v-1))-Complex.log (1-u)-_‖ ≤ _
  rw [hsum, show Complex.log (1+(p:ℂ)*(Complex.exp v-1))-Complex.log (1-u) -
      ((u+u^2/2+u^3/3)+((p:ℂ)*v+(p:ℂ)*(1-p)*v^2/2+(p:ℂ)*(1-p)*(1-2*(p:ℂ))*v^3/6)) =
      (-Complex.log (1-u)-(u+u^2/2+u^3/3)) +
      (Complex.log (1+(p:ℂ)*(Complex.exp v-1))-
        ((p:ℂ)*v+(p:ℂ)*(1-p)*v^2/2+(p:ℂ)*(1-p)*(1-2*(p:ℂ))*v^3/6)) by ring]
  exact (norm_add_le _ _).trans (add_le_add he hb)

theorem tiltedSpectralLog_exp (a θ ξ : ℝ) (hθ : θ < 1) (hv : |a*ξ| ≤ 1/4) :
    Complex.exp (tiltedSpectralLog a θ ξ) = charFun (tiltedIncrement a θ) ξ := by
  let p := tiltedActionP a θ
  let r := 1-θ
  let u := ((ξ/r:ℝ):ℂ)*Complex.I
  let v := ((a*ξ:ℝ):ℂ)*Complex.I
  have hun : (1-u) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [u,Complex.mul_re] at hr
  have hp : ‖(p:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (tiltedActionP_nonneg a θ)]
    exact tiltedActionP_le_one a θ
  have hn : ‖v‖ = |a*ξ| := by unfold v; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul]
  have hv1 : ‖v‖ ≤ 1 := by rw [hn]; linarith
  have hh := (mul_le_mul hp (Complex.norm_exp_sub_one_le hv1) (norm_nonneg _) zero_le_one)
  rw [one_mul, hn] at hh
  have hb : 1+(p:ℂ)*(Complex.exp v-1) ≠ 0 := by
    intro h
    have h' : (p:ℂ)*(Complex.exp v-1) = -1 := by linear_combination h
    rw [← norm_mul, h', norm_neg, norm_one] at hh
    linarith
  change Complex.exp (Complex.log (1+(p:ℂ)*(Complex.exp v-1))-Complex.log (1-u)) = _
  rw [Complex.exp_sub, Complex.exp_log hb, Complex.exp_log hun,
    tiltedIncrement_charFun a θ ξ hθ]
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hθ).ne'
  change (1+(p:ℂ)*(Complex.exp v-1))/(1-u) =
    ((r:ℂ)/(r-(ξ:ℂ)*Complex.I)) * (((1-p:ℝ):ℂ)+(p:ℂ)*Complex.exp ((ξ:ℂ)*(a:ℂ)*Complex.I))
  have hu : (1-u)*(r:ℂ) = (r:ℂ)-(ξ:ℂ)*Complex.I := by
    unfold u
    push_cast
    field_simp [hr0]
  rw [← hu]
  have hexp : v = (ξ:ℂ)*(a:ℂ)*Complex.I := by unfold v; push_cast; ring
  rw [hexp]
  push_cast
  field_simp [hun,hr0]
  ring

#print axioms tiltedSpectralLog_cubic
#print axioms tiltedSpectralLog_exp

noncomputable def tiltedStandardDeviation (a θ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((n:ℝ)*tiltedVariance a θ)

/-- Actual standardized law underlying the tilted R41 density. -/
noncomputable def standardizedTiltedSum (a θ : ℝ) (n : ℕ) : Measure ℝ :=
  (centeredTiltedSum a θ n).map (fun x : ℝ => (tiltedStandardDeviation a θ n)⁻¹*x)

noncomputable def tiltedCubicPhase (a θ : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  let ξ := u / tiltedStandardDeviation a θ n
  ((n:ℝ)*tiltedThird a θ:ℝ) * ((ξ:ℂ)*Complex.I)^3/6

noncomputable def tiltedFourthBound (a θ : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  let ξ := u / tiltedStandardDeviation a θ n
  (n:ℝ)*(|ξ/(1-θ)|^4/2+13*|a*ξ|^4)

private theorem pureImaginary_exp_error {q R : ℂ}
    (hq : ‖q‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hqi : q.re = 0) :
    ‖Complex.exp (q+R)-(1+q)‖ ≤ 2*‖R‖+‖q‖^2 := by
  rw [show Complex.exp (q+R)-(1+q) =
    Complex.exp q*(Complex.exp R-1)+(Complex.exp q-1-q) by rw [Complex.exp_add]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_exp, hqi, Real.exp_zero, one_mul]
  exact add_le_add (Complex.norm_exp_sub_one_le hR) (Complex.norm_exp_sub_one_sub_id_le hq)

set_option maxHeartbeats 600000 in
/-- Gaussian and cubic approximation of the actual standardized tilted
sum on an explicit Taylor band. No inversion or abstract law is assumed. -/
theorem standardizedTiltedSum_fourier_remainder (a θ u : ℝ) {n : ℕ}
    (hn : 0 < n) (hθ : θ < 1)
    (hξ : |(u/tiltedStandardDeviation a θ n)/(1-θ)| ≤ 1/2)
    (haξ : |a*(u/tiltedStandardDeviation a θ n)| ≤ 1/4)
    (hQ : ‖tiltedCubicPhase a θ n u‖ ≤ 1) (hR : tiltedFourthBound a θ n u ≤ 1) :
    ‖charFun (standardizedTiltedSum a θ n) u -
      (Real.exp (-u^2/2):ℂ)*(1+tiltedCubicPhase a θ n u)‖ ≤
      Real.exp (-u^2/2)*(2*tiltedFourthBound a θ n u+‖tiltedCubicPhase a θ n u‖^2) := by
  let s := tiltedStandardDeviation a θ n
  let ξ := u/s
  let w := (ξ:ℂ)*Complex.I
  let Q := tiltedCubicPhase a θ n u
  let R := (n:ℂ)*(tiltedSpectralLog a θ ξ-tiltedSpectralCubic a θ ξ)
  have hvar : 0 < (n:ℝ)*tiltedVariance a θ := mul_pos (by exact_mod_cast hn) (tiltedVariance_pos a θ hθ)
  have hs : 0 < s := Real.sqrt_pos.2 hvar
  have hs2 : (s:ℂ)^2 = ((n:ℝ)*tiltedVariance a θ:ℝ) := by exact_mod_cast Real.sq_sqrt hvar.le
  have hsn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hGaussian : (((n:ℝ)*tiltedVariance a θ:ℝ):ℂ)*w^2/2 = ((-u^2/2:ℝ):ℂ) := by
    rw [← hs2]
    unfold w ξ
    push_cast
    rw [mul_pow, Complex.I_sq]
    field_simp [hsn]
  have hQre : Q.re = 0 := by
    unfold Q tiltedCubicPhase
    change ((((n:ℝ)*tiltedThird a θ:ℝ):ℂ)*w^3/6).re = 0
    unfold w
    rw [mul_pow, show Complex.I^3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    have hi : ((ξ:ℂ)^3).im = 0 := by rw [← Complex.ofReal_pow]; rfl
    simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, hi]
  have hsmall : ‖R‖ ≤ tiltedFourthBound a θ n u := by
    unfold R tiltedFourthBound
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (tiltedSpectralLog_cubic a θ ξ hθ hξ haξ) (Nat.cast_nonneg n)
  unfold standardizedTiltedSum
  rw [charFun_map_mul, show s⁻¹*u=ξ by unfold ξ; ring,
    centeredTiltedSum_charFun a θ ξ hθ n, ← tiltedSpectralLog_exp a θ ξ hθ haξ,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  have hlog : (n:ℂ)*tiltedSpectralLog a θ ξ + (ξ:ℂ)*(-(n:ℝ)*saddleMean a θ:ℝ)*Complex.I =
      ((-u^2/2:ℝ):ℂ)+(Q+R) := by
    rw [← hGaussian]
    unfold R Q tiltedCubicPhase tiltedSpectralCubic
    change _ = _ + ((((n:ℝ)*tiltedThird a θ:ℝ):ℂ)*w^3/6 + _)
    unfold w
    push_cast
    ring
  rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, ← mul_sub, norm_mul,
    Complex.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    ((pureImaginary_exp_error hQ (hsmall.trans hR) hQre).trans
      (by linarith only [hsmall])) (Real.exp_nonneg _)

/-- Explicit one-spatial-derivative weight in the same central estimate. -/
theorem standardizedTiltedSum_first_weight (a θ u : ℝ) {n : ℕ}
    (hn : 0 < n) (hθ : θ < 1)
    (hξ : |(u/tiltedStandardDeviation a θ n)/(1-θ)| ≤ 1/2)
    (haξ : |a*(u/tiltedStandardDeviation a θ n)| ≤ 1/4)
    (hQ : ‖tiltedCubicPhase a θ n u‖ ≤ 1) (hR : tiltedFourthBound a θ n u ≤ 1) :
    |u| * ‖charFun (standardizedTiltedSum a θ n) u -
      (Real.exp (-u^2/2):ℂ)*(1+tiltedCubicPhase a θ n u)‖ ≤
      |u| *Real.exp (-u^2/2)*(2*tiltedFourthBound a θ n u+‖tiltedCubicPhase a θ n u‖^2) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (standardizedTiltedSum_fourier_remainder a θ u hn hθ hξ haξ hQ hR) (abs_nonneg _)

#print axioms standardizedTiltedSum_fourier_remainder
#print axioms standardizedTiltedSum_first_weight

private theorem tilted_small_band_controls (a θ u : ℝ) {n : ℕ} (hn : 0 < n)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    let ξ := u/tiltedStandardDeviation a θ n
    |ξ/(1-θ)| ≤ 2*(|u| / Real.sqrt n) ∧ |a*ξ| ≤ 3*(|u| / Real.sqrt n) ∧
    ‖tiltedCubicPhase a θ n u‖ ≤ (43/6)*(|u|^3 / Real.sqrt n) ∧
    tiltedFourthBound a θ n u ≤ 1061*(|u|^4 / n) := by
  let r := 1-θ
  let f := Real.sqrt (n:ℝ)
  let s := tiltedStandardDeviation a θ n
  let ξ := u/s
  let p := tiltedActionP a θ
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hrh : (1:ℝ)/2 ≤ r := by dsimp [r]; linarith
  have hi : r⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hr).2 (by linarith)
  have hi0 : 0 < r⁻¹ := inv_pos.mpr hr
  have hi1 : 1 ≤ r⁻¹ := by
    rw [← one_div, le_div_iff₀ hr, one_mul]
    exact hr1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : 0 < f := Real.sqrt_pos.2 hn'
  have hf2 : f^2 = n := Real.sq_sqrt hn'.le
  have hν : 1 ≤ tiltedVariance a θ := by
    unfold tiltedVariance
    exact (one_le_pow₀ hi1).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (sq_nonneg _) (tiltedActionP_nonneg _ _))
        (sub_nonneg.mpr (tiltedActionP_le_one _ _))))
  have hfs : f ≤ s := Real.sqrt_le_sqrt
    (by simpa using mul_le_mul_of_nonneg_left hν hn'.le)
  have hs : 0 < s := hf.trans_le hfs
  have hξ : |ξ| ≤ |u|/f := by
    unfold ξ
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hf hfs
  have hab : |a*ξ| ≤ 3*(|u|/f) := by
    rw [abs_mul]
    exact mul_le_mul ha hξ (abs_nonneg _) (by norm_num)
  have hξr : |ξ/r| ≤ 2*(|u|/f) := by
    rw [abs_div, abs_of_pos hr, div_eq_mul_inv]
    exact (mul_le_mul hξ hi hi0.le (by positivity : 0 ≤ |u|/f)).trans_eq (mul_comm _ _)
  have hp : 0 ≤ p := tiltedActionP_nonneg _ _
  have hq : 0 ≤ 1-p := sub_nonneg.mpr (tiltedActionP_le_one _ _)
  have hp1 : p ≤ 1 := tiltedActionP_le_one _ _
  have hq1 : 1-p ≤ 1 := by linarith
  have hc : |1-2*p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hk : |tiltedThird a θ| ≤ 43 := by
    unfold tiltedThird
    change |2*r⁻¹^3+a^3*p*(1-p)*(1-2*p)| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*r⁻¹^3),
      abs_mul _ (1-2*p), abs_mul _ (1-p), abs_mul (a^3) p, abs_pow,
      abs_of_nonneg hp, abs_of_nonneg hq]
    have hi3 := pow_le_pow_left₀ hi0.le hi 3
    have ha3' := pow_le_pow_left₀ (abs_nonneg a) ha 3
    have ha3 : |a|^3 ≤ 27 := ha3'.trans (by norm_num)
    have h1 : |a|^3*p ≤ 27 :=
      (mul_le_mul ha3 hp1 hp (by norm_num : (0:ℝ) ≤ 27)).trans_eq (mul_one _)
    have h2 : |a|^3*p*(1-p) ≤ 27 :=
      (mul_le_mul h1 hq1 hq (by norm_num : (0:ℝ) ≤ 27)).trans_eq (mul_one _)
    have h3 : |a|^3*p*(1-p)*|1-2*p| ≤ 27 :=
      (mul_le_mul h2 hc (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 27)).trans_eq (mul_one _)
    linarith only [hi3,h3]
  have hpow3 : |ξ|^3 ≤ (|u|/f)^3 := pow_le_pow_left₀ (abs_nonneg _) hξ 3
  have hQ : ‖tiltedCubicPhase a θ n u‖ ≤ (43/6)*(|u|^3/f) := by
    unfold tiltedCubicPhase
    change ‖(((n:ℝ)*tiltedThird a θ:ℝ):ℂ)*((ξ:ℂ)*Complex.I)^3/6‖ ≤ _
    rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hn'.le, show ‖(6:ℂ)‖=6 by norm_num]
    have hh := mul_le_mul hk hpow3 (pow_nonneg (abs_nonneg _) _) (by norm_num)
    calc
      _ ≤ (n:ℝ)*(43*(|u|/f)^3)/6 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hh hn'.le
      _ = _ := by rw [← hf2]; field_simp [hf.ne'] <;> ring
  have hR : tiltedFourthBound a θ n u ≤ 1061*(|u|^4/(n:ℝ)) := by
    unfold tiltedFourthBound
    change (n:ℝ)*(|ξ/r|^4/2+13*|a*ξ|^4) ≤ _
    have hp1 := pow_le_pow_left₀ (abs_nonneg _) hξr 4
    have hp2 := pow_le_pow_left₀ (abs_nonneg _) hab 4
    calc
      _ ≤ (n:ℝ)*((2*(|u|/f))^4/2+13*(3*(|u|/f))^4) :=
        mul_le_mul_of_nonneg_left (by linarith only [hp1,hp2]) hn'.le
      _ = _ := by rw [← hf2]; field_simp [hf.ne'] <;> ring
  exact ⟨hξr,hab,hQ,hR⟩

/-- Numerical band and polynomial majorant for the first derivative's
standardized Fourier error. Every constraint is explicit in n and u. -/
theorem standardizedTiltedSum_first_weight_numeric (a θ u : ℝ) {n : ℕ}
    (hn : 0 < n) (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hband : |u| / Real.sqrt n ≤ 1/12)
    (hc : (43/6:ℝ)*(|u|^3 / Real.sqrt n) ≤ 1)
    (hr : 1061*(|u|^4 / (n:ℝ)) ≤ 1) :
    |u| * ‖charFun (standardizedTiltedSum a θ n) u -
      (Real.exp (-u^2/2):ℂ)*(1+tiltedCubicPhase a θ n u)‖ ≤
      |u| *Real.exp (-u^2/2)*((2122*|u|^4+(1849/36:ℝ)*|u|^6)/(n:ℝ)) := by
  obtain ⟨hΞ,hA,hC,hR⟩ := tilted_small_band_controls a θ u hn ha hθ0 hθ
  have hbase := standardizedTiltedSum_first_weight a θ u hn (by linarith)
    (hΞ.trans (by linarith)) (hA.trans (by linarith)) (hC.trans hc) (hR.trans hr)
  refine hbase.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hC 2
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have heq : ((43/6:ℝ)*(|u|^3/Real.sqrt n))^2 = (1849/36:ℝ)*|u|^6/(n:ℝ) := by
    rw [mul_pow, div_pow (|u|^3), Real.sq_sqrt hn'.le]
    ring
  rw [heq] at hSq
  rw [add_div]
  exact (add_le_add (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 2)) hSq).trans_eq (by ring)

#print axioms standardizedTiltedSum_first_weight_numeric

theorem tiltedCubicPhase_norm_le (a θ u : ℝ) {n : ℕ} (hn : 0 < n)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    ‖tiltedCubicPhase a θ n u‖ ≤ (43/6)*(|u|^3/Real.sqrt n) :=
  (tilted_small_band_controls a θ u hn ha hθ0 hθ).2.2.1

#print axioms tiltedCubicPhase_norm_le
end StrongMaximalEndpoint
