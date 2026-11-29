import StrongMaximal.TiltedDensityDerivativeBounds

namespace StrongMaximalEndpoint

theorem tiltedStd_sq (a θ : ℝ) (n : ℕ) (hθ : θ < 1) :
    tiltedStandardDeviation a θ n ^ 2 = (n:ℝ)*tiltedVariance a θ := by
  unfold tiltedStandardDeviation
  exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (tiltedVariance_pos a θ hθ).le)

theorem tiltedVariance_one_le (a θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    1 ≤ tiltedVariance a θ := by
  unfold tiltedVariance
  have hr : 0 < 1-θ := by linarith
  have hi : 1 ≤ (1-θ)⁻¹ := by
    rw [← one_div,le_div_iff₀ hr]
    linarith
  have hB := mul_nonneg (mul_nonneg (sq_nonneg a) (tiltedActionP_nonneg a θ))
    (sub_nonneg.mpr (tiltedActionP_le_one a θ))
  nlinarith [sq_nonneg ((1-θ)⁻¹-1)]

theorem tiltedStd_succ_le_two (a θ : ℝ) {t : ℕ} (ht : 0 < t) (hθ : θ < 1) :
    tiltedStandardDeviation a θ (t+1) ≤ 2*tiltedStandardDeviation a θ t := by
  let s := tiltedStandardDeviation a θ t
  let u := tiltedStandardDeviation a θ (t+1)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hν := tiltedVariance_pos a θ hθ
  have hs : s^2 = (t:ℝ)*tiltedVariance a θ := tiltedStd_sq a θ t hθ
  have hu : u^2 = ((t:ℝ)+1)*tiltedVariance a θ := by simpa using tiltedStd_sq a θ (t+1) hθ
  have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h := mul_le_mul_of_nonneg_right ht1 hν.le
  nlinarith only [hs,hu,h,hs0,hu0,sq_nonneg s]

theorem tiltedThird_abs_le_43 (a θ : ℝ) (ha : |a| ≤ 3) (hθ : θ ≤ 1/12) :
    |tiltedThird a θ| ≤ 43 := by
  let p := tiltedActionP a θ
  have hp : 0 ≤ p := tiltedActionP_nonneg a θ
  have hp1 : p ≤ 1 := tiltedActionP_le_one a θ
  have hr : 0 < 1-θ := by linarith
  have hi : (1-θ)⁻¹ ≤ 2 := by
    rw [← one_div,div_le_iff₀ hr]
    linarith
  have hp' : |1-2*p| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have hA3 := pow_le_pow_left₀ (abs_nonneg a) ha 3
  have hR3 := pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hi 3
  change |2*(1-θ)⁻¹^3+a^3*p*(1-p)*(1-2*p)| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*(1-θ)⁻¹^3)]
  simp only [abs_mul,abs_pow,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hp1)]
  have hX : |a|^3*p*(1-p)*|1-2*p| ≤ 27 := by
    calc
      _ ≤ (27:ℝ)*1*1*1 :=
        mul_le_mul (mul_le_mul (mul_le_mul (by norm_num at hA3 ⊢; exact hA3) hp1 hp (by norm_num))
          (by linarith) (by linarith) (by norm_num)) hp' (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hR3' : (1-θ)⁻¹^3 ≤ (8:ℝ) := hR3.trans_eq (by norm_num)
  linarith only [hX,hR3']

theorem tiltedSkewness_abs_le_invStd (a θ : ℝ) {n : ℕ} (hn : 0 < n)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) :
    |tiltedSkewness a θ n| ≤ 43/tiltedStandardDeviation a θ n := by
  let s := tiltedStandardDeviation a θ n
  have hθ1 : θ < 1 := by linarith
  have hs : 0 < s := tiltedStandardDeviation_pos a θ hn hθ1
  have hsq : s^2 = (n:ℝ)*tiltedVariance a θ := tiltedStd_sq a θ n hθ1
  have hnle : (n:ℝ) ≤ s^2 := by
    rw [hsq]
    simpa using mul_le_mul_of_nonneg_left (tiltedVariance_one_le a θ hθ0 hθ1) (Nat.cast_nonneg n)
  have ht := tiltedThird_abs_le_43 a θ ha hθ
  change |(n:ℝ)*tiltedThird a θ/s^3| ≤ _
  change |(n:ℝ)*tiltedThird a θ / s^3| ≤ 43/s
  rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_of_nonneg (pow_nonneg hs.le _)]
  calc
    _ ≤ (s^2*43)/s^3 := div_le_div_of_nonneg_right
      (mul_le_mul hnle ht (abs_nonneg _) (by positivity)) (by positivity)
    _ = _ := by field_simp [hs.ne']

theorem R41_cutoff_exp_inverse (n : ℕ) (hn : 0 < n) {A : ℝ} (hA : 0 < A) :
    Real.exp (-(numericTiltedCutoff n)^2/A) ≤ (6*16^6*A^3)/(n:ℝ) := by
  let q := (n:ℝ)^(1/6:ℝ)
  let L := numericTiltedCutoff n
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq6 : q^6 = (n:ℝ) := by
    unfold q
    rw [← Real.rpow_mul_natCast hnr.le]
    norm_num
  have hL6 : L^6 = (n:ℝ)/16^6 := by
    change (q/16)^6 = _
    rw [div_pow,hq6]
  have hL : 0 < L := by unfold L numericTiltedCutoff; positivity
  have hx : 0 < L^2/A := div_pos (pow_pos hL _) hA
  have hpow : (L^2/A)^3 = (n:ℝ)/(16^6*A^3) := by
    rw [div_pow,← pow_mul, show (2:ℕ)*3=6 by decide,hL6,div_div]
  have h := Real.pow_div_factorial_le_exp (x := L^2/A) hx.le 3
  norm_num at h
  change Real.exp (-L^2/A) ≤ _
  rw [show -L^2/A = -(L^2/A) by ring, Real.exp_neg]
  have hh := one_div_le_one_div_of_le (by positivity : 0 < (L^2/A)^3/6) h
  have hh' : (Real.exp (L^2/A))⁻¹ ≤ 6/(L^2/A)^3 := by
    simpa [one_div_div,one_div] using hh
  exact hh'.trans_eq (by rw [hpow,div_div_eq_mul_div]; ring)

noncomputable def R41_geomConst (j : ℕ) : ℝ :=
  4*(26:ℝ)^(j+1)*((j+2).factorial:ℝ)/(Real.log (Real.sqrt 2))^(j+2)

theorem R41_geomConst_nonneg (j : ℕ) : 0 ≤ R41_geomConst j := by
  unfold R41_geomConst
  have h := (Real.lt_sqrt (by norm_num : 0 ≤ (1:ℝ))).2 (by norm_num : (1:ℝ)^2 < 2)
  have hd := Real.log_pos h
  positivity

theorem R41_geometric_spectral_tail (a θ : ℝ) (m j : ℕ) (hm : j+2 ≤ m)
    (ha : |a| ≤ 3) (hθ : θ ≤ 1/12) :
    let n := m+(j+2)
    2*(1/Real.sqrt 2)^m*(tiltedStandardDeviation a θ n)^(j+1) ≤
      R41_geomConst j/(n:ℝ) := by
  let n := m+(j+2)
  let s := tiltedStandardDeviation a θ n
  let d := Real.log (Real.sqrt 2)
  let F := ((j+2).factorial:ℝ)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hnm : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show n ≤ 2*m by unfold n; omega)
  have hθ1 : θ < 1 := by linarith
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hν := tiltedVariance_le_thirteen a θ ha hθ
  have hs13 : s^2 ≤ 13*(n:ℝ) := by
    rw [show s^2 = (n:ℝ)*tiltedVariance a θ from tiltedStd_sq a θ n hθ1]
    nlinarith [mul_le_mul_of_nonneg_left hν hn0.le]
  have hb : s ≤ 13*(n:ℝ) := by
    by_contra! h
    have h2 := mul_lt_mul_of_pos_right h (show 0 < 13*(n:ℝ) by positivity)
    have h3 := mul_lt_mul_of_pos_left h (show 0 < s by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hn1 hn0.le]
  have hs26 : s^(j+1) ≤ (26*(m:ℝ))^(j+1) :=
    pow_le_pow_left₀ hs (hb.trans (by linarith)) _
  have hroot : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hd : 0 < d := Real.log_pos hroot
  have hF : 0 < F := by unfold F; exact_mod_cast Nat.factorial_pos _
  have hE : (1/Real.sqrt 2)^m ≤ F/(d*(m:ℝ))^(j+2) := by
    have hd0 := mul_pos hd hm0
    have h := Real.pow_div_factorial_le_exp (x := d*(m:ℝ)) hd0.le (j+2)
    have he : 1/Real.sqrt 2 = Real.exp (-d) := by
      unfold d; rw [Real.exp_neg,Real.exp_log (zero_lt_one.trans hroot),one_div]
    rw [he,← Real.exp_nat_mul,show (m:ℝ)*(-d)=-(d*m) by ring,Real.exp_neg]
    have hi := one_div_le_one_div_of_le (div_pos (pow_pos hd0 _) hF) h
    simpa [one_div_div,one_div] using hi
  change 2*(1/Real.sqrt 2)^m*s^(j+1) ≤ _
  have hmul := mul_le_mul hE hs26 (pow_nonneg hs _) (by positivity : 0 ≤ F/(d*(m:ℝ))^(j+2))
  calc
    _ ≤ 2*((F/(d*(m:ℝ))^(j+2))*(26*(m:ℝ))^(j+1)) := by nlinarith
    _ = (R41_geomConst j/2)/(m:ℝ) := by
      unfold R41_geomConst
      change _ = (4*26^(j+1)*F/d^(j+2)/2)/(m:ℝ)
      rw [mul_pow,mul_pow,show (m:ℝ)^(j+2) = (m:ℝ)^(j+1)*m by rw [← pow_succ]]
      field_simp [hm0.ne',hd.ne']
      <;> ring
    _ ≤ _ := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (R41_geomConst_nonneg j) hn0 (by linarith)

private theorem R41_gaussMoment_nonneg (b : ℝ) (j : ℕ) : 0 ≤ gaussianPowerMoment b j := by
  unfold gaussianPowerMoment
  exact MeasureTheory.integral_nonneg fun _ => by positivity

noncomputable def R41_errorConst (j : ℕ) : ℝ :=
  2122*gaussianPowerMoment (1/2) (j+4)+(1849/36)*gaussianPowerMoment (1/2) (j+6)+
    (6*16^6*104^3)*gaussianPowerMoment (1/104) j +
    (6*16^6*4^3)*(gaussianPowerMoment (1/4) j+8*gaussianPowerMoment (1/4) (j+3)) +
    R41_geomConst j

theorem R41_tiltedOrderBudget_le (a θ : ℝ) (m j : ℕ) (hm : j+2 ≤ m)
    (ha : |a| ≤ 3) (hθ : θ ≤ 1/12) :
    tiltedOrderBudget a θ m j ≤ R41_errorConst j/((m+(j+2):ℕ):ℝ) := by
  let n := m+(j+2)
  have hn : 0 < n := by unfold n; omega
  let A := gaussianPowerMoment (1/104) j
  let B := gaussianPowerMoment (1/4) j+8*gaussianPowerMoment (1/4) (j+3)
  have hA : 0 ≤ A := R41_gaussMoment_nonneg _ _
  have hB : 0 ≤ B := by
    unfold B
    positivity [R41_gaussMoment_nonneg (1/4) j,R41_gaussMoment_nonneg (1/4) (j+3)]
  have hE1 := mul_le_mul_of_nonneg_right (R41_cutoff_exp_inverse n hn (A:=104) (by norm_num)) hA
  have hE2 := mul_le_mul_of_nonneg_right (R41_cutoff_exp_inverse n hn (A:=4) (by norm_num)) hB
  have hG := R41_geometric_spectral_tail a θ m j hm ha hθ
  unfold tiltedOrderBudget
  dsimp only
  change _ + _ + _ + _ ≤ _
  refine (add_le_add (add_le_add (add_le_add le_rfl hE1) hE2) hG).trans_eq ?_
  unfold R41_errorConst A B
  ring

theorem R41_actualTiltedOrderBudget_le (a θ : ℝ) (m j : ℕ) (hm : j+2 ≤ m)
    (ha : |a| ≤ 3) (hθ : θ ≤ 1/12) :
    actualTiltedOrderBudget a θ m j ≤ gaussianPowerMoment (1/104) j+R41_geomConst j := by
  have hg := R41_geometric_spectral_tail a θ m j hm ha hθ
  have hn : 1 ≤ ((m+(j+2):ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+(j+2) by omega)
  unfold actualTiltedOrderBudget
  refine add_le_add le_rfl (hg.trans ?_)
  apply (div_le_iff₀ (by positivity)).2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (R41_geomConst_nonneg j)

#print axioms R41_tiltedOrderBudget_le
#print axioms R41_actualTiltedOrderBudget_le
#print axioms R41_cutoff_exp_inverse
#print axioms R41_geometric_spectral_tail
#print axioms tiltedStd_succ_le_two
#print axioms tiltedSkewness_abs_le_invStd
end StrongMaximalEndpoint
