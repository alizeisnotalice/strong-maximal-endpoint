import FixedEdgeworthCentral
import ActualEdgeworthCDF

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 500000

private theorem fixedP_bounds (a : ℝ) : 0 ≤ fourierP a ∧ fourierP a ≤ 1 := by
  unfold fourierP
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a])⟩

theorem fixed_fourierVar_bounds {a : ℝ} (ha : |a| ≤ 3) :
    1 ≤ fourierVar a ∧ fourierVar a ≤ 10 := by
  have ⟨hp,hp1⟩ := fixedP_bounds a
  have hq : 0 ≤ 1-fourierP a := by linarith
  have hq1 : 1-fourierP a ≤ 1 := by linarith
  have hsq : a^2 ≤ 9 := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 3+|a| by positivity)]
  have h1 : a^2 * fourierP a ≤ 9 :=
    (mul_le_of_le_one_right (sq_nonneg a) hp1).trans hsq
  have h2 : a^2 * fourierP a * (1-fourierP a) ≤ 9 :=
    (mul_le_of_le_one_right (mul_nonneg (sq_nonneg a) hp) hq1).trans h1
  unfold fourierVar
  exact ⟨by linarith [mul_nonneg (mul_nonneg (sq_nonneg a) hp) hq], by linarith⟩

theorem fixed_fourierK3_abs_bound {a : ℝ} (ha : |a| ≤ 3) :
    |fourierK3 a| ≤ 29 := by
  have ⟨hp,hp1⟩ := fixedP_bounds a
  have hq : 0 ≤ 1-fourierP a := by linarith
  have hq1 : 1-fourierP a ≤ 1 := by linarith
  have hsign : |1-2*fourierP a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold fourierK3
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hp, abs_of_nonneg hq]
  rw [abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ ≤ (2 : ℝ)+3^3*1*1*1 := by gcongr
    _ = _ := by norm_num

theorem fixed_total_var_bounds {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 3) :
    (n : ℝ) ≤ ∑ i, fourierVar (a i) ∧ ∑ i, fourierVar (a i) ≤ 10*n := by
  constructor
  · simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (fixed_fourierVar_bounds (ha i)).1))
  · simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (fixed_fourierVar_bounds (ha i)).2))

theorem fixed_total_third_abs_bounds {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 3) :
    |∑ i, fourierK3 (a i)| ≤ 29*n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => fixed_fourierK3_abs_bound (ha i)))

/-- Explicit real standardization and central frequency error with uniform
bounded actions; the cutoffs depend only on n and u. -/
theorem fixedCentral_numeric {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ 3) (u : ℝ)
    (hu : |u|/Real.sqrt n ≤ 1/12)
    (hq : (29/6)*|u|^3/Real.sqrt n ≤ 1)
    (hr : 1054*|u|^4/(n:ℝ) ≤ 1) :
    let M := ∑ i, fourierMean (a i)
    let V := ∑ i, fourierVar (a i)
    let K := ∑ i, fourierK3 (a i)
    let s := Real.sqrt V
    ‖charFun (centeredScaledFixedLaw a M s) u - edgeCharacteristic (K/s^3) u‖ ≤
      Real.exp (-(u^2/2))*(2108*|u|^4 + (841/36)*|u|^6)/(n:ℝ) := by
  dsimp only
  let M := ∑ i, fourierMean (a i)
  let V := ∑ i, fourierVar (a i)
  let K := ∑ i, fourierK3 (a i)
  let s := Real.sqrt V
  let t := u/s
  let Q := (K:ℂ)*((t:ℂ)*Complex.I)^3/6
  let R := ∑ i, (|t|^4/2+13*|a i*t|^4)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hnV : (n:ℝ) ≤ V := (fixed_total_var_bounds a ha).1
  have hv : 0 < V := hnR.trans_le hnV
  have hs : 0 < s := Real.sqrt_pos.2 hv
  have ht : |t| ≤ |u|/Real.sqrt n := by
    dsimp [t]
    rw [abs_div, abs_of_pos hs]
    apply div_le_div_of_nonneg_left (abs_nonneg u) hsn
    exact Real.sqrt_le_sqrt hnV
  have hRt : R ≤ (n:ℝ)*1054*|t|^4 := by
    have hp (i : Fin n) : |a i*t|^4 ≤ (3*|t|)^4 := by
      rw [abs_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg t)) _
    have h (i : Fin n) : |t|^4/2+13*|a i*t|^4 ≤ 1054*|t|^4 := by
      calc
        _ ≤ |t|^4/2+13*(3*|t|)^4 := by linarith [hp i]
        _ ≤ _ := by nlinarith [show 0 ≤ |t|^4 by positivity]
    unfold R
    calc _ ≤ ∑ _i : Fin n, (1054:ℝ)*|t|^4 := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp [mul_assoc]
  have hQn : ‖Q‖ ≤ (29/6)*|u|^3/Real.sqrt n := by
    have hnorm : ‖Q‖ = |K| *|t|^3/6 := by
      unfold Q
      simp [norm_div,norm_mul,norm_pow, Real.norm_eq_abs]
    rw [hnorm]
    have hpow : |t|^3 ≤ (|u|/Real.sqrt n)^3 := pow_le_pow_left₀ (abs_nonneg _) ht _
    calc
      _ ≤ (29*(n:ℝ))*(|u|/Real.sqrt n)^3/6 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (fixed_total_third_abs_bounds a ha) hpow (by positivity) (by positivity)
      _ = _ := by
        rw [div_pow, pow_succ (Real.sqrt n) 2, Real.sq_sqrt hnR.le]
        field_simp [hnR.ne', hsn.ne']
        <;> ring
  have hRn : R ≤ 1054*|u|^4/(n:ℝ) := by
    refine hRt.trans ?_
    calc
      _ ≤ (n:ℝ)*1054*(|u|/Real.sqrt n)^4 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity)
      _ = _ := by
        rw [div_pow, show (Real.sqrt (n:ℝ))^4 = ((n:ℝ)^2) by
          rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hnR.le]]
        field_simp [hnR.ne']
        <;> ring
  have hnum := fixedCentral_fourier_remainder a u hv
    (by linarith [ht.trans hu]) (fun i => by
      rw [abs_mul]
      have hh := mul_le_mul (ha i) (ht.trans hu) (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 3)
      norm_num at hh ⊢
      linarith) (hQn.trans hq) (hRn.trans hr)
  change ‖charFun (centeredScaledFixedLaw a M s) u -
    Complex.ofReal (Real.exp (-(u^2/2)))*(1+Q)‖ ≤ Real.exp (-(u^2/2))*(2*R+‖Q‖^2) at hnum
  have hform : edgeCharacteristic (K/s^3) u =
     Complex.ofReal (Real.exp (-(u^2/2)))*(1+Q) := by
    have hp : (Complex.ofReal (K/s^3))*((u:ℂ)*Complex.I)^3/6 = Q := by
      unfold Q t
      simp only [Complex.ofReal_div, Complex.ofReal_pow]
      rw [show (u:ℂ)/(s:ℂ)*Complex.I = ((u:ℂ)*Complex.I)/(s:ℂ) by ring, div_pow]
      ring
    exact congrArg (fun z : ℂ => Complex.ofReal (Real.exp (-(u^2/2)))*(1+z)) hp
  change ‖charFun (centeredScaledFixedLaw a M s) u-edgeCharacteristic (K/s^3) u‖ ≤ _
  rw [hform]
  refine hnum.trans ?_
  have hQ2 := pow_le_pow_left₀ (norm_nonneg Q) hQn 2
  have hQform : ((29/6)*|u|^3/Real.sqrt n)^2 = (841/36)*|u|^6/(n:ℝ) := by
    rw [div_pow, Real.sq_sqrt hnR.le]
    ring
  rw [hQform] at hQ2
  calc
    _ ≤ Real.exp (-(u^2/2))*(2*(1054*|u|^4/(n:ℝ))+(841/36)*|u|^6/(n:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      linarith
    _ = _ := by ring

#print axioms fixedCentral_numeric
#print axioms fixed_total_var_bounds
#print axioms fixed_total_third_abs_bounds
end StrongMaximalEndpoint
