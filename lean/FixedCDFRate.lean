import FixedCDFApply

namespace StrongMaximalEndpoint
open MeasureTheory Set

private theorem paper_cutoff_powers (N : ℕ) (hN : 0 < N) :
    let L := numericTiltedCutoff N
    0 < L ∧ L^6 = (N:ℝ)/16^6 ∧ L ≤ Real.sqrt N := by
  let q := (N:ℝ)^(1/6:ℝ)
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hq : 1 ≤ q := Real.one_le_rpow hN1 (by norm_num)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq6 : q^6 = (N:ℝ) := by
    unfold q
    rw [← Real.rpow_mul_natCast hNR.le]
    norm_num
  have hq3 : q^3 = Real.sqrt N := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq hNR.le (pow_nonneg hq0.le _)).2
    rw [← pow_mul, show (3:ℕ)*2=6 by decide, hq6]
  have h13 : q ≤ q^3 := by
    have hh := one_le_pow₀ hq (n := 2)
    nlinarith only [mul_nonneg hq0.le (sub_nonneg.mpr hh)]
  change (0:ℝ) < q/16 ∧ (q/16)^6 = (N:ℝ)/16^6 ∧ q/16 ≤ Real.sqrt N
  exact ⟨by positivity, by rw [div_pow, hq6], by linarith [hq3,h13]⟩

private theorem exp_neg_le_six_invCube {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 6/x^3 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 3
  norm_num at h
  rw [Real.exp_neg]
  have hp := one_div_le_one_div_of_le (by positivity : (0:ℝ)<x^3/6) h
  simpa [one_div_div, one_div] using hp

private theorem exp_cutoff_inverse (N : ℕ) (hN : 0 < N) {A : ℝ} (hA : 0 < A) :
    Real.exp (-(numericTiltedCutoff N)^2/A) ≤ (6*16^6*A^3)/(N:ℝ) := by
  let L := numericTiltedCutoff N
  have H := paper_cutoff_powers N hN
  change 0 < L ∧ L^6=(N:ℝ)/16^6 ∧ L ≤ Real.sqrt N at H
  have hx : 0 < L^2/A := div_pos (pow_pos H.1 _) hA
  have hp : (L^2/A)^3 = (N:ℝ)/(16^6*A^3) := by
    rw [div_pow, ← pow_mul, show (2:ℕ)*3=6 by decide, H.2.1, div_div]
  change Real.exp (-L^2/A) ≤ _
  rw [show -L^2/A = -(L^2/A) by ring]
  calc
    _ ≤ 6/(L^2/A)^3 := exp_neg_le_six_invCube hx
    _ = _ := by rw [hp, div_div_eq_mul_div]; ring

private theorem geometric_sqrt_tail_le {n : ℕ} (hn : 0<n) :
    (1/Real.sqrt 2)^n ≤ (2/(Real.log (Real.sqrt 2)))/(n+1:ℝ) := by
  let b := Real.sqrt 2
  let d := Real.log b
  have hb : 1 < b := by
    unfold b
    exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hd : 0 < d := Real.log_pos hb
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hN : (n:ℝ)+1 ≤ 2*n := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hx : 0 < d*(n:ℝ) := mul_pos hd hnR
  have h := Real.pow_div_factorial_le_exp (d*(n:ℝ)) hx.le 1
  norm_num at h
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb1 : 1/b = Real.exp (-d) := by rw [Real.exp_neg, Real.exp_log hb0, one_div]
  change (1/b)^n ≤ _
  rw [hb1, ← Real.exp_nat_mul, show (n:ℝ)*(-d)=-(d*(n:ℝ)) by ring, Real.exp_neg]
  have H := one_div_le_one_div_of_le hx h
  rw [one_div] at H
  refine H.trans ?_
  change 1/(d*(n:ℝ)) ≤ (2/d)/((n:ℝ)+1)
  apply (le_div_iff₀ (by positivity)).2
  rw [one_div_mul_eq_div]
  apply (div_le_div_iff₀ hx hd).2
  nlinarith only [mul_le_mul_of_nonneg_left hN hd.le]

noncomputable def edgeCDFRateConst : ℝ :=
  9000 + 2*(Real.sqrt (80*Real.pi)*(6*16^6*80^3)+2/Real.log (Real.sqrt 2)) +
    (6*16^6*4^3)*|gaussianResidualTailMass|

theorem actual_fixed_Edgeworth_O_inv {n : ℕ} (hn : 0<n)
    (hlarge : 16^6 ≤ n+1) (a : Fin (n+1) → ℝ) (ha : ∀ i, |a i| ≤ 3) (z : ℝ) :
    let s := Real.sqrt (∑ i, fourierVar (a i))
    let c := ∑ i, fourierMean (a i)
    let k := (∑ i, fourierK3 (a i))/s^3
    |(centeredScaledFixedLaw a c s (Iic z)).toReal -
     ((∫ x in Iic z, edgeG x) - k/6*edgeG2 z)| ≤ edgeCDFRateConst/(n+1:ℝ) := by
  let N := n+1
  let L := numericTiltedCutoff N
  let s := Real.sqrt (∑ i, fourierVar (a i))
  have hN : 0 < N := by unfold N; omega
  have hnR : (0:ℝ) < N := by exact_mod_cast hN
  have H := paper_cutoff_powers N hN
  change 0 < L ∧ L^6=(N:ℝ)/16^6 ∧ L ≤ Real.sqrt N at H
  have hh : (16:ℝ)^6 ≤ (N:ℝ) := by exact_mod_cast hlarge
  have hL : 1 ≤ L := by
    by_contra! h
    have := pow_lt_pow_left₀ h H.1.le (by decide : 6 ≠ 0)
    norm_num at this
    rw [H.2.1] at this
    have hh' : (1:ℝ) ≤ (N:ℝ)/16^6 := (le_div_iff₀ (by norm_num : (0:ℝ)<16^6)).2 (by simpa using hh)
    exact (not_lt_of_ge hh') this
  have hls : L ≤ s := H.2.2.trans (Real.sqrt_le_sqrt (fixed_total_var_bounds a ha).1)
  refine (actual_fixed_Edgeworth_uniform hn a ha z hL hls).trans ?_
  have h80 := exp_cutoff_inverse N hN (A := 80) (by norm_num)
  have h4 := exp_cutoff_inverse N hN (A := 4) (by norm_num)
  have hgeo := geometric_sqrt_tail_le hn
  have h80' := mul_le_mul_of_nonneg_left h80 (Real.sqrt_nonneg (80*Real.pi))
  have hmass : 0 ≤ gaussianResidualTailMass := by
    unfold gaussianResidualTailMass
    exact integral_nonneg (fun u => by positivity)
  have h4' := mul_le_mul h4 (le_abs_self gaussianResidualTailMass) hmass (by positivity)
  unfold edgeCDFRateConst
  change 9000/(N:ℝ) + 2*(Real.sqrt (80*Real.pi)*Real.exp (-L^2/80)+(1/Real.sqrt 2)^n) +
    Real.exp (-L^2/4)*gaussianResidualTailMass ≤ _
  have ha' : (n+1:ℝ) = (N:ℝ) := by simp [N]
  rw [ha'] at hgeo ⊢
  calc
    _ ≤ 9000/(N:ℝ) + 2*(Real.sqrt (80*Real.pi)*(6*16^6*80^3/(N:ℝ)) +
        (2/Real.log (Real.sqrt 2))/(N:ℝ)) + (6*16^6*4^3/(N:ℝ))*|gaussianResidualTailMass| :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h80' hgeo) (by norm_num))) h4'
    _ = _ := by ring

#print axioms actual_fixed_Edgeworth_O_inv
end StrongMaximalEndpoint
