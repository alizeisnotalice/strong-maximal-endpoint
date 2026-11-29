import StrongMaximal.UpperBudgetPointwise

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

/-- Alternate elementary form of the far-tail Young step. No maximizer
of an Orlicz conjugate and no differentiability of the profile is needed. -/
theorem farTail_Orlicz_split (m : ℕ) (hm : m ≠ 0) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) :
    u*h ≤ Phi (m+1) h + u*Real.exp (u ^ ((m:ℝ)⁻¹)) := by
  let R : ℝ := u ^ ((m:ℝ)⁻¹)
  have hR : 0 ≤ R := Real.rpow_nonneg hu _
  by_cases hsmall : h ≤ Real.exp R
  · exact (mul_le_mul_of_nonneg_left hsmall hu).trans
      (le_add_of_nonneg_left (Phi_nonneg _ hh))
  · have hexp : Real.exp R < h := lt_of_not_ge hsmall
    have hH : 0 < h := (Real.exp_pos _).trans hexp
    have h1 : 1 ≤ h := by
      rw [← Real.exp_zero]
      exact ((Real.exp_le_exp.mpr hR).trans hexp.le)
    have hlog : R < Real.log h := (Real.lt_log_iff_exp_lt hH).mpr hexp
    have hP : R^m ≤ (1+Real.log h)^m := pow_le_pow_left₀ hR (by linarith) m
    rw [show R ^ m = u from Real.rpow_inv_natCast_pow hu hm] at hP
    have hmain : u*h ≤ Phi (m+1) h := by
      unfold Phi
      rw [logPos_eq_log h1, Nat.add_sub_cancel, mul_comm u h]
      exact mul_le_mul_of_nonneg_left hP hh
    exact hmain.trans (le_add_of_nonneg_right (mul_nonneg hu (Real.exp_pos _).le))

theorem log_profile_le_exp_delta (n : ℕ) (hn : 0 < n) {h : ℝ → ℝ} (hm : Monotone h)
    (hp : ∀ t ≥ 0, 0 ≤ h t) {s u : ℝ} (hu : 0 ≤ u) (hhu : 1 ≤ h u)
    (hb : expBudget (profileModular n h) ≤ ENNReal.ofReal (Real.exp (-s))) :
    Real.log (h u) ≤ Real.exp ((u-s)/(n:ℝ))-1 := by
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  let y := Real.log (h u)
  have hy : 0 ≤ y := Real.log_nonneg hhu
  have h1 : 0 < 1+y := by linarith
  have hs := profile_log_constraint n hm hp hu hhu hb
  change y + ((n-1 : ℕ) : ℝ)*Real.log (1+y) ≤ u-s at hs
  have hlog := Real.log_le_sub_one_of_pos h1
  have hcast : ((n-1 : ℕ) : ℝ) + 1 = (n:ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ n by omega)
  have hmain : Real.log (1+y) ≤ (u-s)/(n:ℝ) :=
    (le_div_iff₀ hN).mpr (by nlinarith)
  have he := (Real.log_le_iff_le_exp h1).mp hmain
  change y ≤ _
  linarith

/-- Concrete uniform quadratic bound in the manuscript's near right
window. The constant 4 is inessential for its O(log n/n) use. -/
theorem upperPayoff_near_of_expBudget (n : ℕ) (hn : 0 < n) {h : ℝ → ℝ} (hm : Monotone h)
    (hp : ∀ t ≥ 0, 0 ≤ h t) {s u : ℝ} (hu : 0 ≤ u) (hsu : s ≤ u)
    (hw : (u-s)/(n:ℝ) ≤ 1/2)
    (hb : expBudget (profileModular n h) ≤ ENNReal.ofReal (Real.exp (-s))) :
    h u ≤ 1 + (u-s)/(n:ℝ) + 4*((u-s)/(n:ℝ))^2 := by
  let w := (u-s)/(n:ℝ)
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hsu) hN.le
  by_cases hh : h u ≤ 1
  · exact hh.trans (by change (1:ℝ) ≤ 1+w+4*w^2; nlinarith)
  · have hh1 : 1 ≤ h u := (lt_of_not_ge hh).le
    let y := Real.log (h u)
    have hy0 : 0 ≤ y := Real.log_nonneg hh1
    have hyw : y ≤ Real.exp w - 1 := log_profile_le_exp_delta n hn hm hp hu hh1 hb
    have hwe := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (show |w| ≤ 1 by rw [abs_of_nonneg hw0]; change w ≤ (1:ℝ); exact hw.trans (by norm_num)))).2
    have hyw' : y ≤ w+w^2 := by linarith
    have hw1 : w ≤ 1/2 := hw
    have hy1 : y ≤ 1 := by nlinarith [mul_nonneg hw0 (show (1/2:ℝ)-w ≥ 0 by linarith)]
    have hys := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (show |y| ≤ 1 by rwa [abs_of_nonneg hy0]))).2
    have hyL : y ≤ 3/2*w := by
      nlinarith [mul_nonneg hw0 (show (1/2:ℝ)-w ≥ 0 by linarith)]
    have hsq : y^2 ≤ (3/2*w)^2 := pow_le_pow_left₀ hy0 hyL 2
    have hlog : Real.exp y = h u := Real.exp_log (zero_lt_one.trans_le hh1)
    change h u ≤ 1+w+4*w^2
    nlinarith [sq_nonneg w]

#print axioms farTail_Orlicz_split
#print axioms upperPayoff_near_of_expBudget
end StrongMaximalEndpoint

