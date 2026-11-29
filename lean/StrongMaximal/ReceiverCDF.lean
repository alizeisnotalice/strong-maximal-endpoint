import StrongMaximal.ReceiverBox

namespace StrongMaximalEndpoint

open Set MeasureTheory
open scoped ENNReal

/-- The absolute relative-coordinate CDF on each actual source interval.
The measured set is the event that the relative absolute coordinate is at
most u, intersected with the interval whose endpoints are x and -r*x. -/
theorem receiver_interval_abs_cdf (x r u : ℝ) (hr : 0 ≤ r)
    (_hu : 0 ≤ u) (hu1 : u ≤ 1) :
    volume (Icc (min x (-(r*x))) (max x (-(r*x))) ∩
      Icc (-(u*|x|)) (u*|x|)) =
      ENNReal.ofReal ((u + min u r) * |x|) := by
  rw [Icc_inter_Icc, Real.volume_Icc]
  congr 1
  change min (max x (-(r*x))) (u*|x|) - max (min x (-(r*x))) (-(u*|x|)) = _
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have ha : -(r*x) ≤ x := by linarith [mul_nonneg hr hx]
    have hb : u*x ≤ x := by simpa using mul_le_mul_of_nonneg_right hu1 hx
    rw [max_eq_left ha, min_eq_right ha, min_eq_right hb]
    by_cases hur : u ≤ r
    · have hc : -(r*x) ≤ -(u*x) := by linarith [mul_le_mul_of_nonneg_right hur hx]
      rw [max_eq_right hc, min_eq_left hur]
      ring
    · have hc : -(u*x) ≤ -(r*x) := by linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hur) hx]
      rw [max_eq_left hc, min_eq_right (le_of_not_ge hur)]
      ring
  · have hx' : 0 ≤ -x := by linarith [le_of_not_ge hx]
    rw [abs_of_neg (lt_of_not_ge hx)]
    have ha : x ≤ -(r*x) := by linarith [mul_nonneg hr hx']
    have hb : x ≤ -(u * -x) := by
      have := mul_le_mul_of_nonneg_right hu1 hx'
      linarith
    rw [max_eq_right ha, min_eq_left ha, max_eq_right hb]
    by_cases hur : u ≤ r
    · have hc : u * -x ≤ -(r*x) := by linarith [mul_le_mul_of_nonneg_right hur hx']
      rw [min_eq_right hc, min_eq_left hur]
      ring
    · have hc : -(r*x) ≤ u * -x := by linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hur) hx']
      rw [min_eq_left hc, min_eq_right (le_of_not_ge hur)]
      ring

theorem receiver_interval_abs_cdf_normalized (x r u : ℝ) (hx : x ≠ 0)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    volume (Icc (min x (-(r*x))) (max x (-(r*x))) ∩
      Icc (-(u*|x|)) (u*|x|)) /
      volume (Icc (min x (-(r*x))) (max x (-(r*x)))) =
      ENNReal.ofReal ((u + min u r) / (1 + r)) := by
  rw [receiver_interval_abs_cdf x r u hr hu hu1]
  have hvol : max x (-(r*x)) - min x (-(r*x)) = (1+r)*|x| := by
    by_cases hp : 0 ≤ x
    · have hle : -(r*x) ≤ x := by linarith [mul_nonneg hr hp]
      rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg hp]
      ring
    · have hle : x ≤ -(r*x) := by linarith [mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_ge hp)]
      rw [max_eq_right hle, min_eq_left hle, abs_of_neg (lt_of_not_ge hp)]
      ring
  rw [Real.volume_Icc, hvol, ← ENNReal.ofReal_div_of_pos (mul_pos (by linarith) (abs_pos.mpr hx))]
  congr 1
  field_simp [ne_of_gt (show 0 < 1+r by linarith), abs_ne_zero.mpr hx]

/-- Joint CDF on the actual receiver rectangle, normalized by its volume.
This is the product of the paper's coordinate CDFs at arbitrary prescribed
thresholds in [0,1]. -/
theorem receiver_joint_abs_cdf {n : ℕ} (x r u : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (hr : ∀ i, 0 ≤ r i)
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) :
    let R := receiverRect x r hx hr
    volume (R.carrier ∩ {y | ∀ i, |y i| ≤ u i * |x i|}) / volume R.carrier =
      ∏ i, ENNReal.ofReal ((u i + min (u i) (r i)) / (1 + r i)) := by
  dsimp only
  let I : Fin n → Set ℝ := fun i => Icc (min (x i) (-(r i*x i))) (max (x i) (-(r i*x i)))
  let K : Fin n → Set ℝ := fun i => Icc (-(u i*|x i|)) (u i*|x i|)
  have hI : (receiverRect x r hx hr).carrier = univ.pi I := by
    unfold Rect.carrier
    rw [← pi_univ_Icc]
    rfl
  have hK : {y : Fin n → ℝ | ∀ i, |y i| ≤ u i * |x i|} = univ.pi K := by
    ext y
    simp [K, abs_le, Pi.le_def, forall_and]
  rw [hI, hK, ← Set.pi_inter_distrib, volume_pi_pi, volume_pi_pi,
    ← ENNReal.prod_div_distrib_of_ne_top]
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact receiver_interval_abs_cdf_normalized (x i) (r i) (u i) (hx i) (hr i) (hu i) (hu1 i)
  · intro i _
    simp [I, Real.volume_Icc]

/-- The paper's coordinate CDF at the exponential cutoff has the tail
expression of an exponential variable plus an independent scaled Bernoulli
variable. This is a numerical identity; no probability law is assumed. -/
theorem logRank_tail_formula (a t : ℝ) :
    (Real.exp (-t) + min (Real.exp (-t)) (Real.exp (-a))) / (1 + Real.exp (-a)) =
      (1 - (1 + Real.exp a)⁻¹) * Real.exp (-t) +
        (1 + Real.exp a)⁻¹ * Real.exp (-(max 0 (t-a))) := by
  have hprod : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hbase : (1 + Real.exp a)⁻¹ = Real.exp (-a) / (1 + Real.exp (-a)) := by
    field_simp [ne_of_gt (show 0 < 1 + Real.exp a by positivity),
      ne_of_gt (show 0 < 1 + Real.exp (-a) by positivity)]
    linarith
  rw [hbase]
  by_cases h : a ≤ t
  · rw [min_eq_left (Real.exp_le_exp.mpr (by linarith)),
      max_eq_right (by linarith : 0 ≤ t-a), show -(t-a) = -t+a by ring, Real.exp_add]
    field_simp [ne_of_gt (show 0 < 1 + Real.exp (-a) by positivity)]
    nlinarith [hprod]
  · rw [min_eq_right (Real.exp_le_exp.mpr (by linarith [le_of_not_ge h])),
      max_eq_left (by linarith [le_of_not_ge h] : t-a ≤ 0), neg_zero, Real.exp_zero]
    field_simp [ne_of_gt (show 0 < 1 + Real.exp (-a) by positivity)]
    ring

#print axioms logRank_tail_formula
#print axioms receiver_joint_abs_cdf
#print axioms receiver_interval_abs_cdf
#print axioms receiver_interval_abs_cdf_normalized

end StrongMaximalEndpoint
