import IncrementLogFourth

namespace StrongMaximalEndpoint

private theorem exp_quadratic_bound {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - (1+w+w^2/2)‖ ≤ ‖w‖^3 := by
  have hh := Complex.exp_bound (n := 3) hw (by norm_num)
  have he : (∑ i ∈ Finset.range 3, w^i / (i.factorial : ℂ)) = 1+w+w^2/2 := by
    norm_num [Finset.sum_range_succ]
  rw [he] at hh
  refine hh.trans ?_
  norm_num
  linarith [show 0 ≤ ‖w‖^3 by positivity]

private theorem squared_exp_difference {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(Complex.exp w-1)^2 - (w^2+w^3)‖ ≤ 3*‖w‖^4 := by
  let d : ℂ := Complex.exp w - 1 - w
  have hd : ‖d‖ ≤ ‖w‖^2 := Complex.norm_exp_sub_one_sub_id_le hw
  have he : ‖d-w^2/2‖ ≤ ‖w‖^3 := by
    convert exp_quadratic_bound hw using 2
    unfold d
    ring
  rw [show (Complex.exp w-1)^2 - (w^2+w^3) = (2*w)*(d-w^2/2)+d^2 by unfold d; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ 2*‖w‖*‖w‖^3 + (‖w‖^2)^2 := by gcongr
    _ = _ := by ring

private theorem cubed_exp_difference {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(Complex.exp w-1)^3 - w^3‖ ≤ 7*‖w‖^4 := by
  let u : ℂ := Complex.exp w - 1
  have hu : ‖u‖ ≤ 2*‖w‖ := Complex.norm_exp_sub_one_le hw
  have hd : ‖u-w‖ ≤ ‖w‖^2 := Complex.norm_exp_sub_one_sub_id_le hw
  change ‖u^3-w^3‖ ≤ _
  rw [show u^3-w^3 = (u-w)*(u^2+u*w+w^2) by ring, norm_mul]
  have hb : ‖u^2+u*w+w^2‖ ≤ ‖u‖^2+‖u‖*‖w‖+‖w‖^2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]
    apply add_le_add_left
    have h := norm_add_le (u^2) (u*w)
    rw [norm_pow, norm_mul] at h
    exact h
  calc
    _ ≤ ‖w‖^2*((2*‖w‖)^2+(2*‖w‖)*‖w‖+‖w‖^2) := by
      refine mul_le_mul hd (hb.trans ?_) (norm_nonneg _) (by positivity)
      gcongr
    _ = _ := by ring

/-- Uniform fourth-order residual for the Bernoulli component. The
complex coefficient parameter includes the actual real Bernoulli probability. -/
theorem bernoulli_log_cubic {p w : ℂ} (hp : ‖p‖ ≤ 1) (hw : ‖w‖ ≤ 1/4) :
    ‖Complex.log (1+p*(Complex.exp w-1)) -
      (p*w+p*(1-p)*w^2/2+p*(1-p)*(1-2*p)*w^3/6)‖ ≤ 13*‖w‖^4 := by
  let u := Complex.exp w - 1
  have hw1 : ‖w‖ ≤ 1 := by linarith
  have hz : ‖p*u‖ ≤ 2*‖w‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (Complex.norm_exp_sub_one_le hw1)
  have hhalf : ‖p*u‖ ≤ 1/2 := by linarith
  let A := p*(u-(w+w^2/2+w^3/6))
  let B := p^2*(u^2-(w^2+w^3))/2
  let D := p^3*(u^3-w^3)/3
  have hA : ‖A‖ ≤ ‖w‖^4 := by
    have hd : ‖u-(w+w^2/2+w^3/6)‖ ≤ (5/96)*‖w‖^4 := by
      convert complex_exp_cubic_bound hw1 using 2
      unfold u
      ring
    unfold A
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hd).trans
      (by nlinarith [show 0 ≤ ‖w‖^4 by positivity])
  have hB : ‖B‖ ≤ 3*‖w‖^4/2 := by
    have hp2 : ‖p‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg p) hp 2
    unfold B
    rw [norm_div, norm_mul, norm_pow]
    norm_num only [Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (mul_le_of_le_one_left (norm_nonneg _) hp2).trans (squared_exp_difference hw1)
  have hD : ‖D‖ ≤ 7*‖w‖^4/3 := by
    have hp3 : ‖p‖^3 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg p) hp 3
    unfold D
    rw [norm_div, norm_mul, norm_pow]
    norm_num only [Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (mul_le_of_le_one_left (norm_nonneg _) hp3).trans (cubed_exp_difference hw1)
  have hL : ‖Complex.log (1+p*u)-((p*u)-(p*u)^2/2+(p*u)^3/3)‖ ≤ 8*‖w‖^4 := by
    refine (log_one_add_cubic hhalf).trans ?_
    calc
      _ ≤ (2*‖w‖)^4/2 := by gcongr
      _ = _ := by ring
  have hABC : ‖A-B+D‖ ≤ ‖w‖^4+3*‖w‖^4/2+7*‖w‖^4/3 := by
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hA hB)) hD)
  change ‖Complex.log (1+p*u) -
      (p*w+p*(1-p)*w^2/2+p*(1-p)*(1-2*p)*w^3/6)‖ ≤ _
  rw [show Complex.log (1+p*u) - (p*w+p*(1-p)*w^2/2+p*(1-p)*(1-2*p)*w^3/6) =
    (Complex.log (1+p*u)-((p*u)-(p*u)^2/2+(p*u)^3/3))+(A-B+D) by
      unfold A B D
      ring]
  exact (norm_add_le _ _).trans ((add_le_add hL hABC).trans
    (by nlinarith [show 0 ≤ ‖w‖^4 by positivity]))

#print axioms bernoulli_log_cubic
#print axioms squared_exp_difference
#print axioms cubed_exp_difference
end StrongMaximalEndpoint
