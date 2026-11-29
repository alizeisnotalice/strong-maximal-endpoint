import StrongMaximal.ChangedActionR43AdjacentAuxShift

namespace StrongMaximalEndpoint

set_option maxHeartbeats 6200000 in
theorem R43_actual_adjacent_aux_numerator :
    ∃ C : ℝ, 0≤ C ∧ ∀ (a q x : ℝ) (n : ℕ), 0< n → 0≤ q → q≤1/12 → |(1+q)*a|≤3 →
      let θ := -q
      let t := n+16
      let w := 1-θ
      let p := tiltedActionP a θ
      let L := w⁻¹^2
      let W := a^2*p*(1-p)
      let G := L*R41_auxPhysicalDensity a θ (n+17) (n+16) t 0 x+
        W*R41_auxPhysicalDensity a θ (n+15) (n+14) t a x
      let G' := L*R41_auxPhysicalDensity a θ (n+18) (n+17) (t+1) 0 0+
        W*R41_auxPhysicalDensity a θ (n+16) (n+15) (t+1) a 0
      |G-G'|≤(C/(n:ℝ))*(|x|+11) := by
  obtain ⟨C,hC,HC⟩ := R43_actual_adjacent_auxiliary_shift
  refine ⟨10*C,by positivity,?_⟩
  intro a q x n hn hq hq' ha θ t w p L W G G'
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast hn
  have hn' : (n:ℝ)≤((n+2:ℕ):ℝ) := by exact_mod_cast (show n≤ n+2 by omega)
  let M := (C/(n:ℝ))*(|x|+11)
  have hM : 0≤ M := by unfold M; positivity
  have hp : 0≤ p := tiltedActionP_nonneg a θ
  have hp' : p≤1 := tiltedActionP_le_one a θ
  have hW : 0≤ W := mul_nonneg (mul_nonneg (sq_nonneg a) hp) (sub_nonneg.mpr hp')
  have hL : 0≤ L := sq_nonneg _
  have hL' : L≤1 := by
    have hw : 1≤ w := by unfold w θ; linarith only [hq]
    have e : w⁻¹≤1 := by
      simpa only [one_div,inv_one] using one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num) hw
    exact (pow_le_pow_left₀ (by positivity) e 2).trans_eq (by norm_num)
  have hW' : W≤9 := by
    have h : |a|≤3 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤1+q)] at ha
      nlinarith only [ha,mul_nonneg hq (abs_nonneg a)]
    have hA : a^2≤9 := by
      have h := pow_le_pow_left₀ (abs_nonneg a) h 2
      norm_num [sq_abs] at h ⊢
      exact h
    have hP : p*(1-p)≤1 := by nlinarith only [hp',sq_nonneg p]
    have H := mul_le_mul hA hP (mul_nonneg hp (sub_nonneg.mpr hp')) (by norm_num : (0:ℝ)≤9)
    unfold W
    linarith only [H]
  let g₁ := R41_auxPhysicalDensity a θ (n+17) (n+16) t 0 x-
    R41_auxPhysicalDensity a θ (n+18) (n+17) (t+1) 0 0
  let g₂ := R41_auxPhysicalDensity a θ (n+15) (n+14) t a x-
    R41_auxPhysicalDensity a θ (n+16) (n+15) (t+1) a 0
  have h₁ : |g₁|≤ M := by
    have h := HC a q 0 x (n+2) t (by omega) hq hq' ha
    simp only [show n+2+15=n+17 by omega,show n+2+14=n+16 by omega,
      show n+2+16=n+18 by omega] at h
    refine h.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC hn₀ hn') (by positivity))
  have h₂ : |g₂|≤ M := HC a q a x n t hn hq hq' ha
  have e : G-G'=L*g₁+W*g₂ := by unfold G G' g₁ g₂; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul L,abs_mul W,abs_of_nonneg hL,abs_of_nonneg hW]
  refine (add_le_add
    (mul_le_mul hL' h₁ (abs_nonneg _) (by norm_num))
    (mul_le_mul hW' h₂ (abs_nonneg _) (by norm_num))).trans_eq ?_
  unfold M
  ring

/-- Relative auxiliary ratio uses the lower base-density floor, rather
than dividing by the auxiliary density. -/
theorem R43_auxiliary_ratio_shift_numeric (J J' g g' D E C : ℝ)
    (hg : 0< g) (hd : D≤ g/2)
    (hD : |g'-g|≤ D) (hE : |J'-J|≤ E) (hC : |J/g|≤ C) :
    0< g' ∧ |J'/g'-J/g|≤2*(E+C*D)/g := by
  have hg' : g/2≤ g' := by
    have H := (abs_le.mp hD).1
    linarith only [H,hd]
  have hp : 0< g' := (by positivity : 0< g/2).trans_le hg'
  have hC' : 0≤ C := (abs_nonneg _).trans hC
  have hE' : 0≤ E := (abs_nonneg _).trans hE
  have hD' : 0≤ D := (abs_nonneg _).trans hD
  have e : J'/g'-J/g=((J'-J)-(J/g)*(g'-g))/g' := by field_simp [hg.ne',hp.ne'] <;> ring
  refine ⟨hp,?_⟩
  rw [e,abs_div,abs_of_pos hp]
  have H : |(J'-J)-(J/g)*(g'-g)|≤ E+C*D := by
    refine (abs_sub _ _).trans (add_le_add hE ?_)
    rw [abs_mul]
    exact mul_le_mul hC hD (abs_nonneg _) hC'
  exact ((div_le_div_of_nonneg_right H hp.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity : 0< g/2) hg')).trans_eq (by ring)

#print axioms R43_actual_adjacent_aux_numerator
#print axioms R43_auxiliary_ratio_shift_numeric
end StrongMaximalEndpoint
