import StrongMaximal.ChangedActionR43LateFloor

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal

theorem R43_affineDeficit_vanishes {N : ℕ} (x : ℝ) (hx : x≤(N:ℝ)-1) :
    R43_affineDeficit N x=0 := by
  unfold R43_affineDeficit
  by_cases h0 : 0<x
  · rw [ite_eq_left h0]
    let y : ℝ := (N:ℝ)-1
    have hy : 0<y := h0.trans_le hx
    let z := x/y
    have hz : z*y=x := div_mul_cancel₀ _ hy.ne'
    have hz0 : 0≤z := (div_pos h0 hy).le
    have hz1 : z≤1 := (div_le_one hy).2 hx
    have hN : 0<(N:ℝ) := by unfold y at hy; linarith
    have hEy : Real.exp (-y)≤1/(N:ℝ) := by
      rw [Real.exp_neg,one_div]
      exact inv_anti₀ hN (by unfold y; linarith [Real.add_one_le_exp ((N:ℝ)-1)])
    have H := convexOn_exp.2 (Set.mem_univ (-y)) (Set.mem_univ (0:ℝ)) hz0
      (sub_nonneg.mpr hz1) (by ring : z+(1-z)=1)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at H
    rw [show z*(-y) = -x by linarith only [hz]] at H
    have hAux := mul_le_mul_of_nonneg_left hEy hz0
    have hAux2 : x/(N:ℝ)=z*(1-1/(N:ℝ)) := by
      have he : y/(N:ℝ)=1-1/(N:ℝ) := by unfold y; rw [sub_div,div_self hN.ne']
      rw [← he,← mul_div_assoc,hz]
    exact max_eq_left (by linarith only [H,hAux,hAux2])
  · rw [ite_eq_right h0]

theorem R43_affineDeficit_le_positive (N : ℕ) (x : ℝ) :
    R43_affineDeficit N x≤ max 0 x/(N:ℝ) := by
  by_cases hx : 0<x
  · unfold R43_affineDeficit
    rw [ite_eq_left hx,max_eq_right hx.le]
    apply max_le (div_nonneg hx.le (Nat.cast_nonneg _))
    linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)]
  · rw [show R43_affineDeficit N x=0 by simp [R43_affineDeficit,hx]]
    positivity

theorem R43_gammaBump_leftProbability (N t : ℕ) (x : ℝ) :
    R43_gammaBump N t x≤(max 0 x/(N:ℝ))*R43_leftProbability 0 t (x-(N:ℝ)+1) := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x≤(N:ℝ)-1
    · rw [show R43_gammaBump N 0 x=0 from R43_affineDeficit_vanishes x hx]
      exact mul_nonneg (by positivity) ((R43_leftProbability_data 0 0).2 _).1
    · have hx' : 0<x-(N:ℝ)+1 := by linarith only [lt_of_not_ge hx]
      simp only [R43_leftProbability,ite_eq_left hx',mul_one,R43_gammaBump]
      exact R43_affineDeficit_le_positive N x
  | succ t ih =>
    let C := max 0 x/(N:ℝ)
    let B := fun z : ℝ => R43_leftProbability 0 t (x-(N:ℝ)+1-z)
    have hI : Integrable B (incrementLaw 0) := R43_leftProbability_integrable 0 t (x-(N:ℝ)+1)
    have h : (∫ z,R43_gammaBump N t (x-z) ∂incrementLaw 0)≤
        ∫ z,C*B z ∂incrementLaw 0 := by
      apply integral_mono_ae (R43_gammaBump_integrable N t x 0 le_rfl) (hI.const_mul C)
      filter_upwards [R41_increment_nonneg_ae (a:=0) le_rfl] with z hz
      refine (ih (x-z)).trans ?_
      unfold B C
      rw [show x-z-(N:ℝ)+1=x-(N:ℝ)+1-z by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (max_le_max_left 0 (sub_le_self x hz)) (Nat.cast_nonneg _))
        ((R43_leftProbability_data 0 t).2 _).1
    rw [integral_const_mul] at h
    exact h

#print axioms R43_affineDeficit_vanishes
#print axioms R43_gammaBump_leftProbability
end StrongMaximalEndpoint
