import StrongMaximal.ChangedActionDoobMomentAlgebra

namespace StrongMaximalEndpoint
open Set MeasureTheory
open scoped ENNReal

noncomputable def R41_doobMomentPolyConst : ℝ := 8^6*720*Real.exp (5/8)

theorem R41_doobMomentPolyConst_pos : 0<R41_doobMomentPolyConst := by
  unfold R41_doobMomentPolyConst
  positivity

theorem R41_centered_pow_exp8 {y z : ℝ} (hy : |y|≤5) (hz : 0≤z) (k : ℕ) (hk : k≤6) :
    |y-z|^k ≤ R41_doobMomentPolyConst*Real.exp (z/8) := by
  let Q := (z+5)/8
  have hQ : 0≤Q := by unfold Q; positivity
  have hL : |y-z|≤8*Q := by
    have H := abs_sub y z
    rw [abs_of_nonneg hz] at H
    unfold Q
    linarith
  have hpow : Q^k ≤ (k.factorial:ℝ)*Real.exp Q :=
    by simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0<(k.factorial:ℝ))).mp (Real.pow_div_factorial_le_exp (x:=Q) hQ k)
  have hA : (8:ℝ)^k ≤ 8^6 := pow_le_pow_right₀ (by norm_num) hk
  have hB : (k.factorial:ℝ) ≤ 720 := by
    exact_mod_cast (Nat.factorial_le hk)
  have hC := mul_le_mul hA hB (show 0≤(k.factorial:ℝ) by positivity) (by positivity)
  calc
    _ ≤ (8*Q)^k := pow_le_pow_left₀ (abs_nonneg _) hL _
    _ ≤ (8:ℝ)^k*((k.factorial:ℝ)*Real.exp Q) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (8^6*720)*Real.exp Q := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)
    _ = _ := by
      unfold Q R41_doobMomentPolyConst
      rw [show (z+5)/8=5/8+z/8 by ring, Real.exp_add]
      ring

theorem R41_normalized_payoff_center_poly (a θ : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (ha : |a|≤3) (hθ : 0<θ) (hθ1 : θ≤1/12)
    (hCut : (16:ℝ)^6≤((p+4:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4≤((p+4:ℕ):ℝ)*θ^2) (x : ℝ) :
    let t := p+3
    let H := normalizedTiltedPayoff a θ N t
    let L := R41_payoffConst/((t:ℝ)*θ)
    |H x-H 0|≤L*(|x|+|x|^2+|x|^3+|x|^4) := by
  intro t H L
  let T := (t:ℝ)
  have hT : 0<T := by dsimp [T,t]; positivity
  have hT1 : 1≤T := by dsimp [T,t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) p]
  have htθ : θ≤1 := by linarith
  have htθ' : T*θ≤T := mul_le_of_le_one_right hT.le htθ
  have ht2 : T≤T^2 := by nlinarith only [mul_le_mul_of_nonneg_left hT1 hT.le]
  have C := R41_payoffConst_nonneg
  have hL : 0≤L := div_nonneg C (mul_pos hT hθ).le
  obtain ⟨h1,h2,h3,h4⟩ := R41_actual_payoff_rates a θ hN hp ha hθ hθ1 hCut hSkew hErr hWidth
  let u := iteratedDeriv 1 H 0*x
  let v := iteratedDeriv 2 H 0/2*x^2
  let w := iteratedDeriv 3 H 0/6*x^3
  let r := tiltedPayoffThirdRemainder a θ N t (iteratedDeriv 1 H 0)
    (iteratedDeriv 2 H 0) (iteratedDeriv 3 H 0) x
  have e : H x-H 0=u+v+w+r := by unfold u v w r tiltedPayoffThirdRemainder H; ring
  have uB : |u|≤L*|x| := by
    unfold u
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have vB : |v|≤L*|x|^2 := by
    unfold v
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : 0<(2:ℝ)),abs_pow]
    have h := h2.trans (div_le_div_of_nonneg_left C (mul_pos hT hθ) htθ')
    exact mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) (by norm_num)).trans h)
      (pow_nonneg (abs_nonneg _) _)
  have wB : |w|≤L*|x|^3 := by
    unfold w
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : 0<(6:ℝ)),abs_pow]
    have h := h3.trans (div_le_div_of_nonneg_left C (mul_pos hT hθ)
      (mul_le_mul_of_nonneg_right ht2 hθ.le))
    exact mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) (by norm_num)).trans h)
      (pow_nonneg (abs_nonneg _) _)
  have rB : |r|≤L*|x|^4 :=
    (h4 x).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left C (mul_pos hT hθ) (htθ'.trans ht2))
      (pow_nonneg (abs_nonneg _) _))
  rw [e]
  have hA := abs_add_le u v
  have hB := abs_add_le (u+v) w
  have hC := abs_add_le (u+v+w) r
  nlinarith only [hA,hB,hC,uB,vB,wB,rB]

#print axioms R41_normalized_payoff_center_poly
end StrongMaximalEndpoint
