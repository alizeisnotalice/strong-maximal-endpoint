import StrongMaximal.ChangedActionPhaseShortTaylor2

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable def R41_phaseQuadraticRemainder (w : ℝ→ℝ) (r y z : ℝ) : ℝ :=
  w (r-z)-(w (r-y)+deriv w (r-y)*(y-z)+iteratedDeriv 2 w (r-y)/2*(y-z)^2)

noncomputable def R41_phaseRemainderConst (A B : ℝ) : ℝ :=
  A*R41_doobMomentPolyConst/6+(B+2*A*R41_doobMomentPolyConst)*(12*32^3)

theorem R41_phaseRemainderConst_nonneg {A B : ℝ} (hA : 0≤A) (hB : 0≤B) :
    0≤R41_phaseRemainderConst A B := by
  unfold R41_phaseRemainderConst
  positivity [R41_doobMomentPolyConst_pos]

set_option maxHeartbeats 850000 in
theorem R41_phase_remainder_exp_bound {w : ℝ→ℝ} {r y θ T A B : ℝ}
    (hY : 0≤y) (hY5 : y≤5) (hθ : 0<θ) (hT : 0<T) (hWidth : 1≤T*θ^2)
    (hscale : 20≤T*θ) (hA : 0≤A) (hB : 0≤B)
    (hC : ∀ x∈Icc (r-T*θ/4) r, ContDiffAt ℝ 3 w x ∧
      |deriv w x|≤A*θ^2 ∧ |iteratedDeriv 2 w x|≤A*θ/T ∧ |iteratedDeriv 3 w x|≤A/T^2)
    (hG : ∀ x≤r, 0≤w x ∧ w x≤B*T*θ^3) (z : ℝ) (hz : 0≤z) :
    |R41_phaseQuadraticRemainder w r y z| ≤ R41_phaseRemainderConst A B*θ^4*Real.exp (z/4) := by
  let s := T*θ
  let P := R41_doobMomentPolyConst
  let L := T*θ/4
  let x := y-z
  let b := r-y
  let I := Icc (r-L) r
  have hP : 0≤P := R41_doobMomentPolyConst_pos.le
  have h5 : 5≤L := by unfold L; linarith
  have hb : b∈I := ⟨sub_le_sub_left (hY5.trans h5) _,sub_le_self _ hY⟩
  have hy : |y|≤5 := by rwa [abs_of_nonneg hY]
  have hX (k : ℕ) (hk : k≤6) : |x|^k≤P*Real.exp (z/8) := R41_centered_pow_exp8 hy hz k hk
  have hC₁ : |deriv w b|≤A*θ^2 := (hC b hb).2.1
  have hC₂ : |iteratedDeriv 2 w b|≤A*θ/T := (hC b hb).2.2.1
  by_cases hs : z≤L
  · have hZ : r-z∈I := ⟨sub_le_sub_left hs _,sub_le_self _ hz⟩
    have ht := R41_taylor_two_on_interval hb hZ (by positivity : 0≤A/T^2)
      (fun u hu => (hC u hu).1) (fun u hu => (hC u hu).2.2.2)
    have e : (r-z)-b=x := by unfold b x; ring
    rw [e] at ht
    change |R41_phaseQuadraticRemainder w r y z|≤_ at ht
    have h4 : (T*θ^2)^2≥1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hWidth 2
    have hInv : (T^2)⁻¹≤θ^4 := by
      apply (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hT)).2
      nlinarith only [h4]
    refine ht.trans ?_
    have H := mul_le_mul (show A/T^2/6≤A*θ^4/6 by
      rw [div_eq_mul_inv A]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInv hA) (by norm_num))
      (hX 3 (by decide)) (pow_nonneg (abs_nonneg _) _) (by positivity)
    have hE := Real.exp_le_exp.mpr (show z/8≤z/4 by linarith)
    have hP' := mul_le_mul_of_nonneg_left hE (show 0≤A*θ^4/6*P by positivity)
    have hC' : 0≤(B+2*A*P)*(12*32^3)*θ^4*Real.exp (z/4) := by positivity
    exact H.trans (by unfold R41_phaseRemainderConst; change _≤(A*P/6+(B+2*A*P)*(12*32^3))*θ^4*Real.exp (z/4); nlinarith only [hP',hC'])
  · have hGrowth : Real.exp (z/8)≤Real.exp (-s/32)*Real.exp (z/4) := by
      rw [← Real.exp_add]
      have hl : L<z := lt_of_not_ge hs
      change s/4<z at hl
      exact Real.exp_le_exp.mpr (by linarith)
    have hE1 : 1≤Real.exp (z/8) := Real.one_le_exp (by positivity)
    have hw : |w (r-z)-w b|≤B*T*θ^3 := R41_phase_physical_global hY hG z hz
    have h₁ : |deriv w b*x|≤A*θ^2*(P*Real.exp (z/8)) := by
      rw [abs_mul]
      exact mul_le_mul hC₁ (by simpa only [pow_one] using hX 1 (by decide)) (abs_nonneg _) (by positivity)
    have hh : θ/T≤θ^2 := by
      apply (div_le_iff₀ hT).mpr
      nlinarith only [mul_le_mul_of_nonneg_left (show 1≤ s by linarith) hθ.le]
    have h₂ : |iteratedDeriv 2 w b/2*x^2|≤A*θ^2*(P*Real.exp (z/8)) := by
      rw [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : 0<(2:ℝ))]
      have h' : |iteratedDeriv 2 w b| ≤ A*θ^2 := hC₂.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hh hA)
      exact mul_le_mul ((div_le_self (abs_nonneg _) (by norm_num)).trans h') (hX 2 (by decide))
        (pow_nonneg (abs_nonneg _) _) (by positivity)
    have hR : |R41_phaseQuadraticRemainder w r y z|≤(B+2*A*P)*((1+s)*θ^2)*Real.exp (z/8) := by
      have e : R41_phaseQuadraticRemainder w r y z =
        (w (r-z)-w b)-(deriv w b*x+iteratedDeriv 2 w b/2*x^2) := by unfold R41_phaseQuadraticRemainder b x; ring
      rw [e]
      have H := (abs_sub _ _).trans (add_le_add hw ((abs_add_le _ _).trans (add_le_add h₁ h₂)))
      have hG := mul_le_mul_of_nonneg_left hE1 (show 0≤B*T*θ^3 by positivity)
      have hz0 := mul_nonneg (show 0≤B*θ^2+2*A*P*s*θ^2 by positivity) (Real.exp_pos (z/8)).le
      exact H.trans (by unfold s at *; nlinarith only [hG,hz0])
    have hR' := mul_le_mul_of_nonneg_left hGrowth (show 0≤(B+2*A*P)*((1+s)*θ^2) by positivity)
    refine hR.trans (hR'.trans ?_)
    have h := R41_phase_tail_scalar T θ hT hθ (by linarith) hWidth
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (show 0≤B+2*A*P by positivity))
      (Real.exp_pos (z/4)).le
    have hz0 : 0≤A*P/6*θ^4*Real.exp (z/4) := by positivity
    unfold R41_phaseRemainderConst
    change _≤(A*P/6+(B+2*A*P)*(12*32^3))*θ^4*Real.exp (z/4)
    nlinarith only [H,hz0]

#print axioms R41_phase_remainder_exp_bound
end StrongMaximalEndpoint
