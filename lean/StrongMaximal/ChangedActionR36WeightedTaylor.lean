import StrongMaximal.ChangedActionR36ActionCancellation

namespace StrongMaximalEndpoint
open Set MeasureTheory

theorem R36_weighted_taylor_first {F D : ℝ→ℝ} {r a B k : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hk : 0 ≤ k)
    (hF : ∀ y≤r, HasDerivAt F (D y) y)
    (hD : ∀ y≤r, ∃ d, HasDerivAt D d y ∧ |d|≤B*Real.exp (k*(r-y))) :
    ∀ z≥0, |F (r-z)-F (r-a)+D (r-a)*(z-a)|≤
      (B*Real.exp (k*a))*(z-a)^2*Real.exp (k*z) := by
  intro z hz
  let I := Icc (r-max a z) (r-min a z)
  let X := r-a
  let Y := r-z
  let T := max a z
  let R := B*Real.exp (k*T)
  have hX : X∈I :=
    ⟨sub_le_sub_left (le_max_left _ _) _,sub_le_sub_left (min_le_left _ _) _⟩
  have hY : Y∈I :=
    ⟨sub_le_sub_left (le_max_right _ _) _,sub_le_sub_left (min_le_right _ _) _⟩
  have hr (y : ℝ) (hy : y∈I) : y≤r := hy.2.trans (sub_le_self _ (le_min ha hz))
  have hV (y : ℝ) (hy : y∈I) : DifferentiableAt ℝ D y ∧ |deriv D y|≤R := by
    obtain ⟨d,hd,hd'⟩ := hD y (hr y hy)
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv]
    have rY : r-y≤T := by
      have H : r-max a z≤y := hy.1
      unfold T
      linarith only [H]
    exact hd'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left rY hk)) hB)
  have hDist (y : ℝ) (hy : y∈I) : |y-X|≤|z-a| := by
    have A : r-max a z≤y := hy.1
    have B : y≤r-min a z := hy.2
    rcases le_total a z with h|h
    · rw [max_eq_right h] at A
      rw [min_eq_left h] at B
      rw [abs_of_nonpos (by unfold X; linarith only [B]),abs_of_nonneg (sub_nonneg.mpr h)]
      unfold X; linarith only [A]
    · rw [max_eq_left h] at A
      rw [min_eq_right h] at B
      rw [abs_of_nonneg (by unfold X; linarith only [A]),abs_of_nonpos (sub_nonpos.mpr h)]
      unfold X; linarith only [B]
  let P := fun y : ℝ => F y-D X*y
  have hP (y : ℝ) (hy : y∈I) : HasDerivAt P (D y-D X) y := by
    have H := (hF y (hr y hy)).sub ((hasDerivAt_id y).const_mul (D X))
    convert H using 1
    · rfl
    · simp only [mul_one]
  have hR : 0 ≤ R := by unfold R; positivity
  have hP' (y : ℝ) (hy : y∈I) : ‖deriv P y‖≤R*|z-a| := by
    have H := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hV x hx).1) (fun x hx => by rw [Real.norm_eq_abs]; exact (hV x hx).2)
      (convex_Icc _ _) hX hy
    simp only [Real.norm_eq_abs] at H
    rw [(hP y hy).deriv,Real.norm_eq_abs]
    exact H.trans (mul_le_mul_of_nonneg_left (hDist y hy) hR)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hP x hx).differentiableAt) hP' (convex_Icc _ _) hX hY
  simp only [Real.norm_eq_abs] at H
  have he : P Y-P X=F (r-z)-F (r-a)+D (r-a)*(z-a) := by unfold P X Y; ring
  have hyx : |Y-X|=|z-a| := by
    rw [show Y-X= -(z-a) by unfold Y X; ring,abs_neg]
  rw [he,hyx] at H
  refine H.trans ?_
  rw [show R*|z-a| * |z-a| = R*(z-a)^2 by rw [← sq_abs (z-a)]; ring]
  unfold R
  have hMax : T≤a+z := max_le (le_add_of_nonneg_right hz) (le_add_of_nonneg_left ha)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMax hk)) hB)
    (sq_nonneg _)).trans_eq ?_
  rw [mul_add,Real.exp_add]
  ring

theorem R36_actual_cancellation_from_second (a μ ℓ α : ℝ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (ha3 : a≤3) (hμ : μ=1+Real.exp (-μ)) {N t : ℕ}
    (hN : 0<N) (ht : 2≤t) (r B k : ℝ) (hB : 0 ≤ B) (hk : 0 ≤ k) (hk' : k≤1/8) :
    let F := R36_nonlinearCorrection a ℓ α s N t
    let G := fun c => ∫ z,F (r-z) ∂incrementLaw c
    (∀ x≤r, DifferentiableAt ℝ F x) →
    (∀ x≤r, ∃ d, HasDerivAt (deriv F) d x ∧ |d|≤B*Real.exp (k*(r-x))) →
    |deriv G a+actionP a*(actionMean a-a)*deriv F (r-a)|≤
      8*actionP a*(B*Real.exp (k*a))*R41_doobMomentPolyConst := by
  intro F G hF hF₂
  have hRem := R36_weighted_taylor_first (F:=F) (D:=deriv F) (r:=r) ha hB hk
    (fun x hx => (hF x hx).hasDerivAt) hF₂
  exact R36_nonlinear_action_taylor_cancel a μ ℓ α s ha ha3 hμ hN ht r (deriv F (r-a))
    (B*Real.exp (k*a)) k (by positivity) hk' hRem

#print axioms R36_weighted_taylor_first
#print axioms R36_actual_cancellation_from_second
end StrongMaximalEndpoint
