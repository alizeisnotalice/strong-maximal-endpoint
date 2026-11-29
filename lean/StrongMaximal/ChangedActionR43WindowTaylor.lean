import StrongMaximal.ChangedActionR36ReferenceCubicTaylor

namespace StrongMaximalEndpoint
open Set MeasureTheory

theorem R43_window_weighted_taylor_first {F D : ℝ→ℝ} {r a B k L : ℝ}
    (ha : 0 ≤ a) (haL : a ≤ L) (hB : 0 ≤ B) (hk : 0 ≤ k)
    (hF : ∀ y∈Icc (r-L) r, HasDerivAt F (D y) y)
    (hD : ∀ y∈Icc (r-L) r, ∃ d, HasDerivAt D d y ∧ |d|≤B*Real.exp (k*(r-y))) :
    ∀ z≥0, z ≤ L → |F (r-z)-F (r-a)+D (r-a)*(z-a)|≤
      (B*Real.exp (k*a))*(z-a)^2*Real.exp (k*z) := by
  intro z hz hzL
  let I := Icc (r-max a z) (r-min a z)
  let X := r-a
  let Y := r-z
  let T := max a z
  let R := B*Real.exp (k*T)
  have hX : X∈I :=
    ⟨sub_le_sub_left (le_max_left _ _) _,sub_le_sub_left (min_le_left _ _) _⟩
  have hY : Y∈I :=
    ⟨sub_le_sub_left (le_max_right _ _) _,sub_le_sub_left (min_le_right _ _) _⟩
  have hr (y : ℝ) (hy : y∈I) : y∈Icc (r-L) r :=
    ⟨(sub_le_sub_left (max_le haL hzL) r).trans hy.1,hy.2.trans (sub_le_self _ (le_min ha hz))⟩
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


set_option maxHeartbeats 3300000 in
theorem R43_window_weighted_cubic_taylor (F : ℝ→ℝ) {r a C k L : ℝ}
    (ha : 0 ≤ a) (haL : a ≤ L) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (h₁ : ∀ x∈Icc (r-L) r, DifferentiableAt ℝ F x)
    (h₂ : ∀ x∈Icc (r-L) r, DifferentiableAt ℝ (deriv F) x)
    (h₃ : ∀ x∈Icc (r-L) r, ∃ d, HasDerivAt (deriv (deriv F)) d x ∧ |d|≤C*Real.exp (k*(r-x))) :
    ∀ z≥0, z ≤ L → |F (r-z)-F (r-a)+deriv F (r-a)*(z-a)-(deriv (deriv F) (r-a)/2)*(z-a)^2|≤
      (C*Real.exp (2*k*a))*|z-a|^3*Real.exp (k*z) := by
  intro z hz hzL
  let T := max a z
  let J := Icc (r-T) (r-min a z)
  let x₀ := r-a
  let x₁ := r-z
  let D := deriv F x₀
  let E := deriv (deriv F) x₀
  let P := fun x : ℝ => F x-D*(x-x₀)-(E/2)*(x-x₀)^2
  let M := (C*Real.exp (2*k*a))*|z-a|^2*Real.exp (k*z)
  have hJ₀ : x₀∈J := ⟨sub_le_sub_left (le_max_left _ _) _,sub_le_sub_left (min_le_left _ _) _⟩
  have hJ₁ : x₁∈J := ⟨sub_le_sub_left (le_max_right _ _) _,sub_le_sub_left (min_le_right _ _) _⟩
  have hr (x : ℝ) (hx : x∈J) : x∈Icc (r-L) r :=
    ⟨(sub_le_sub_left (max_le haL hzL) r).trans hx.1,hx.2.trans (sub_le_self _ (le_min ha hz))⟩
  have hP (x : ℝ) (hx : x∈J) : HasDerivAt P (deriv F x-D-E*(x-x₀)) x := by
    have h := (hasDerivAt_id x).sub_const x₀
    have H := (((h₁ x (hr x hx)).hasDerivAt.sub (h.const_mul D)).sub
      ((h.pow 2).const_mul (E/2)))
    convert H using 1
    · rfl
    · norm_num [id_eq]
      ring
  have hDer (x : ℝ) (hx : x∈J) : ‖deriv P x‖≤M := by
    let w := r-x
    have hw : 0≤w := sub_nonneg.mpr (hr x hx).2
    have hwm : w≤a+z := by
      have hu : r-T≤x := hx.1
      have hT : T≤a+z := max_le (le_add_of_nonneg_right hz) (le_add_of_nonneg_left ha)
      unfold w; linarith only [hu,hT]
    have hb : |w-a|≤|z-a| := by
      have p : min a z≤w := by unfold w; linarith only [hx.2]
      have q : w ≤ max a z := by
        have H : r-max a z≤x := hx.1
        unfold w; linarith only [H]
      rcases le_total a z with h|h
      · rw [min_eq_left h] at p
        rw [max_eq_right h] at q
        rw [abs_of_nonneg (sub_nonneg.mpr p),abs_of_nonneg (sub_nonneg.mpr h)]
        exact sub_le_sub_right q _
      · rw [min_eq_right h] at p
        rw [max_eq_left h] at q
        rw [abs_of_nonpos (sub_nonpos.mpr q),abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [p]
    have hwL : w ≤ L := by
      have H := (hr x hx).1
      change r-L ≤ x at H
      unfold w
      linarith only [H]
    have H := R43_window_weighted_taylor_first (F:=deriv F) (D:=deriv (deriv F)) (r:=r) (a:=a) (B:=C) (k:=k)
      ha haL hC hk (fun x hx => (h₂ x hx).hasDerivAt) h₃ w hw hwL
    change |deriv F (r-w)-D+E*(w-a)|≤_ at H
    have e : r-w=x := by unfold w; ring
    rw [e,show deriv F x-D+E*(w-a)=deriv F x-D-E*(x-x₀) by unfold w x₀; ring] at H
    rw [(hP x hx).deriv,Real.norm_eq_abs]
    refine H.trans ?_
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwm hk)
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h₂
    have haE : 0≤C*Real.exp (k*a) := by positivity
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ haE) he (Real.exp_nonneg _) (by positivity)).trans_eq ?_
    unfold M
    rw [mul_add,Real.exp_add,show 2*k*a=k*a+k*a by ring,Real.exp_add]
    ring
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (hx : x∈J) => (hP x hx).differentiableAt) hDer (convex_Icc _ _) hJ₀ hJ₁
  simp only [Real.norm_eq_abs] at H
  have e : P x₁-P x₀=F (r-z)-F (r-a)+D*(z-a)-(E/2)*(z-a)^2 := by unfold P x₀ x₁; ring
  rw [e,show x₁-x₀= -(z-a) by unfold x₀ x₁; ring,abs_neg] at H
  exact H.trans_eq (by unfold M; ring)


#print axioms R43_window_weighted_taylor_first
#print axioms R43_window_weighted_cubic_taylor
end StrongMaximalEndpoint
