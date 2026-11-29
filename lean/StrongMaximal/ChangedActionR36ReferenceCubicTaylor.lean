import StrongMaximal.ChangedActionR36SmallReferenceThird
import StrongMaximal.ChangedActionR36ReferenceActionMoment
import StrongMaximal.ChangedActionR36WeightedTaylor

namespace StrongMaximalEndpoint
open Set MeasureTheory

set_option maxHeartbeats 2100000 in
theorem R36_weighted_cubic_taylor (F : ℝ→ℝ) {r a C k : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (h₁ : ∀ x≤r, DifferentiableAt ℝ F x)
    (h₂ : ∀ x≤r, DifferentiableAt ℝ (deriv F) x)
    (h₃ : ∀ x≤r, ∃ d, HasDerivAt (deriv (deriv F)) d x ∧ |d|≤C*Real.exp (k*(r-x))) :
    ∀ z≥0, |F (r-z)-F (r-a)+deriv F (r-a)*(z-a)-(deriv (deriv F) (r-a)/2)*(z-a)^2|≤
      (C*Real.exp (2*k*a))*|z-a|^3*Real.exp (k*z) := by
  intro z hz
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
  have hr (x : ℝ) (hx : x∈J) : x≤r := hx.2.trans (sub_le_self _ (le_min ha hz))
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
    have hw : 0≤w := sub_nonneg.mpr (hr x hx)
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
    have H := R36_weighted_taylor_first (F:=deriv F) (D:=deriv (deriv F)) (r:=r) (a:=a) (B:=C) (k:=k)
      ha hC hk (fun x hx => (h₂ x hx).hasDerivAt) h₃ w hw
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

theorem R36_actual_reference_action_from_third (a μ : ℝ) (ha : 0 ≤ a) (ha3 : a≤3)
    (hμ : μ=1+Real.exp (-μ)) {N t : ℕ} (hN : 0<N) (ht : 2≤t)
    (r C : ℝ) (hC : 0 ≤ C) :
    let v := fun x => (referencePayoff a N t x).toReal
    let K := fun c => ∫ z,v (r-z) ∂incrementLaw c
    let b := actionMean a-a
    let D := deriv v (r-a)
    let E := deriv (deriv v) (r-a)
    (∀ x≤r, ∃ d, HasDerivAt (deriv (deriv v)) d x ∧ |d|≤C*Real.exp ((1/16:ℝ)*(r-x))) →
    |deriv K a-actionP a*(-b*D+(tiltedVariance a 0+b^2)*E/2)|≤
      8*actionP a*(C*Real.exp (a/8))*R41_doobMomentPolyConst := by
  intro v K b D E h₃
  have h₁ (x : ℝ) (hx : x≤r) : DifferentiableAt ℝ v x :=
    (R36_reference_actual_derivatives a μ ha hμ hN ht x).1.differentiableAt
  have h₂ (x : ℝ) (hx : x≤r) : DifferentiableAt ℝ (deriv v) x :=
    (R36_reference_actual_derivatives a μ ha hμ hN ht x).2.differentiableAt
  have hT := R36_weighted_cubic_taylor v (r:=r) (a:=a) (C:=C) (k:=1/16)
    ha hC (by norm_num) h₁ h₂ h₃
  have hE : (2:ℝ)*(1/16)*a=a/8 := by ring
  rw [hE] at hT
  exact R36_actual_reference_action_taylor a μ ha ha3 hμ hN (t:=t) r D E
    (C*Real.exp (a/8)) (1/16) (by positivity) (by norm_num) hT

#print axioms R36_weighted_cubic_taylor
#print axioms R36_actual_reference_action_from_third
end StrongMaximalEndpoint
