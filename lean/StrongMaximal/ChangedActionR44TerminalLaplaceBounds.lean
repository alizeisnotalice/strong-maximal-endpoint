import StrongMaximal.ChangedActionR44TerminalTailTransfer

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory

/-- A common left envelope controls both *different* terminal costs:
the weighted exponential and the expected shortfall. -/
theorem R44_terminal_tail_integral_bounds (f : ℝ→ℝ) (r q K : ℝ)
    (hf : Measurable f) (hf₀ : ∀ x, 0≤f x) (hq : 0<q) (hK : 0≤K)
    (H : ∀ u : ℝ, 0<u → f (r-u)≤K*f r*Real.exp (-q*u)) :
    (∫ u : ℝ in Ioi 0,Real.exp (-u)*f (r-u))≤K*f r/(1+q) ∧
    (∫ u : ℝ in Ioi 0,u*f (r-u))≤K*f r/q^2 := by
  let b := K*f r
  have hb : 0≤b := mul_nonneg hK (hf₀ r)
  have hr : 0<1+q := by positivity
  let s : Set ℝ := Ioi 0
  let E := fun u : ℝ => b*Real.exp (-(1+q)*u)
  let M := fun u : ℝ => b*(u*Real.exp (-q*u))
  have hE : IntegrableOn E s := by
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(0:ℝ)) (p:=1) (b:=1+q)
      (by norm_num) (by norm_num) hr
    have J : IntegrableOn (fun u : ℝ => Real.exp (-(1+q)*u)) s := by
      simpa only [s,Real.rpow_zero,Real.rpow_one,one_mul,neg_mul] using H
    exact J.const_mul b
  have hM : IntegrableOn M s := by
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(1:ℝ)) (p:=1) (b:=q)
      (by norm_num) (by norm_num) hq
    have J : IntegrableOn (fun u : ℝ => u*Real.exp (-q*u)) s := by
      simpa only [s,Real.rpow_one,neg_mul] using H
    exact J.const_mul b
  let E' := fun u : ℝ => Real.exp (-u)*f (r-u)
  let M' := fun u : ℝ => u*f (r-u)
  have hE' (u : ℝ) (hu : u∈s) : E' u≤E u := by
    have H := mul_le_mul_of_nonneg_left (H u hu) (Real.exp_nonneg (-u))
    unfold E E'
    rw [show -(1+q)*u=-u+(-q*u) by ring,Real.exp_add]
    exact H.trans_eq (by unfold b; ring)
  have hM' (u : ℝ) (hu : u∈s) : M' u≤M u := by
    have hu₀ : 0≤u := (show 0<u from hu).le
    exact (mul_le_mul_of_nonneg_left (H u hu) hu₀).trans_eq (by unfold M b; ring)
  have hEI : IntegrableOn E' s := by
    refine hE.mono' ((Real.continuous_exp.measurable.comp measurable_neg).mul
      (hf.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall (fun u hu => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf₀ _))]
      exact hE' u hu)
  have hMI : IntegrableOn M' s := by
    refine hM.mono' (measurable_id.mul (hf.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall (fun u hu => by
      rw [Real.norm_of_nonneg (mul_nonneg (show 0<u from hu).le (hf₀ _))]
      exact hM' u hu)
  have e₀ : (∫ u : ℝ in s,E u)=b/(1+q) := by
    unfold E s
    rw [integral_const_mul]
    have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(1:ℝ)) (r:=1+q) (by norm_num) hr
    simp only [sub_self,Real.rpow_zero,one_mul,Real.rpow_one,Real.Gamma_one,neg_mul] at H
    simp_rw [neg_mul]
    rw [H]
    ring
  have e₁ : (∫ u : ℝ in s,M u)=b/q^2 := by
    unfold M s
    rw [integral_const_mul]
    have Ha := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(2:ℝ)) (r:=q) (by norm_num) hq
    rw [show (2:ℝ)-1=1 by norm_num,Real.Gamma_two] at Ha
    simp only [Real.rpow_one,Real.rpow_two,neg_mul] at Ha
    simp_rw [neg_mul]
    rw [Ha]
    ring
  exact ⟨(setIntegral_mono_on hEI hE measurableSet_Ioi hE').trans_eq e₀,
    (setIntegral_mono_on hMI hM measurableSet_Ioi hM').trans_eq e₁⟩

#print axioms R44_terminal_tail_integral_bounds
end StrongMaximalEndpoint
