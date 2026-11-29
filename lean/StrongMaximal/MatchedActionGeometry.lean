import StrongMaximal.AdaptiveMGF

namespace StrongMaximalEndpoint

noncomputable def actionP (a : ℝ) : ℝ := (1+Real.exp a)⁻¹
noncomputable def actionMean (a : ℝ) : ℝ := 1+a*actionP a
noncomputable def actionVariance (a : ℝ) : ℝ := 1+a^2*actionP a*(1-actionP a)

theorem actionP_pos (a : ℝ) : 0 < actionP a := by
  unfold actionP
  positivity

theorem actionP_hasDerivAt (a : ℝ) :
    HasDerivAt actionP (-actionP a*(1-actionP a)) a := by
  have hb : 1+Real.exp a ≠ 0 := by positivity
  have hh := ((Real.hasDerivAt_exp a).const_add 1).inv hb
  change HasDerivAt (fun x => (1+Real.exp x)⁻¹) _ a
  convert hh using 1 <;> try rfl
  unfold actionP
  field_simp [hb]
  <;> ring

theorem actionMean_hasDerivAt (a : ℝ) :
    HasDerivAt actionMean (actionP a-a*actionP a*(1-actionP a)) a := by
  convert (((hasDerivAt_id a).mul (actionP_hasDerivAt a)).const_add 1) using 1 <;> try rfl
  simp only [id_eq, Pi.mul_apply, Pi.pow_apply] at *
  ring

theorem actionP_mu {μ : ℝ} (hμ : μ = 1+Real.exp (-μ)) :
    actionP μ = (μ-1)/μ := by
  have hp : 0 < Real.exp μ := Real.exp_pos _
  have he : μ-1 = (Real.exp μ)⁻¹ := by rw [← Real.exp_neg]; linarith
  have hm : 0 < μ := by linarith [Real.exp_pos (-μ)]
  unfold actionP
  field_simp [hp.ne', hm.ne']
  have hh : (μ-1)*Real.exp μ = 1 := by rw [he, inv_mul_cancel₀ hp.ne']
  nlinarith

theorem actionMeanVariance_mu {μ : ℝ} (hμ : μ = 1+Real.exp (-μ)) :
    actionMean μ = μ ∧ actionVariance μ = μ ∧
    HasDerivAt actionMean 0 μ ∧ HasDerivAt (deriv actionMean) (-actionP μ) μ ∧
    HasDerivAt actionVariance (μ-1) μ := by
  have hm : 0 < μ := by linarith [Real.exp_pos (-μ)]
  have hq : 1-actionP μ = μ⁻¹ := by
    rw [actionP_mu hμ]
    field_simp [hm.ne']
    <;> ring
  have hA : μ*actionP μ = μ-1 := by
    rw [actionP_mu hμ]
    field_simp [hm.ne']
  have hB : μ*(1-actionP μ) = 1 := by rw [hq, mul_inv_cancel₀ hm.ne']
  refine ⟨by unfold actionMean; linarith, ?_, ?_, ?_, ?_⟩
  · unfold actionVariance
    calc
      _ = 1+(μ*actionP μ)*(μ*(1-actionP μ)) := by ring
      _ = μ := by rw [hA,hB]; ring
  · convert actionMean_hasDerivAt μ using 1 <;> try rfl
    linear_combination (actionP μ)*hB
  · have hf : deriv actionMean = fun a => actionP a - a*actionP a*(1-actionP a) :=
      funext fun a => (actionMean_hasDerivAt a).deriv
    rw [hf]
    have hp := actionP_hasDerivAt μ
    have hh := hp.sub (((hasDerivAt_id μ).mul hp).mul (hp.const_sub 1))
    convert hh using 1 <;> try rfl
    simp only [id_eq, Pi.mul_apply, Pi.pow_apply] at *
    first | linear_combination (actionP μ*(1-2*actionP μ))*hB | linear_combination -(actionP μ*(1-2*actionP μ))*hB
  · have hp := actionP_hasDerivAt μ
    have hh := ((((hasDerivAt_id μ).pow 2).mul hp).mul (hp.const_sub 1)).const_add 1
    convert hh using 1 <;> try rfl
    simp only [id_eq, Pi.mul_apply, Pi.pow_apply] at *
    first | linear_combination (μ*actionP μ*(2*actionP μ-1))*hB+hA | linear_combination -(μ*actionP μ*(2*actionP μ-1))*hB-hA

/-- R41 (17): exactly the cubic coefficient, before the analytic fourth-order
remainder. Here a=mu+u*eta and c=mu+v*eta in the bounded-action band. -/
theorem matchedTilt_cubic_identity (μ u v : ℝ) :
    let p := actionP μ;
    -(p/2)*(v^2-u^2) + ((μ*p)/2)*(v-u) - p/8*(μ-2*u)^2 =
      -p/8*(μ-2*v)^2 := by
  dsimp
  ring

theorem matchedTilt_cubic_nonpos (μ u v : ℝ) :
    let p := actionP μ;
    -(p/2)*(v^2-u^2) + ((μ*p)/2)*(v-u) - p/8*(μ-2*u)^2 ≤ 0 := by
  dsimp only
  rw [matchedTilt_cubic_identity]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [actionP_pos μ]) (sq_nonneg _)

/-- R42 (7): exact sharp buffer, without the factor-four degradation at
the contact edge. Holds uniformly even as both positive buffers vanish. -/
theorem clippedDerivative_sharp_buffer {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    (s+6*d)^2/(s+3*d) ≤ s+12*d := by
  by_cases hz : s+3*d = 0
  · simp [hz]
    positivity
  · apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).2
    nlinarith [mul_nonneg hs hd]

#print axioms actionMeanVariance_mu
#print axioms matchedTilt_cubic_identity
#print axioms matchedTilt_cubic_nonpos
#print axioms clippedDerivative_sharp_buffer
end StrongMaximalEndpoint
