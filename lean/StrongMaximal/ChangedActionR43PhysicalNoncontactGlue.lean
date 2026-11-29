import StrongMaximal.ChangedActionR43PhysicalPointGlue

namespace StrongMaximalEndpoint

set_option maxHeartbeats 8000000 in
theorem R43_physical_noncontact_point_glue (G : ℝ→ℝ)
    (x f f' q q' Q Q' δ e : ℝ)
    (hf : 0<f) (hf' : 0<f') (hq : 0<q) (hq' : 0<q')
    (hQ : Q ≤ 1/2)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/8) (he : 0 ≤ e) (hE : 2*(9*e+δ) ≤ 1)
    (hQm : |Q'-Q| ≤ δ) (hF : |f'/f-1| ≤ δ) (hP : |q'/q-1| ≤ δ) :
    let J := fun u => G (x+u)
    let S := 1-Q
    ContDiffAt ℝ 3 J 0 →
    |deriv J 0/f'-(1-Q')| ≤ 5*e →
    |iteratedDeriv 2 J 0/(q'*f')-(1-Q')| ≤ 9*e →
    |iteratedDeriv 3 J 0/(q'^2*f')| ≤ 18 →
    DifferentiableAt ℝ G x ∧ DifferentiableAt ℝ (deriv G) x ∧
    |deriv G x/f-S| ≤ (18*e+23*δ)*S ∧
    |deriv (deriv G) x/(q*f)-S| ≤ (18*e+23*δ)*S ∧
    (∃ z, HasDerivAt (deriv (deriv G)) z x ∧ |z/(q^2*f)| ≤ 1400*S) := by
  intro J S hG hX hY hZ
  obtain ⟨hC,hD₁,hD₂,hD₃⟩ := R43_recenter_actual_local_derivatives G x hG
  rw [hD₁] at hX
  rw [hD₂] at hY
  rw [hD₃] at hZ
  have hs : 0 ≤ S := by unfold S; linarith only [hQ]
  have ht := R43_noncontact_jets_to_current Q Q' e δ
    (deriv G x/f') (deriv (deriv G) x/(q'*f')) (deriv (deriv (deriv G)) x/(q'^2*f'))
    hQ he hδ hQm hX hY hZ
  have hE₀ : 0 ≤ 2*(9*e+δ) := by positivity
  have H := R43_contact_current_jet_rescale S 0 (2*(9*e+δ)) (2*(9*e+δ)) δ (f'/f) (q'/q)
    (deriv G x/f') (deriv (deriv G) x/(q'*f')) (deriv (deriv (deriv G)) x/(q'^2*f'))
    hs le_rfl hE₀ hE₀ hE hE hδ hδ' hF hP ht.1 ht.2.1 ht.2.2
  obtain ⟨H₁,H₂,H₃⟩ := R43_local_jet_factors G x f f' q q' hf hf' hq hq'
  rw [H₁,H₂,H₃] at H
  have hG₂ : ContDiffAt ℝ 2 (deriv G) x := hC.derivWithin (by decide)
  have hG₁ : ContDiffAt ℝ 1 (deriv (deriv G)) x := hG₂.derivWithin (by decide)
  refine ⟨hC.differentiableAt (by decide),hG₂.differentiableAt (by decide),?_,?_,?_⟩
  · simp only [mul_zero,add_zero] at H
    refine H.1.trans (mul_le_mul_of_nonneg_right ?_ hs)
    linarith only [hδ]
  · simp only [mul_zero,add_zero] at H
    exact H.2.1.trans_eq (by ring)
  · exact ⟨_,(hG₁.differentiableAt (by decide)).hasDerivAt,by simpa only [add_zero] using H.2.2⟩

#print axioms R43_physical_noncontact_point_glue
end StrongMaximalEndpoint
