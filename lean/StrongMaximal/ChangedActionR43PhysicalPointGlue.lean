import StrongMaximal.ChangedActionR43ActualJetCoordinates

namespace StrongMaximalEndpoint

/-- A checked pointwise handoff from predecessor local derivative
coordinates to the common physical current-layer coordinates. -/
theorem R43_physical_contact_point_glue (G : ℝ→ℝ)
    (x f f' q q' Q Q' K K' δ e : ℝ)
    (hf : 0<f) (hf' : 0<f') (hq : 0<q) (hq' : 0<q')
    (hQ : 0<Q) (hQ' : Q ≤ 1) (hK : 1 ≤ K) (hQ₀ : 0 ≤ Q')
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/8) (he : 0 ≤ e) (hE : 19*e+25*δ ≤ 1)
    (hQm : |Q'-Q| ≤ δ*(Q/K)) (hKm : |K'/K-1| ≤ δ)
    (hF : |f'/f-1| ≤ δ) (hP : |q'/q-1| ≤ δ) :
    let J := fun u => G (x+u)
    let S := 1-Q
    let d := Q/K
    let S' := max (1-Q') 0
    let d' := Q'/K'
    ContDiffAt ℝ 3 J 0 →
    |deriv J 0/f'-(S'+3*d')| ≤ e*(S'+5*d') →
    |iteratedDeriv 2 J 0/(q'*f')-(S'+6*d')| ≤ e*(S'+12*d') →
    |iteratedDeriv 3 J 0/(q'^2*f')| ≤ 2*S'+461*d' →
    DifferentiableAt ℝ G x ∧ DifferentiableAt ℝ (deriv G) x ∧
    |deriv G x/f-(S+3*d)| ≤ (19*e+46*δ)*(S+d) ∧
    |deriv (deriv G) x/(q*f)-(S+6*d)| ≤ (19*e+46*δ)*(S+d) ∧
    (∃ z, HasDerivAt (deriv (deriv G)) z x ∧ |z/(q^2*f)|≤1400*(S+d)) := by
  intro J S d S' d' hG hX hY hZ
  obtain ⟨hC,hD₁,hD₂,hD₃⟩ := R43_recenter_actual_local_derivatives G x hG
  rw [hD₁] at hX
  rw [hD₂] at hY
  rw [hD₃] at hZ
  have hδ'' : δ ≤ 1/2 := by linarith only [hδ']
  obtain ⟨hK',hS',hd'⟩ := R43_contact_transport_numeric Q Q' K K' δ hQ hQ' hK hδ hδ'' hQm hKm
  have hd₀ : 0<d := by unfold d; positivity
  have hs : 0 ≤ S := sub_nonneg.mpr hQ'
  have he' : e ≤ 1/8 := by linarith only [hE,hδ]
  have ht := R43_contact_jet_current_transport S d S' d' δ e
    (deriv G x/f') (deriv (deriv G) x/(q'*f')) (deriv (deriv (deriv G)) x/(q'^2*f'))
    hs hd₀ (le_max_right _ _) (div_nonneg hQ₀ hK'.le) hδ hδ' he he' hS' hd' hX hY hZ
  have H := R43_contact_current_jet_rescale S d (8*e+13*δ) (19*e+25*δ) δ (f'/f) (q'/q)
    (deriv G x/f') (deriv (deriv G) x/(q'*f')) (deriv (deriv (deriv G)) x/(q'^2*f'))
    hs hd₀.le (by positivity) (by positivity) (by linarith only [hE,he,hδ]) hE
    hδ hδ' hF hP ht.1 ht.2.1 ht.2.2
  obtain ⟨H₁,H₂,H₃⟩ := R43_local_jet_factors G x f f' q q' hf hf' hq hq'
  rw [H₁,H₂,H₃] at H
  have hcd₂ : ContDiffAt ℝ 2 (deriv G) x := hC.derivWithin (by decide)
  have hcd₁ : ContDiffAt ℝ 1 (deriv (deriv G)) x := hcd₂.derivWithin (by decide)
  refine ⟨hC.differentiableAt (by decide),hcd₂.differentiableAt (by decide),?_,?_,?_⟩
  · exact H.1.trans (mul_le_mul_of_nonneg_right (by linarith only [he,hδ]) (by positivity))
  · exact H.2.1.trans_eq (by ring)
  · exact ⟨_,(hcd₁.differentiableAt (by decide)).hasDerivAt,H.2.2⟩

#print axioms R43_physical_contact_point_glue
end StrongMaximalEndpoint
