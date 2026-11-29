import StrongMaximal.ChangedActionR43PhaseNormalize
import StrongMaximal.ChangedActionR43ActualAuxRates

namespace StrongMaximalEndpoint

set_option maxHeartbeats 4800000 in
/-- True Poisson potential jet in saddle units. The four size gates must
still be proved uniformly on the active-left contact band. -/
theorem R43_true_phase_normalize (a q ℓ α v e : ℝ) (n : ℕ) (s : ℕ→ℝ) (hn : 0<n)
    (ha : 0≤a) (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ))
    (hv : 0<v) (he : 0≤ e) (he' : e≤1/8) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    let z := r-T*ℓ
    let P := α*(actionP a/8)
    let L := P*(R36_harmonic t-1)
    let S := T*v*q^2
    let R := fun x => R36_actualPairFullDensity a (n+13) (r+x)/R41_referenceDensity a t (r+x)
    let B := fun x => R41_poissonPotential a ℓ α s t (r+x)/R41_referenceDensity a t (r+x)
    0<P → |z/(T*v*q)+1|≤ e →
    |(L*R 0+s t)/(P*T*v^2*q^2)|≤ e →
    |L*deriv R 0/(P*v*q)|≤ e →
    |2/S+L*iteratedDeriv 2 R 0/(P*v*q^2)|≤ e →
    |L*iteratedDeriv 3 R 0/(P*v*q^3)|≤ e →
    (P*T*v^2*q^2)/2≤B 0 ∧
    |S*deriv B 0/(q*B 0)+2|≤12*e ∧
    |S*iteratedDeriv 2 B 0/(q^2*B 0)|≤2*e ∧
    |S*iteratedDeriv 3 B 0/(q^3*B 0)|≤2*e := by
  intro t T r z P L S R B hP hu hδ h₁ h₂ h₃
  let u := z/(T*v*q)
  let δ := (L*R 0+s t)/(P*T*v^2*q^2)
  let d := u^2+δ
  let V := P*T*v^2*q^2
  have hT : 0<T := by unfold T t; positivity
  have hV : 0<V := by unfold V; positivity
  have hS : 0<S := by unfold S; positivity
  obtain ⟨hd,hx,hy,hz⟩ := R43_normalized_phase_jet u δ e _ _ _ he he' hu hδ h₁ h₂ h₃
  change (1/2:ℝ)≤ d at hd
  have hd' : 0<d := (by norm_num : (0:ℝ)<1/2).trans_le hd
  obtain ⟨e₀,e₁,e₂,e₃⟩ := R43_potential_ratio_spatial_jets a q ℓ α n s hn ha hq hq' hscaled hCut hSkew hErr
  change B 0=P/T*z^2+L*R 0+s t at e₀
  change deriv B 0=2*P*z/T+L*deriv R 0 at e₁
  change iteratedDeriv 2 B 0=2*P/T+L*iteratedDeriv 2 R 0 at e₂
  change iteratedDeriv 3 B 0=L*iteratedDeriv 3 R 0 at e₃
  have hB : B 0=V*d := by
    rw [e₀]; unfold V d u δ
    field_simp [hP.ne',hT.ne',hv.ne',hq.ne'] <;> ring
  have hx' : S*deriv B 0/(q*B 0)=(2*u+L*deriv R 0/(P*v*q))/d := by
    rw [e₁,hB]; unfold S u V
    field_simp [hq.ne',hT.ne',hv.ne',hP.ne',hd'.ne'] <;> ring
  have hy' : S*iteratedDeriv 2 B 0/(q^2*B 0)=(2/S+L*iteratedDeriv 2 R 0/(P*v*q^2))/d := by
    rw [e₂,hB]; unfold S V
    field_simp [hq.ne',hT.ne',hv.ne',hP.ne',hd'.ne'] <;> ring
  have hz' : S*iteratedDeriv 3 B 0/(q^3*B 0)=(L*iteratedDeriv 3 R 0/(P*v*q^3))/d := by
    rw [e₃,hB]; unfold S V
    field_simp [hq.ne',hT.ne',hv.ne',hP.ne',hd'.ne'] <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [hB]
    have H := mul_le_mul_of_nonneg_left hd hV.le
    linarith only [H]
  · rw [hx']; exact hx
  · rw [hy']; exact hy
  · rw [hz']; exact hz

#print axioms R43_true_phase_normalize
end StrongMaximalEndpoint
