import StrongMaximal.ChangedActionR43ActualLinearBuffers

namespace StrongMaximalEndpoint

set_option maxHeartbeats 8200000 in
/-- Explicit rates for the true G contact buffers. This closes the local
derivative-budget bridge without assuming any normalized derivative bound.
The scalar budgets and two-sided contact/state gates remain explicit. -/
theorem R43_uniform_actual_contact_buffers (l U S : ℝ) (hl : 0< l) (hU : 0≤ U) (hS : 0≤ S) :
    ∃ C₀ C₁ C₂ M : ℝ, 0≤ C₀ ∧ 0≤ C₁ ∧ 0≤ C₂ ∧ 0< M ∧
      ∀ (a μ q ℓ α κ : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0< N → 0< n → 0≤ a → μ=1+Real.exp (-μ) →
      0< q → q≤1/12 → |(1+q)*a|≤3 → 2*(1+q)≤(N:ℝ)*q →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let z := T^((1:ℝ)/12)
      let W := Real.sqrt T*q
      let K := T*tiltedVariance a (-q)*q^2
      let r := T*saddleMean a (-q)
      let P := α*(actionP a/8)
      let f := R41_referenceDensity a t
      let A := fun u => R43_trueDeficit a N t (r+u)
      let Q := fun u => R41_poissonPotential a ℓ α s t (r+u)/A u
      let G := fun u => R43_earlyLinearGap a ℓ α μ κ s N t (r+u)
      let σ := 1-Q 0
      let d := Q 0/K
      let H := R43_earlyMillsConst/(T*q^2)
      let eA := C₂/W+H+q+1/((N:ℝ)*q)
      let e := C₀*(1/T+q+1/((N:ℝ)*q)+1/(T*q^2)+1/W)+
        C₁*(1/W+H)*(1+1/W)+12*(M/z)
      let η := 129*eA+2*e+20/K
      |actionMean a-ℓ|≤ q/z → 0< P → |s t|/P≤ S →
      l^3≤ T*q^3 → T*q^3≤ U^3 → 8*M≤ z →
      H≤1/2 → 1≤ W → 1≤ K → 0≤ Q 0 → Q 0≤1 → η≤1 →
      |deriv G 0/f r-(σ+3*d)|≤η*(σ+5*d) ∧
      |iteratedDeriv 2 G 0/(q*f r)-(σ+6*d)|≤η*(σ+12*d) ∧
      |iteratedDeriv 3 G 0/(q^2*f r)|≤2*σ+460*d := by
  obtain ⟨C₀,hC₀,F₀⟩ := R43_actual_contact_deficit_slope_rates
  obtain ⟨C₁,hC₁,F₁⟩ := R43_actual_deficit_higher_rates
  obtain ⟨C₂,hC₂,F₂⟩ := R43_actual_deficit_all_normalized_rates
  obtain ⟨M,hM,FP⟩ := R43_uniform_contact_phase l U S hl hU hS
  refine ⟨C₀,C₁,C₂,M,hC₀,hC₁,hC₂,hM,?_⟩
  intro a μ q ℓ α κ N n s hN hn ha hμ hq hq' hscaled hGate hCut hSkew hErr
    t T z W K r P f A Q G σ d H eA e η hShift hP hSrc hLower hUpper hLarge hHalf hW hK hQ hQ' hη
  let V := T*tiltedVariance a (-q)
  let B := fun u => R41_poissonPotential a ℓ α s t (r+u)/f (r+u)
  let h := fun u => A u/f (r+u)
  let J₀ := C₀*(1/T+q+1/((N:ℝ)*q)+1/(T*q^2)+1/W)
  let J₁ := C₁*(1/W+H)
  let J₃ := C₁*(1/W+H)/W
  let JP := M/z
  have hT : 0< T := by unfold T t; positivity
  have hW₀ : 0< W := by linarith only [hW]
  have hK₀ : 0< K := by linarith only [hK]
  have hz : 0< z := by unfold z; positivity
  have hv : 0< tiltedVariance a (-q) := tiltedVariance_pos a (-q) (by linarith only [hq])
  have hH : 0≤ H := by unfold H R43_earlyMillsConst R41_centerConst R41_densityConst; positivity [halfNormalFloor_pos,Real.pi_pos]
  have hJ₀ : 0≤ J₀ := by unfold J₀; positivity
  have hJ₁ : 0≤ J₁ := by unfold J₁; positivity
  have hJ₃ : 0≤ J₃ := by unfold J₃; positivity
  have hJP : 0≤ JP := by unfold JP; positivity
  have hEA : 0≤ eA := by unfold eA; positivity
  have ee : e=J₀+J₁+J₃+12*JP := by unfold e J₀ J₁ J₃ JP; ring
  have he : 0≤ e := by rw [ee]; positivity
  have hηK : 2*e+20/K≤η := by unfold η; linarith only [hEA]
  have hη₀ : 0≤η := by unfold η; positivity
  have hke : 0≤20/K := by positivity
  have he₁ : e≤1 := by linarith only [hη,hηK,hke]
  have heA : eA≤1 := by unfold η at hη; linarith only [hη,he,hke]
  have hJ₀e : J₀≤ e := by rw [ee]; linarith only [hJ₁,hJ₃,hJP]
  have hJ₁e : J₁≤ e := by rw [ee]; linarith only [hJ₀,hJ₃,hJP]
  have hJ₃e : J₃≤ e := by rw [ee]; linarith only [hJ₀,hJ₁,hJP]
  have hPE : 12*JP≤ e := by rw [ee]; linarith only [hJ₀,hJ₁,hJ₃]
  have hP₂E : 2*JP≤ e := by linarith only [hPE,hJP]
  obtain ⟨hh,hSlope⟩ := F₀ a μ q N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr hHalf
  change |V*q*deriv h 0/h 0-1|≤ J₀ at hSlope
  have hSl : |V*q*deriv h 0/h 0-1|≤1 := hSlope.trans (hJ₀e.trans he₁)
  obtain ⟨h₂,h₃⟩ := F₁ a μ q N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr hHalf hSl
  change |V*iteratedDeriv 2 h 0/h 0|≤ J₁ at h₂
  change |V*iteratedDeriv 3 h 0/(q*h 0)|≤ J₃ at h₃
  have hx : |K*deriv h 0/(q*h 0)-1|≤ e := by
    have eq : K*deriv h 0/(q*h 0)=V*q*deriv h 0/h 0 := by
      unfold K V; field_simp [hq.ne'] <;> ring
    rw [eq]; exact hSlope.trans hJ₀e
  have hx₂ : |K*iteratedDeriv 2 h 0/(q^2*h 0)|≤ e := by
    have eq : K*iteratedDeriv 2 h 0/(q^2*h 0)=V*iteratedDeriv 2 h 0/h 0 := by
      unfold K V; field_simp [hq.ne'] <;> ring
    rw [eq]; exact h₂.trans hJ₁e
  have hx₃ : |K*iteratedDeriv 3 h 0/(q^3*h 0)|≤ e := by
    have eq : K*iteratedDeriv 3 h 0/(q^3*h 0)=V*iteratedDeriv 3 h 0/(q*h 0) := by
      unfold K V; field_simp [hq.ne'] <;> ring
    rw [eq]; exact h₃.trans hJ₃e
  obtain ⟨hB,hP₁,hP₂,hP₃⟩ := FP a q ℓ α n s hn ha hq hq' hscaled hCut hSkew hErr
    hShift hP hSrc hLower hUpper hLarge
  have hB₀ : 0< B 0 := (by positivity : 0<(P*T*(tiltedVariance a (-q))^2*q^2)/2).trans_le hB
  have hy : |K*deriv B 0/(q*B 0)+2|≤ e := hP₁.trans hPE
  have hy₂ : |K*iteratedDeriv 2 B 0/(q^2*B 0)|≤ e := hP₂.trans hP₂E
  have hy₃ : |K*iteratedDeriv 3 B 0/(q^3*B 0)|≤ e := hP₃.trans hP₂E
  have hA (j : ℕ) (hj : j≤3) : |q*iteratedDeriv j A 0/(q^j*f r)-1|≤η := by
    have h := F₂ a μ q N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr hW hHalf hSl heA j hj
    exact h.trans (by unfold η; linarith only [he,hke])
  exact R43_actual_linear_contact_buffers a μ q ℓ α κ e η N n s hN hn ha hμ hq hq' hscaled hGate
    hCut hSkew hErr he he₁ hη₀ hη hHalf hB₀ hQ hQ' hK hηK hx hy hx₂ hy₂ hx₃ hy₃ hA

#print axioms R43_uniform_actual_contact_buffers
end StrongMaximalEndpoint
