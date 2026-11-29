import StrongMaximal.ChangedActionR43PredecessorRelaxedSign

namespace StrongMaximalEndpoint

theorem R43_linear_buffers_relaxed_numeric
    (Q K e η δ x y X Y X₃ Y₃ a₀ a₁ a₂ a₃ b₁ b₂ b₃ XG YG ZG : ℝ)
    (hQ : 0≤ Q) (hδ : 0≤δ) (hQ' : -(δ*(Q/K))≤1-Q) (hK : 1≤ K) (he : 0≤ e) (he' : e≤1)
    (hη : 0≤η) (hη' : η≤1) (hηK : 2*e+20/K≤η)
    (hX₁ : |x-1|≤ e) (hY₁ : |y+2|≤ e) (hX₂ : |X|≤ e) (hY₂ : |Y|≤ e)
    (hX₃ : |X₃|≤ e) (hY₃ : |Y₃|≤ e)
    (ha₀ : |a₀-1|≤η) (ha₁ : |a₁-1|≤η) (ha₂ : |a₂-1|≤η) (ha₃ : |a₃-1|≤η)
    (hb₁ : b₁=(Q/K)*(x-y)) (hb₂ : b₂=(Q/K)*(X-Y-2*(x-y)*x/K))
    (hb₃ : b₃=(Q/K)*(X₃-Y₃)-3*b₁*X/K-3*b₂*x/K)
    (hG₁ : XG=(1-Q)*a₁+b₁*a₀) (hG₂ : YG=(1-Q)*a₂+2*b₁*a₁+b₂*a₀)
    (hG₃ : ZG=(1-Q)*a₃+3*b₁*a₂+3*b₂*a₁+b₃*a₀) :
    let s := max (1-Q) 0
    let d := Q/K
    |XG-(s+3*d)|≤(η+2*δ)*(s+5*d) ∧ |YG-(s+6*d)|≤(η+2*δ)*(s+12*d) ∧
    |ZG|≤2*s+(460+2*δ)*d := by
  intro s d
  have hK₀ : 0< K := by linarith only [hK]
  have hd : 0≤ d := div_nonneg hQ hK₀.le
  obtain ⟨h1,h2⟩ := R43_contact_quotient_buffer_numeric Q K e x y X Y b₁ b₂
    hQ hK₀ he he' hX₁ hY₁ hX₂ hY₂ hb₁ hb₂
  have hηE : 2*e≤η := by linarith only [hηK,show 0≤20/K by positivity]
  have h1' : |b₁-3*d|≤η*d := h1.trans (mul_le_mul_of_nonneg_right hηE hd)
  have h2' : |b₂|≤η*d := h2.trans (mul_le_mul_of_nonneg_right hηK hd)
  have absTwo (z a : ℝ) (h : |z-1|≤ a) (ha : a≤1) : |z|≤2 := by
    rw [show z=z-1+1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [h,ha])
  have hB₁ : |b₁|≤5*d := by
    rw [show b₁=b₁-3*d+3*d by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0≤3*d)]
    have h := mul_le_mul_of_nonneg_right hη' hd
    linarith only [h,h1',hd]
  have hB₂ : |b₂|≤22*d := by
    have h := mul_le_mul_of_nonneg_right hη' hd
    linarith only [h,h2',hd]
  have hB₃ := R43_contact_third_buffer_numeric d K x X X₃ Y₃ b₁ b₂ b₃ hd hK
    (absTwo x e hX₁ he') (hX₂.trans he') (hX₃.trans he') (hY₃.trans he') hB₁ hB₂ hb₃
  exact R43_predecessor_relaxed_buffer_numeric (1-Q) d η δ a₀ a₁ a₂ a₃ b₁ b₂ b₃ XG YG ZG
    hd hη hη' hδ hQ' ha₀ ha₁ ha₂ ha₃ h1' h2' hB₃ hG₁ hG₂ hG₃

set_option maxHeartbeats 7400000 in
/-- The predecessor early-left linearized gap has the 3d and 6d contact
buffers, under the explicit normalized phase/deficit smallness budgets. -/
theorem R43_actual_linear_relaxed_contact_buffers
    (a μ q ℓ α κ e η δ : ℝ) (N n : ℕ) (s : ℕ→ℝ)
    (hN : 0< N) (hn : 0< n) (ha : 0≤ a) (hμ : μ=1+Real.exp (-μ))
    (hq : 0< q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hGate : 2*(1+q)≤(N:ℝ)*q)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ))
    (he : 0≤ e) (he' : e≤1) (hη : 0≤η) (hη' : η≤1) (hδ : 0≤δ) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    let K := T*tiltedVariance a (-q)*q^2
    let f := R41_referenceDensity a t
    let A := fun u => R43_trueDeficit a N t (r+u)
    let B := fun u => R41_poissonPotential a ℓ α s t (r+u)/f (r+u)
    let h := fun u => A u/f (r+u)
    let Q := fun u => R41_poissonPotential a ℓ α s t (r+u)/A u
    let G := fun u => R43_earlyLinearGap a ℓ α μ κ s N t (r+u)
    let σ := 1-Q 0
    let d := Q 0/K
    R43_earlyMillsConst/(T*q^2)≤1/2 → 0< B 0 → 0≤ Q 0 → -(δ*d)≤σ → 1≤ K → 2*e+20/K≤η →
    |K*deriv h 0/(q*h 0)-1|≤ e → |K*deriv B 0/(q*B 0)+2|≤ e →
    |K*iteratedDeriv 2 h 0/(q^2*h 0)|≤ e → |K*iteratedDeriv 2 B 0/(q^2*B 0)|≤ e →
    |K*iteratedDeriv 3 h 0/(q^3*h 0)|≤ e → |K*iteratedDeriv 3 B 0/(q^3*B 0)|≤ e →
    (∀ j≤3, |q*iteratedDeriv j A 0/(q^j*f r)-1|≤η) →
    |deriv G 0/f r-(max σ 0+3*d)|≤(η+2*δ)*(max σ 0+5*d) ∧
    |iteratedDeriv 2 G 0/(q*f r)-(max σ 0+6*d)|≤(η+2*δ)*(max σ 0+12*d) ∧
    |iteratedDeriv 3 G 0/(q^2*f r)|≤2*max σ 0+(460+2*δ)*d := by
  intro t T r K f A B h Q G σ d hM hB hQ hQ' hK hηK hx hy hX hY hX₃ hY₃ hA
  let aV := fun j => q*iteratedDeriv j A 0/(q^j*f r)
  let b := fun j => -iteratedDeriv j Q 0/q^j
  let x := K*deriv h 0/(q*h 0)
  let y := K*deriv B 0/(q*B 0)
  let X := K*iteratedDeriv 2 h 0/(q^2*h 0)
  let Y := K*iteratedDeriv 2 B 0/(q^2*B 0)
  let X₃ := K*iteratedDeriv 3 h 0/(q^3*h 0)
  let Y₃ := K*iteratedDeriv 3 B 0/(q^3*B 0)
  obtain ⟨hb₁,hb₂,hb₃⟩ := R43_actual_contact_scaled_quotient_jets a μ q ℓ α N n s hN hn ha hμ hq hq'
    hscaled hGate hCut hSkew hErr hM hB
  obtain ⟨_,hG₁,hG₂,hG₃⟩ := R43_actual_linear_gap_jet_product a μ q ℓ α κ N n s hN hn ha hμ hq hq'
    hscaled hGate hCut hSkew hErr hM
  have hb₁' : b 1=(Q 0/K)*(x-y) := by
    unfold b
    rw [iteratedDeriv_one,pow_one]
    exact hb₁
  have hb₃' : b 3=(Q 0/K)*(X₃-Y₃)-3*b 1*X/K-3*b 2*x/K := by
    simp only [b,iteratedDeriv_one,pow_one]
    exact hb₃
  exact R43_linear_buffers_relaxed_numeric (Q 0) K e η δ x y X Y X₃ Y₃ (aV 0) (aV 1) (aV 2) (aV 3)
    (b 1) (b 2) (b 3) (deriv G 0/f r) (iteratedDeriv 2 G 0/(q*f r)) (iteratedDeriv 3 G 0/(q^2*f r))
    hQ hδ hQ' hK he he' hη hη' hηK hx hy hX hY hX₃ hY₃
    (hA 0 (by decide)) (hA 1 (by decide)) (hA 2 (by decide)) (hA 3 (by decide))
    hb₁' hb₂ hb₃' hG₁ hG₂ hG₃

set_option maxHeartbeats 8200000 in
/-- Explicit rates for the true G contact buffers. This closes the local
derivative-budget bridge without assuming any normalized derivative bound.
The scalar budgets and two-sided contact/state gates remain explicit. -/
theorem R43_uniform_predecessor_contact_buffers (l U S : ℝ) (hl : 0< l) (hU : 0≤ U) (hS : 0≤ S) :
    ∃ C₀ C₁ C₂ M : ℝ, 0≤ C₀ ∧ 0≤ C₁ ∧ 0≤ C₂ ∧ 0< M ∧
      ∀ (a μ q ℓ α κ δ : ℝ) (N n : ℕ) (s : ℕ→ℝ),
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
      H≤1/2 → 1≤ W → 1≤ K → 0≤ Q 0 → 0≤δ → -(δ*d)≤σ → η≤1 →
      |deriv G 0/f r-(max σ 0+3*d)|≤(η+2*δ)*(max σ 0+5*d) ∧
      |iteratedDeriv 2 G 0/(q*f r)-(max σ 0+6*d)|≤(η+2*δ)*(max σ 0+12*d) ∧
      |iteratedDeriv 3 G 0/(q^2*f r)|≤2*max σ 0+(460+2*δ)*d := by
  obtain ⟨C₀,hC₀,F₀⟩ := R43_actual_contact_deficit_slope_rates
  obtain ⟨C₁,hC₁,F₁⟩ := R43_actual_deficit_higher_rates
  obtain ⟨C₂,hC₂,F₂⟩ := R43_actual_deficit_all_normalized_rates
  obtain ⟨M,hM,FP⟩ := R43_uniform_contact_phase l U S hl hU hS
  refine ⟨C₀,C₁,C₂,M,hC₀,hC₁,hC₂,hM,?_⟩
  intro a μ q ℓ α κ δ N n s hN hn ha hμ hq hq' hscaled hGate hCut hSkew hErr
    t T z W K r P f A Q G σ d H eA e η hShift hP hSrc hLower hUpper hLarge hHalf hW hK hQ hδ hQ' hη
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
  exact R43_actual_linear_relaxed_contact_buffers a μ q ℓ α κ e η δ N n s hN hn ha hμ hq hq' hscaled hGate
    hCut hSkew hErr he he₁ hη₀ hη hδ hHalf hB₀ hQ hQ' hK hηK hx hy hx₂ hy₂ hx₃ hy₃ hA

#print axioms R43_linear_buffers_relaxed_numeric
#print axioms R43_actual_linear_relaxed_contact_buffers
#print axioms R43_uniform_predecessor_contact_buffers
end StrongMaximalEndpoint
