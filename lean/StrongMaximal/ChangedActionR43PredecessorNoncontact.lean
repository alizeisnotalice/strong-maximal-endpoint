import StrongMaximal.ChangedActionR43NoncontactPhysical

namespace StrongMaximalEndpoint

/-- Noncontact does not divide by the potential. The upper threshold Q≤3/4
leaves an absolute slope margin; these are the normalized product bounds
needed after the true B budgets are verified on the active-left band. -/
theorem R43_predecessor_noncontact_buffers_numeric (Q e a₀ a₁ a₂ a₃ f₁ f₂ f₃ b₁ b₂ b₃ X Y Z : ℝ)
    (hQ : 0≤Q) (hQ' : Q≤3/4) (he : 0≤e) (he' : e≤1)
    (ha₀ : |a₀-1|≤e) (ha₁ : |a₁-1|≤e) (ha₂ : |a₂-1|≤e) (ha₃ : |a₃-1|≤e)
    (hf₁ : |f₁-1|≤e) (hf₂ : |f₂-1|≤e) (hf₃ : |f₃-1|≤e)
    (hb₁ : |b₁|≤e) (hb₂ : |b₂|≤e) (hb₃ : |b₃|≤e)
    (hX : X=a₁-Q*a₀*f₁-b₁)
    (hY : Y=a₂-Q*a₀*f₂-2*f₁*b₁-b₂)
    (hZ : Z=a₃-Q*a₀*f₃-3*f₂*b₁-3*f₁*b₂-b₃) :
    |X-(1-Q)|≤5*e ∧ |Y-(1-Q)|≤9*e ∧ |Z|≤18 := by
  have hA (v : ℝ) (hv : |v-1|≤e) : |v|≤2 := by
    rw [show v=v-1+1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hv,he'])
  have hp (v : ℝ) (hv : |v-1|≤e) : |Q*a₀*v-Q|≤(9/4)*e := by
    rw [show Q*a₀*v-Q=Q*((a₀-1)*v+(v-1)) by ring,abs_mul,abs_of_nonneg hQ]
    have h := abs_add_le ((a₀-1)*v) (v-1)
    rw [abs_mul] at h
    have h' := mul_le_mul ha₀ (hA v hv) (abs_nonneg _) he
    have ht : |(a₀-1)*v+(v-1)|≤3*e := by linarith only [h,h',hv]
    have H := mul_le_mul hQ' ht (abs_nonneg _) (by norm_num : (0:ℝ)≤3/4)
    linarith only [H]
  have h₂ : |2*f₁*b₁|≤4*e := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have H := mul_le_mul (hA f₁ hf₁) hb₁ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    linarith only [H]
  have h₃ (v b : ℝ) (hv : |v-1|≤e) (hb : |b|≤e) : |3*v*b|≤6*e := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    have H := mul_le_mul (hA v hv) hb (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    linarith only [H]
  have hZ₀ : |Q*a₀*f₃|≤3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hQ]
    have H := mul_le_mul hQ' (hA a₀ ha₀) (abs_nonneg _) (by norm_num : (0:ℝ)≤3/4)
    have H' := mul_le_mul H (hA f₃ hf₃) (abs_nonneg _) (by norm_num : (0:ℝ)≤3/4*2)
    norm_num at H' ⊢
    exact H'
  refine ⟨?_,?_,?_⟩
  · rw [hX,show a₁-Q*a₀*f₁-b₁-(1-Q)=(a₁-1)-(Q*a₀*f₁-Q)-b₁ by ring]
    have H := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha₁ (hp f₁ hf₁))) hb₁)
    linarith only [H,he]
  · rw [hY,show a₂-Q*a₀*f₂-2*f₁*b₁-b₂-(1-Q)=(a₂-1)-(Q*a₀*f₂-Q)-2*f₁*b₁-b₂ by ring]
    have H := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ha₂ (hp f₂ hf₂))) h₂)) hb₂)
    linarith only [H,he]
  · rw [hZ]
    have H := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hA a₃ ha₃) hZ₀))
        (h₃ f₂ b₁ hf₂ hb₁))) (h₃ f₁ b₂ hf₁ hb₂))) hb₃)
    linarith only [H,he']

open Filter
open scoped Topology ContDiff

set_option maxHeartbeats 6800000 in
/-- The actual nondominant-potential branch, with explicit scalar budgets
and no derivative assumptions. In particular the potential may be zero. -/
theorem R43_predecessor_noncontact_gap_rates :
    ∃ C₀ C₁ C₂ : ℝ, 0≤ C₀ ∧ 0≤ C₁ ∧ 0≤ C₂ ∧
      ∀ (a μ q ℓ α κ D : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0< N → 0< n → 0≤ a → μ=1+Real.exp (-μ) →
      0< q → q≤1/12 → |(1+q)*a|≤3 → 2*(1+q)≤(N:ℝ)*q →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let τ := Real.sqrt (n:ℝ)
      let r := T*saddleMean a (-q)
      let W := Real.sqrt T*q
      let V := T*tiltedVariance a (-q)
      let P := α*(actionP a/8)
      let F := fun u => R41_referenceDensity a t (r+u)
      let A := fun u => R43_trueDeficit a N t (r+u)
      let h := fun u => A u/F u
      let Q := R41_poissonPotential a ℓ α s t r/A 0
      let G := fun u => R43_earlyLinearGap a ℓ α μ κ s N t (r+u)
      let H := R43_earlyMillsConst/(T*q^2)
      let eA := C₀/W+H+q+1/((N:ℝ)*q)
      let eF := C₁/W
      let e₁ := 2*P*D*q+P*C₂*Real.log T/τ
      let e₂ := 2*P/(T*q)+P*C₂*Real.log T/(τ^2*q)
      let e₃ := P*C₂*Real.log T/(τ^3*q^2)
      let e := 129*(eA+eF)+e₁+e₂+e₃
      0≤ P → 0≤ D → |saddleMean a (-q)-ℓ|≤ D*q →
      H≤1/2 → 1≤ W → |V*q*deriv h 0/h 0-1|≤1 → 0≤ Q → Q≤3/4 → e≤1 →
      |deriv G 0/F 0-(1-Q)|≤5*e ∧
      |iteratedDeriv 2 G 0/(q*F 0)-(1-Q)|≤9*e ∧
      |iteratedDeriv 3 G 0/(q^2*F 0)|≤18 := by
  obtain ⟨C₀,hC₀,HA⟩ := R43_actual_deficit_all_normalized_rates
  obtain ⟨C₁,hC₁,HF⟩ := R43_actual_reference_normalized_jets
  obtain ⟨C₂,hC₂,HB⟩ := R43_actual_potential_absolute_jets
  refine ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,?_⟩
  intro a μ q ℓ α κ D N n s hN hn ha hμ hq hq' hscaled hGate hCut hSkew hErr
    t T τ r W V P F A h Q G H eA eF e₁ e₂ e₃ e hP hD hMean hM hW hSl hQ hQ' he
  let B := fun u => R41_poissonPotential a ℓ α s t (r+u)/F u
  let floor := (κ-(μ-actionMean a))*T/(N:ℝ)
  have hW₀ : 0< W := by linarith only [hW]
  have hT : 0< T := by unfold T t; positivity
  have hτ : 0<τ := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hLog : 0≤ Real.log T := Real.log_nonneg (by unfold T t; exact_mod_cast (show 1≤ n+16 by omega))
  have hH : 0≤ H := by unfold H R43_earlyMillsConst R41_centerConst R41_densityConst; positivity [halfNormalFloor_pos,Real.pi_pos]
  have hEA : 0≤ eA := by unfold eA; positivity
  have hEF : 0≤ eF := by unfold eF; positivity
  have he₁ : 0≤ e₁ := by unfold e₁; positivity
  have he₂ : 0≤ e₂ := by unfold e₂; positivity
  have he₃ : 0≤ e₃ := by unfold e₃; positivity
  have he₀ : 0≤ e := by unfold e; positivity
  have hA₁ : 129*eA≤ e := by unfold e; linarith only [hEF,he₁,he₂,he₃]
  have hF₁ : 129*eF≤ e := by unfold e; linarith only [hEA,he₁,he₂,he₃]
  have hA' : eA≤1 := by linarith only [hA₁,he]
  have hF' : eF≤1 := by linarith only [hF₁,he]
  have hB₁ : e₁≤ e := by unfold e; linarith only [hEA,hEF,he₂,he₃]
  have hB₂ : e₂≤ e := by unfold e; linarith only [hEA,hEF,he₁,he₃]
  have hB₃ : e₃≤ e := by unfold e; linarith only [hEA,hEF,he₁,he₂]
  have hAr : ∀ j≤3, |q*iteratedDeriv j A 0/(q^j*R41_referenceDensity a t r)-1|≤129*eA :=
    HA a μ q N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr hW hM hSl hA' 
  obtain ⟨hF₀,hFc,hFr⟩ := HF a q n hq hq' hscaled hCut hSkew hErr hW hF'
  change 0< F 0 at hF₀
  change ContDiff ℝ 3 F at hFc
  change ∀ j≤3, |iteratedDeriv j F 0/(q^j*F 0)-1|≤129*eF at hFr
  have hAcl : ContDiffAt ℝ 3 A 0 :=
    (R43_actual_deficit_exponential_jets a μ q N n hN ha hμ hq hq' hscaled hCut hSkew hErr).1
  have hBcl : ContDiffAt ℝ 3 B 0 :=
    R43_potential_ratio_contDiffAt a q ℓ α n s hn ha hq hq' hscaled hCut hSkew hErr
  have hh : 0< h 0 := by
    have hp : 0< R43_trueDeficit a N t r/R41_referenceDensity a t r :=
      (R43_contact_relative_deficit_mass_floor a μ q N n hN ha hμ hq hq' hscaled hGate
        hCut hSkew hErr hM).1
    change 0< R43_trueDeficit a N t (r+0)/R41_referenceDensity a t (r+0)
    rw [add_zero]
    exact hp
  have hA₀ : A 0≠0 := by
    intro hz
    have e : h 0=0 := by unfold h; rw [hz,zero_div]
    exact hh.ne' e
  have hEq : G=ᶠ[𝓝 0] fun u => A u-F u*B u-floor := by
    filter_upwards [hFc.continuous.continuousAt.eventually_ne hF₀.ne'] with u hu
    unfold G
    rw [R43_earlyLinearGap_exact]
    let U := R41_poissonPotential a ℓ α s t (r+u)
    change A u-U-floor=A u-F u*(U/F u)-floor
    rw [mul_comm (F u),div_mul_cancel₀ _ hu]
  have hBVal : q*B 0=Q*(q*A 0/F 0) := by
    let U := R41_poissonPotential a ℓ α s t r
    have p : B 0=U/F 0 := by unfold B F U; rw [add_zero]
    change q*B 0=(U/A 0)*(q*A 0/F 0)
    rw [p]
    calc
      q*(U/F 0)=U*q/F 0 := by ring
      _ = ((U/A 0)*A 0)*q/F 0 := by rw [div_mul_cancel₀ _ hA₀]
      _ = (U/A 0)*(q*A 0/F 0) := by ring
  obtain ⟨hx,hy,hz⟩ := R43_noncontact_gap_product A F B G q Q floor hAcl hFc.contDiffAt hBcl
    hq.ne' hF₀.ne' hEq hBVal
  obtain ⟨h₁,h₂,h₃⟩ := HB a q ℓ α D n s hn ha hq hq' hscaled hCut hSkew hErr hP hD hMean
  let av := fun j => q*iteratedDeriv j A 0/(q^j*F 0)
  let fv := fun j => iteratedDeriv j F 0/(q^j*F 0)
  have eF₀ : F 0=R41_referenceDensity a t r := by unfold F; rw [add_zero]
  have hAv (j : ℕ) (hj : j≤3) : |av j-1|≤e := by
    unfold av
    rw [eF₀]
    exact (hAr j hj).trans hA₁
  have hFv (j : ℕ) (hj : j≤3) : |fv j-1|≤ e := (hFr j hj).trans hF₁
  exact R43_predecessor_noncontact_buffers_numeric Q e (av 0) (av 1) (av 2) (av 3) (fv 1) (fv 2) (fv 3)
    (deriv B 0) (iteratedDeriv 2 B 0/q) (iteratedDeriv 3 B 0/q^2)
    (deriv G 0/F 0) (iteratedDeriv 2 G 0/(q*F 0)) (iteratedDeriv 3 G 0/(q^2*F 0))
    hQ hQ' he₀ he (hAv 0 (by decide)) (hAv 1 (by decide)) (hAv 2 (by decide)) (hAv 3 (by decide))
    (hFv 1 (by decide)) (hFv 2 (by decide)) (hFv 3 (by decide))
    (h₁.trans hB₁) (h₂.trans hB₂) (h₃.trans hB₃) hx hy hz

#print axioms R43_predecessor_noncontact_buffers_numeric
#print axioms R43_predecessor_noncontact_gap_rates
end StrongMaximalEndpoint
