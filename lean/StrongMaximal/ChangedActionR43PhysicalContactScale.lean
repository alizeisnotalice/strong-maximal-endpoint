import StrongMaximal.ChangedActionR43ContactScale
import StrongMaximal.ChangedActionLeftSource
import StrongMaximal.ChangedActionR36SignedSaddleCalibration

namespace StrongMaximalEndpoint

set_option maxHeartbeats 4700000 in
theorem R43_contact_relative_deficit_mass_floor (a μ q : ℝ) (N n : ℕ)
    (hN : 0<N) (ha : 0≤ a) (hμ : μ=1+Real.exp (-μ))
    (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hGate : 2*(1+q)≤(N:ℝ)*q)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    let h := R43_trueDeficit a N t r/R41_referenceDensity a t r
    R43_earlyMillsConst/(T*q^2)≤1/2 →
    0<h ∧ (1/8:ℝ)≤q*h := by
  intro t T r h hhalf
  let M := R43_signedLeftMass N q
  have hM : 1/(2*q*(1+q))≤ M := R43_signedLeftMass_floor hN hq hGate
  have hp : 0<M := (by positivity : 0<1/(2*q*(1+q))).trans_le hM
  have H : |h/M-1|≤ R43_earlyMillsConst/(T*q^2) := by
    unfold h
    rw [div_div,mul_comm (R41_referenceDensity a t r) M]
    exact R43_earlyMills_physical a μ q n N hN ha hμ hq hq' hscaled hGate hCut hSkew hErr
  have h1 : (1/2:ℝ)≤h/M := by linarith only [(abs_le.mp H).1,hhalf]
  have h2 := (le_div_iff₀ hp).1 h1
  have hh : 0<h := (by positivity : 0<(1/2:ℝ)*M).trans_le h2
  have h3 : 1/(4*(1+q))≤q*h := by
    have e : (1/(2*q*(1+q)))*(q/2)=1/(4*(1+q)) := by
      field_simp [hq.ne',show 1+q≠0 by positivity] <;> ring
    rw [← e]
    exact (mul_le_mul_of_nonneg_right hM (by positivity)).trans (by
      have J := mul_le_mul_of_nonneg_left h2 hq.le
      linarith only [J])
  refine ⟨hh,?_⟩
  exact (show (1/8:ℝ)≤1/(4*(1+q)) from
    (le_div_iff₀ (by positivity)).2 (by linarith only [hq'])).trans h3

set_option maxHeartbeats 5500000 in
/-- On actual contact, the signed finite mass gives the lower cube-root
scale. This uses the true Poisson potential and its harmonic part, not an
approximate quadratic replacing it. -/
theorem R43_actual_contact_cube_scale :
    ∃ C : ℝ, 0≤C ∧ ∀ (a μ q ℓ α D : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0<N → 0<n → 0≤ a → μ=1+Real.exp (-μ) → 0<q → q≤1/12 →
      |(1+q)*a|≤3 → 2*(1+q)≤(N:ℝ)*q →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let r := T*saddleMean a (-q)
      let P := α*(actionP a/8)
      let h := R43_trueDeficit a N t r/R41_referenceDensity a t r
      let B := R41_poissonPotential a ℓ α s t r/R41_referenceDensity a t r
      0≤ P → 0≤ D → |saddleMean a (-q)-ℓ|≤ D*q →
      R43_earlyMillsConst/(T*q^2)≤1/2 → (1/2:ℝ)≤ B/h →
      q*(P*C*Real.log T+s t)≤1/32 →
      1/(32*(P*D^2+1))≤ T*q^3 := by
  obtain ⟨C,hC,HC⟩ := R43_actual_auxiliary_ratio_rates
  refine ⟨C,hC,?_⟩
  intro a μ q ℓ α D N n s hN hn ha hμ hq hq' hscaled hGate hCut hSkew hErr t T r P h B
    hP hD hMean hM hContact hH
  let R := R36_actualPairFullDensity a (n+13) r/R41_referenceDensity a t r
  have hR : |R|≤ C := by
    have H := HC a q n hn hq hq' hscaled hCut hSkew hErr 0 (by norm_num)
    simpa only [pow_zero,one_mul,iteratedDeriv_zero,add_zero] using H
  have hT : 0<T := by unfold T t; positivity
  have hr : r-T*ℓ=T*(saddleMean a (-q)-ℓ) := by unfold r; ring
  have hB' : B=P*T*(saddleMean a (-q)-ℓ)^2+P*(R36_harmonic t-1)*R+s t := by
    have H := (R43_potential_ratio_local_formula a q ℓ α n s ha hq hq' hscaled hCut hSkew hErr).eq_of_nhds
    change R41_poissonPotential a ℓ α s t (r+0)/R41_referenceDensity a t (r+0)=
      P/T*(r-T*ℓ+0)^2+P*(R36_harmonic t-1)*
      (R36_actualPairFullDensity a (n+13) (r+0)/R41_referenceDensity a t (r+0))+s t at H
    simp only [add_zero] at H
    change B=P/T*(r-T*ℓ)^2+P*(R36_harmonic t-1)*R+s t at H
    rw [H,hr]
    field_simp [hT.ne'] <;> ring
  obtain ⟨hh,hFloor⟩ := R43_contact_relative_deficit_mass_floor a μ q N n hN ha hμ hq hq' hscaled hGate
    hCut hSkew hErr hM
  have hM₂ : (saddleMean a (-q)-ℓ)^2≤ (D*q)^2 := by
    rw [← sq_abs (saddleMean a (-q)-ℓ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hMean 2
  obtain ⟨hJ,hJ'⟩ := R41_R36_harmonic_bounds t (by unfold t; omega)
  have hJR : (R36_harmonic t-1)*R≤ Real.log T*C :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hR) hJ).trans
      (mul_le_mul_of_nonneg_right hJ' hC)
  have H₁ := mul_le_mul_of_nonneg_left hM₂ (mul_nonneg hP hT.le)
  have H₂ := mul_le_mul_of_nonneg_left hJR hP
  have hUpper : B≤(P*D^2+1)*(T*q^2)+(P*C*Real.log T+s t) := by
    rw [hB']
    nlinarith only [H₁,H₂,mul_nonneg hT.le (sq_nonneg q)]
  have H := R43_contact_cube_scale_numeric T q B h (1/8) (P*D^2+1) (P*C*Real.log T+s t)
    hq hh (by norm_num) (by positivity) hFloor hContact hUpper (by norm_num; exact hH)
  rw [div_div,show (8:ℝ)*(4*(P*D^2+1))=32*(P*D^2+1) by ring] at H
  exact H

#print axioms R43_contact_relative_deficit_mass_floor
#print axioms R43_actual_contact_cube_scale
end StrongMaximalEndpoint
