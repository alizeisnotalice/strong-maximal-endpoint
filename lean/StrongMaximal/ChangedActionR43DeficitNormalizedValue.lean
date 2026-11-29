import StrongMaximal.ChangedActionR43DeficitSlopePhysical

namespace StrongMaximalEndpoint

theorem R43_contact_q_mass_error (N : ℕ) {q : ℝ}
    (hN : 0<N) (hq : 0<q) (hGate : 2*(1+q)≤(N:ℝ)*q) :
    0≤q*R43_signedLeftMass N q ∧ q*R43_signedLeftMass N q≤1 ∧
    |q*R43_signedLeftMass N q-1|≤q+1/((N:ℝ)*q) := by
  let M := R43_signedLeftMass N q
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast hN
  have hq₁ : 0<1+q := by positivity
  have hM : 0<M := (by positivity : 0<1/(2*q*(1+q))).trans_le (R43_signedLeftMass_floor hN hq hGate)
  have e : q*M=1/(1+q)-1/((N:ℝ)*q) := by
    unfold M
    rw [R43_signedLeftMass_exact N hq]
    field_simp [hq.ne',hN₀.ne',hq₁.ne'] <;> ring
  have h₁ : q*M≤1 := by
    rw [e]
    have H : 1/(1+q)≤(1:ℝ) := (div_le_iff₀ hq₁).2 (by linarith only [hq])
    have H' : 0≤1/((N:ℝ)*q) := by positivity
    linarith only [H,H']
  refine ⟨mul_nonneg hq.le hM.le,h₁,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h₁),e]
  have hh : 1/(1+q)+q≥(1:ℝ) := by
    have E : 1-1/(1+q)=q/(1+q) := by field_simp [hq₁.ne'] <;> ring
    have H : q/(1+q)≤q := (div_le_iff₀ hq₁).2 (by nlinarith only [sq_nonneg q])
    linarith only [E,H]
  linarith only [hh]

set_option maxHeartbeats 3700000 in
theorem R43_actual_deficit_normalized_value (a μ q : ℝ) (N n : ℕ)
    (hN : 0<N) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hGate : 2*(1+q)≤(N:ℝ)*q)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    let h := R43_trueDeficit a N t r/R41_referenceDensity a t r
    |q*h-1|≤R43_earlyMillsConst/(T*q^2)+q+1/((N:ℝ)*q) := by
  intro t T r h
  let M := R43_signedLeftMass N q
  let H := R43_earlyMillsConst/(T*q^2)
  have hm : 0<M := (by positivity : 0<1/(2*q*(1+q))).trans_le (R43_signedLeftMass_floor hN hq hGate)
  obtain ⟨hM,hM',hM''⟩ := R43_contact_q_mass_error N hN hq hGate
  have hH : |h/M-1|≤H := by
    unfold h
    rw [div_div,mul_comm (R41_referenceDensity a t r) M]
    exact R43_earlyMills_physical a μ q n N hN ha hμ hq hq' hscaled hGate hCut hSkew hErr
  have hZ : 0≤H := (abs_nonneg _).trans hH
  have e : q*h-1=(h/M-1)*(q*M)+(q*M-1) := by field_simp [hm.ne'] <;> ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hM]
  have hProd := mul_le_mul hH hM' hM hZ
  exact (add_le_add hProd hM'').trans_eq (by unfold H; ring)

#print axioms R43_contact_q_mass_error
#print axioms R43_actual_deficit_normalized_value
end StrongMaximalEndpoint
