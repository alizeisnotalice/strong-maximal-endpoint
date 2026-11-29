import StrongMaximal.ChangedActionR43ContactSaddlePhase

namespace StrongMaximalEndpoint

private theorem R43_harmonic_jet_transfer (P J C L v q τ x : ℝ) (j : ℕ)
    (hP : 0<P) (hv : (1/4:ℝ)≤v) (hq : 0<q) (hτ : 0<τ)
    (hJ : 0≤J) (hJL : J≤ L) (hC : 0≤C)
    (hx : |τ^j*x|≤C) : |P*J*x/(P*v*q^j)|≤4*C*L/(τ*q)^j := by
  have hv₀ : 0<v := (by norm_num : (0:ℝ)<1/4).trans_le hv
  have hL : 0≤L := hJ.trans hJL
  have hpow := pow_pos (mul_pos hτ hq) j
  have hDen := pow_pos hq j
  have e : P*J*x/(P*v*q^j) = J*(τ^j*x)/(v*(τ*q)^j) := by
    rw [mul_pow]
    field_simp [hP.ne',hv₀.ne',hDen.ne',(pow_pos hτ j).ne'] <;> ring
  rw [e,abs_div,abs_of_pos (mul_pos hv₀ hpow),abs_mul,abs_of_nonneg hJ]
  apply (div_le_iff₀ (mul_pos hv₀ hpow)).2
  have h := mul_le_mul hJL hx (abs_nonneg _) hL
  have h' : 4*C*L/(τ*q)^j*(v*(τ*q)^j)=4*C*L*v := by field_simp [hpow.ne']
  rw [h']
  have H := mul_le_mul_of_nonneg_left hv (show 0≤4*C*L by positivity)
  nlinarith only [h,H]

set_option maxHeartbeats 6400000 in
/-- The actual phase gates follow from explicit decay budgets and the
true auxiliary quotient rates; no derivative bound is assumed on B. -/
theorem R43_actual_phase_rates :
    ∃ C : ℝ, 0≤C ∧ ∀ (a q ℓ α δ e : ℝ) (n : ℕ) (s : ℕ→ℝ),
      0<n → 0≤ a → 0<q → q≤1/12 → |(1+q)*a|≤3 →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      0≤δ → |actionMean a-ℓ|≤δ*q → 0≤ e → e≤1/8 →
      let t := n+16
      let T := (t:ℝ)
      let r := T*saddleMean a (-q)
      let τ := Real.sqrt (n:ℝ)
      let P := α*(actionP a/8)
      let v := tiltedVariance a (-q)
      let K := T*v*q^2
      let B := fun x => R41_poissonPotential a ℓ α s t (r+x)/R41_referenceDensity a t (r+x)
      0<P → 4*(86*q+δ)≤ e →
      16*(P*C*Real.log T+ |s t|)/(P*T*q^2)≤ e →
      4*C*Real.log T/(τ*q)≤ e →
      8/(T*q^2)+4*C*Real.log T/(τ*q)^2≤ e →
      4*C*Real.log T/(τ*q)^3≤ e →
      (P*T*v^2*q^2)/2≤B 0 ∧
      |K*deriv B 0/(q*B 0)+2|≤12*e ∧
      |K*iteratedDeriv 2 B 0/(q^2*B 0)|≤2*e ∧
      |K*iteratedDeriv 3 B 0/(q^3*B 0)|≤2*e := by
  obtain ⟨C,hC,HC⟩ := R43_actual_auxiliary_ratio_rates
  refine ⟨C,hC,?_⟩
  intro a q ℓ α δ e n s hn ha hq hq' hscaled hCut hSkew hErr hδ hℓ he he'
    t T r τ P v K B hP hGeo hVal h₁ h₂ h₃
  let R := fun x => R36_actualPairFullDensity a (n+13) (r+x)/R41_referenceDensity a t (r+x)
  let J := R36_harmonic t-1
  let L := P*J
  have hv : (1/4:ℝ)≤v := R43_negative_saddle_variance_floor a q hq.le hq'
  have hv₀ : 0<v := (by norm_num : (0:ℝ)<1/4).trans_le hv
  have hT : 0<T := by unfold T t; positivity
  have hK : 0<K := by unfold K; positivity
  have hτ : 0<τ := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hLog : 0≤Real.log T := Real.log_nonneg (by unfold T t; exact_mod_cast (show 1≤n+16 by omega))
  obtain ⟨hJ,hJ'⟩ := R41_R36_harmonic_bounds t (by unfold t; omega)
  have hL : 0≤L := mul_nonneg hP.le hJ
  have hR (j : ℕ) (hj : j≤3) : |τ^j*iteratedDeriv j R 0|≤C := HC a q n hn hq hq' hscaled hCut hSkew hErr j hj
  have hra : |(r-T*ℓ)/(T*v*q)+1|≤ e := by
    have hA : |a|≤3 := by
      rw [abs_of_nonneg ha]
      rw [abs_of_nonneg (by positivity : 0≤(1+q)*a)] at hscaled
      nlinarith only [hscaled,mul_nonneg hq.le ha]
    have E : (r-T*ℓ)/(T*v*q)=(saddleMean a (-q)-ℓ)/(v*q) := by
      unfold r; field_simp [hT.ne',hv₀.ne',hq.ne'] <;> ring
    rw [E]
    exact (R43_contact_phase_geometry a q ℓ δ hA hq hq' hδ hℓ).trans hGeo
  have hr0 : |R 0|≤C := by simpa only [pow_zero,one_mul,iteratedDeriv_zero] using hR 0 (by decide)
  have hVL : |(L*R 0+s t)/(P*T*v^2*q^2)|≤ e := by
    rw [abs_div,abs_of_pos (by positivity : 0<P*T*v^2*q^2)]
    have hp : |L*R 0+s t|≤P*C*Real.log T+ |s t| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul,abs_of_nonneg hL]
      have H := mul_le_mul (mul_le_mul_of_nonneg_left hJ' hP.le) hr0 (abs_nonneg _) (mul_nonneg hP.le hLog)
      exact H.trans_eq (by ring)
    have hD : P*T*q^2/16≤P*T*v^2*q^2 := by
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hv 2
      have H' := mul_le_mul_of_nonneg_left H (show 0≤P*T*q^2 by positivity)
      nlinarith only [H']
    refine (div_le_div_of_nonneg_right hp (by positivity)).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<P*T*q^2/16) hD).trans ?_
    convert hVal using 1
    field_simp [hP.ne',hT.ne',hq.ne'] <;> ring
  have hrj (j : ℕ) (hj : j≤3) : |L*iteratedDeriv j R 0/(P*v*q^j)|≤4*C*Real.log T/(τ*q)^j :=
    R43_harmonic_jet_transfer P J C (Real.log T) v q τ (iteratedDeriv j R 0) j
      hP hv hq hτ hJ hJ' hC (hR j hj)
  have hr1 : |L*deriv R 0/(P*v*q)|≤ e := by
    have H := hrj 1 (by decide)
    simp only [iteratedDeriv_one,pow_one] at H
    exact H.trans h₁
  have hr2 : |2/K+L*iteratedDeriv 2 R 0/(P*v*q^2)|≤ e := by
    have H : 2/K≤8/(T*q^2) := by
      unfold K
      have hD : T*q^2/4≤T*v*q^2 := by
        have H := mul_le_mul_of_nonneg_left hv (show 0≤T*q^2 by positivity)
        nlinarith only [H]
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0<T*q^2/4) hD).trans_eq ?_
      field_simp [hT.ne',hq.ne'] <;> ring
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0≤2/K)]
    exact (add_le_add H (hrj 2 (by decide))).trans h₂
  have hr3 := (hrj 3 (by decide)).trans h₃
  exact R43_true_phase_normalize a q ℓ α v e n s hn ha hq hq' hscaled hCut hSkew hErr hv₀ he he'
    hP hra hVL hr1 hr2 hr3

#print axioms R43_actual_phase_rates
end StrongMaximalEndpoint
