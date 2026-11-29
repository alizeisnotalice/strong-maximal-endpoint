import StrongMaximal.ChangedActionR43AuxCommonScale

namespace StrongMaximalEndpoint
open scoped ContDiff

private theorem R43_shrink_aux_scale (d D x C : ℝ) (j : ℕ)
    (hd : 0≤ d) (h : d≤ D) (hx : |D^j*x|≤ C) : |d^j*x|≤ C := by
  rw [abs_mul,abs_of_nonneg (pow_nonneg hd _)]
  rw [abs_mul,abs_of_nonneg (pow_nonneg (hd.trans h) _)] at hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd h j) (abs_nonneg _)).trans hx

set_option maxHeartbeats 5800000 in
theorem R43_actual_auxiliary_ratio_rates :
    ∃ C : ℝ, 0≤ C ∧ ∀ (a q : ℝ) (n : ℕ), 0<n → 0<q → q≤1/12 →
      |(1+q)*a|≤3 → (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let r := (t:ℝ)*saddleMean a (-q)
      let τ := Real.sqrt (n:ℝ)
      let R := fun x => R36_actualPairFullDensity a (n+13) (r+x)/R41_referenceDensity a t (r+x)
      ∀ j≤3, |τ^j*iteratedDeriv j R 0|≤ C := by
  obtain ⟨A,hA,HA⟩ := R43_signed_aux_common_scale
  let c := halfNormalFloor/28/5
  let D := 10*A+32*(R41_densityConst 0+R41_densityConst 1+R41_densityConst 2+R41_densityConst 3)
  let D₀ := D/c
  let D₁ := D*(1+D₀)/c
  let D₂ := D*(1+D₀+2*D₁)/c
  let D₃ := D*(1+D₀+3*D₁+3*D₂)/c
  have hc : 0<c := by unfold c; positivity [halfNormalFloor_pos]
  have hDc (j : ℕ) : 0≤ R41_densityConst j := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hD : 0≤ D := by unfold D; positivity [hDc 0,hDc 1,hDc 2,hDc 3]
  have hD₀ : 0≤ D₀ := by unfold D₀; positivity
  have hD₁ : 0≤ D₁ := by unfold D₁; positivity
  have hD₂ : 0≤ D₂ := by unfold D₂; positivity
  have hD₃ : 0≤ D₃ := by unfold D₃; positivity
  refine ⟨D₀+D₁+D₂+D₃,by positivity,?_⟩
  intro a q n hn hq hq' ha hCut hSkew hErr t r τ R
  let θ := -q
  let s := 1-θ
  let p := tiltedActionP a θ
  let g := actualCenteredTiltedDensity a θ (n+15)
  let f₁ := R41_auxPhysicalDensity a θ (n+17) (n+16) t 0
  let f₂ := R41_auxPhysicalDensity a θ (n+15) (n+14) t a
  let P := s⁻¹^2
  let Q := a^2*p*(1-p)
  let F := fun u => P*f₁ u+Q*f₂ u
  have hθ : θ<1 := by unfold θ; linarith only [hq]
  have hθ₀ : -1≤θ := by unfold θ; linarith only [hq']
  have ha' : |(1-θ)*a|≤3 := by unfold θ; rwa [sub_neg_eq_add]
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast hn
  have hn₁ : 1≤(n:ℝ) := by exact_mod_cast hn
  have hτ : 0<τ := Real.sqrt_pos.mpr hn₀
  let σ := Real.sqrt (t:ℝ)
  have hσ : 0<σ := by unfold σ t; positivity
  have hτ₂ : τ^2=(n:ℝ) := Real.sq_sqrt hn₀.le
  have hστ : σ≤5*τ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,hτ₂]
    unfold t
    push_cast
    nlinarith only [hn₁]
  have hd : c≤τ*g 0 := by
    have hd := (R43_signed_centered_bounds a q n hq hq' ha hCut hSkew hErr).2.1
    change halfNormalFloor/28/σ≤ g 0 at hd
    have h : halfNormalFloor/28/(5*τ)≤ g 0 :=
      (div_le_div_of_nonneg_left (by positivity [halfNormalFloor_pos]) hσ hστ).trans hd
    have H := (div_le_iff₀ (by positivity : 0<5*τ)).1 h
    unfold c
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<5)).2
    linarith only [H]
  have hC₁ : ContDiff ℝ 3 f₁ := by
    have h := R43_signed_aux_first_three a θ 0 (n+2) t ha' hθ (by omega)
    simpa only [show n+2+15=n+17 by omega,show n+2+14=n+16 by omega] using h
  have hC₂ : ContDiff ℝ 3 f₂ := R43_signed_aux_first_three a θ a n t ha' hθ hn
  have hF : ContDiff ℝ 3 F := (contDiff_const.mul hC₁).add (contDiff_const.mul hC₂)
  obtain ⟨hg,hJ⟩ := R43_signed_spatial_density_jets a q n hq.le hq' ha
  have hg' : ContDiff ℝ 3 g := hg.of_le (by norm_num)
  have hP : 0≤ P := sq_nonneg _
  have hp₀ : 0≤ p := tiltedActionP_nonneg a θ
  have hp₁ : p≤1 := tiltedActionP_le_one a θ
  have hQ : 0≤ Q := by unfold Q; positivity [sub_nonneg.mpr hp₁]
  have hP' : P≤1 := by
    have hs : 1≤ s := by unfold s θ; linarith only [hq]
    have e : s⁻¹≤1 := by simpa only [one_div,inv_one] using one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num) hs
    exact (pow_le_pow_left₀ (by positivity) e 2).trans_eq (by norm_num)
  have hQ' : Q≤9 := by
    have ea : |a|≤3 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤1+q)] at ha
      exact (by nlinarith only [ha, mul_nonneg hq.le (abs_nonneg a)])
    have hA' : a^2≤9 := by nlinarith only [sq_abs a, (abs_le.mp ea).2, mul_nonneg (abs_nonneg a) (sub_nonneg.mpr ea)]
    have hq₁ : p*(1-p)≤1 := by nlinarith only [hp₁,sq_nonneg p]
    calc
      Q = a^2*(p*(1-p)) := by unfold Q; ring
      _ ≤ 9*1 := mul_le_mul hA' hq₁ (mul_nonneg hp₀ (sub_nonneg.mpr hp₁)) (by norm_num)
      _ = 9 := by ring
  have hFj (j : ℕ) (hj : j≤3) : |τ^(j+1)*iteratedDeriv j F 0|≤ D := by
    have hτ' : τ≤ Real.sqrt ((n+2:ℕ):ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show n≤ n+2 by omega))
    have h₁ := HA a θ 0 0 (n+2) t ha' hθ₀ hθ (by omega) j hj
    simp only [show n+2+15=n+17 by omega,show n+2+14=n+16 by omega] at h₁
    have hf₁ : |τ^(j+1)*iteratedDeriv j f₁ 0|≤ A :=
      R43_shrink_aux_scale _ _ _ _ _ hτ.le hτ' h₁
    have hf₂ : |τ^(j+1)*iteratedDeriv j f₂ 0|≤ A := HA a θ a 0 n t ha' hθ₀ hθ hn j hj
    have h' : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
    have h₁' : ContDiffAt ℝ j (fun x => P*f₁ x) 0 := (contDiffAt_const.mul hC₁.contDiffAt).of_le h'
    have h₂' : ContDiffAt ℝ j (fun x => Q*f₂ x) 0 := (contDiffAt_const.mul hC₂.contDiffAt).of_le h'
    have eq : iteratedDeriv j F 0=P*iteratedDeriv j f₁ 0+Q*iteratedDeriv j f₂ 0 := by
      change iteratedDeriv j ((fun x => P*f₁ x)+(fun x => Q*f₂ x)) 0=_
      rw [iteratedDeriv_add h₁' h₂']
      exact congrArg₂ (·+·) (iteratedDeriv_const_mul_field P f₁) (iteratedDeriv_const_mul_field Q f₂)
    rw [eq,show ∀ u v : ℝ, τ^(j+1)*(P*u+Q*v)=P*(τ^(j+1)*u)+Q*(τ^(j+1)*v) by intros; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul P,abs_mul Q,abs_of_nonneg hP,abs_of_nonneg hQ]
    have H₁ := mul_le_mul hP' hf₁ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    have H₂ := mul_le_mul hQ' hf₂ (abs_nonneg _) (by norm_num : (0:ℝ)≤9)
    unfold D
    linarith only [H₁,H₂,hDc 0,hDc 1,hDc 2,hDc 3]
  have hGj (j : ℕ) (hj : j≤3) : |τ^(j+1)*iteratedDeriv j g 0|≤ D := by
    have hτ' : τ≤σ := Real.sqrt_le_sqrt (by unfold t; exact_mod_cast (show n≤ n+16 by omega))
    have hg := hJ j (by omega) 0
    change |iteratedDeriv j g 0|≤32*R41_densityConst j/σ^(j+1) at hg
    have hσ' : |σ^(j+1)*iteratedDeriv j g 0|≤32*R41_densityConst j := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hσ.le _),mul_comm]
      exact (le_div_iff₀ (pow_pos hσ _)).1 hg
    have H := R43_shrink_aux_scale _ _ _ _ _ hτ.le hτ' hσ'
    refine H.trans ?_
    unfold D
    interval_cases j <;> linarith only [hA,hDc 0,hDc 1,hDc 2,hDc 3]
  have e : R=F/g := R43_actual_aux_ratio_fixed_tilt a q n hq
  rw [e]
  obtain ⟨H₀,H₁,H₂,H₃⟩ := R43_spatial_ratio_four_rates F g τ c D hτ hc hD hF hg' hd hFj hGj
  intro j hj
  interval_cases j
  · rw [iteratedDeriv_zero,pow_zero,one_mul]
    exact H₀.trans (by linarith only [hD₁,hD₂,hD₃])
  · rw [iteratedDeriv_one,pow_one]
    exact H₁.trans (by linarith only [hD₀,hD₂,hD₃])
  · exact H₂.trans (by linarith only [hD₀,hD₁,hD₃])
  · exact H₃.trans (by linarith only [hD₀,hD₁,hD₂])

#print axioms R43_actual_auxiliary_ratio_rates
end StrongMaximalEndpoint
