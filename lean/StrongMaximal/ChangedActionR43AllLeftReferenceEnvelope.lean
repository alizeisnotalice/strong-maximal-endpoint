import StrongMaximal.ChangedActionR43ActualAdjacentWindow

namespace StrongMaximalEndpoint
open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 4200000 in
/-- The common signed-tilt physical factors for consecutive layers differ
by a uniformly bounded scalar. This does not use a spatial restriction. -/
theorem R43_all_left_predecessor_factor (a q : ℝ) (t : ℕ)
    (ha : 0≤a) (ha' : a≤3) (hq : 0<q) (hq' : q≤1/12) :
    let y := saddleMean a (-q)
    let A := (actionMGF a (-q)^t*weightExp (q*(t:ℝ)*y)).toReal
    let A' := (actionMGF a (-q)^(t+1)*weightExp (q*((t+1:ℕ):ℝ)*y)).toReal
    0<A ∧ 0<A' ∧ A≤2*A' := by
  intro y A A'
  have hθ : -q<1 := by linarith only [hq]
  have hθ' : |-q|≤1/12 := by simpa only [abs_neg,abs_of_pos hq] using hq'
  have hg := R36_signed_mgf_half a (-q) ha ha' hθ'
  have hy : 0<y := R41_saddleMean_positive a (-q) ha hθ
  have exp0 : 1≤Real.exp (q*y) := Real.one_le_exp_iff.mpr (mul_nonneg hq.le hy.le)
  have hAP : 0<A := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a (-q) hθ).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a (-q) hθ)) (weightExp_ne_top _))
  have hAP' : 0<A' := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a (-q) hθ).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a (-q) hθ)) (weightExp_ne_top _))
  have hTilt : q*((t+1:ℕ):ℝ)*y=q*(t:ℝ)*y+q*y := by push_cast; ring
  have e : A'=A*((actionMGF a (-q)).toReal*Real.exp (q*y)) := by
    unfold A A'
    rw [hTilt, pow_succ, ← weightExp_mul]
    simp only [ENNReal.toReal_mul]
    have he : (weightExp (q*y)).toReal=Real.exp (q*y) := by
      unfold weightExp
      exact ENNReal.toReal_ofReal (Real.exp_nonneg _)
    rw [he]
    ring
  have hm : (1/2:ℝ)≤(actionMGF a (-q)).toReal*Real.exp (q*y) := by
    have H := mul_le_mul hg exp0 (by norm_num : (0:ℝ)≤1) ENNReal.toReal_nonneg
    simpa only [mul_one] using H
  have HH := mul_le_mul_of_nonneg_left hm hAP.le
  rw [← e] at HH
  exact ⟨hAP,hAP',by linarith only [HH]⟩

set_option maxHeartbeats 7500000 in
/-- True reference density at every left predecessor, normalized by the
actual current reference density at its negative saddle. -/
theorem R43_all_left_predecessor_reference_envelope (a μ q z : ℝ) (N n : ℕ)
    (ha : 0≤a) (hμ : μ=1+Real.exp (-μ)) (hN : 0<N) (hq : 0<q) (hq' : q≤1/12)
    (hGate : 1≤(N:ℝ)*q)
    (hscaled : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let y := saddleMean a (-q)
    let R := ((t+1:ℕ):ℝ)*y
    let f := R41_referenceDensity a (t+1) R
    let A := (actionMGF a (-q)^t*weightExp (q*(t:ℝ)*y)).toReal
    let τ := Real.sqrt (t:ℝ)
    let c := halfNormalFloor/56
    0<f ∧ (∀ J k : ℝ, 0≤k → |J|≤k/τ →
      |A*Real.exp (-q*z+q*y)*J|≤ (2*k/c)*f*Real.exp (-q*z+q*y)) ∧
      |R41_referenceDensity a t (R-z)|≤
        (64*R41_densityConst 0/(halfNormalFloor/56))*f*Real.exp (-q*z+q*y) ∧
      |R43_trueDeficit a N t (R-z)|≤
        (128*R41_densityConst 0/(halfNormalFloor/56))*f*Real.exp (-q*z+q*y)/q := by
  intro t y R f A τ c
  let T := (t:ℝ)
  let τ' := Real.sqrt ((t+1:ℕ):ℝ)
  let r := T*y
  let x := y-z
  let g := actualCenteredTiltedDensity a (-q) (n+15)
  let G := actualCenteredTiltedDensity a (-q) (n+16)
  let A' := (actionMGF a (-q)^(t+1)*weightExp (q*((t+1:ℕ):ℝ)*y)).toReal
  have ha' : a≤3 := by
    rw [abs_of_nonneg (by positivity : 0≤(1+q)*a)] at hscaled
    nlinarith only [hscaled,mul_nonneg hq.le ha]
  obtain ⟨hA,hA',hratio⟩ := R43_all_left_predecessor_factor a q t ha ha' hq hq'
  have hA₀ : 0<A := hA
  have hA'₀ : 0<A' := hA'
  have hAr : A≤2*A' := hratio
  have hT : 1≤T := by unfold T t; exact_mod_cast (show 1≤n+16 by omega)
  have hτ : 0<τ := by unfold τ t; positivity
  have hτ' : 0<τ' := by unfold τ' t; positivity
  have hc : 0<c := by unfold c; positivity [halfNormalFloor_pos]
  have eT : n+1+16=t+1 := by unfold t; omega
  have hle : T≤((t+1:ℕ):ℝ) := by unfold T; exact_mod_cast (show t≤t+1 by omega)
  have hBig : τ'≤2*τ := by
    unfold τ' τ
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity : 0≤T)]
    have e : ((t+1:ℕ):ℝ)=T+1 := by unfold T; push_cast; rfl
    rw [e]
    nlinarith only [hT]
  have hCut' : (16:ℝ)^6≤((n+1+16:ℕ):ℝ) := by rw [eT]; exact hCut.trans hle
  have hSkew' : (43:ℝ)^2≤((n+1+16:ℕ):ℝ) := by rw [eT]; exact hSkew.trans hle
  have hErr' : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+1+16:ℕ):ℝ) := by
    rw [eT]
    exact hErr.trans (mul_le_mul_of_nonneg_left hle (by positivity [Real.pi_pos,halfNormalFloor_pos]))
  have hgL : c/τ≤G 0 := by
    have H := (R43_signed_centered_bounds a q (n+1) hq hq' hscaled hCut' hSkew' hErr').2.1
    simp only [show n+1+15=n+16 by omega,eT] at H
    change halfNormalFloor/28/τ'≤ G 0 at H
    refine (le_of_eq (show c/τ=halfNormalFloor/28/(2*τ) by unfold c; ring)).trans ?_
    exact (div_le_div_of_nonneg_left (by positivity [halfNormalFloor_pos]) hτ' hBig).trans H
  have hgU : |g x|≤32*R41_densityConst 0/τ := by
    have H := (R43_signed_spatial_density_jets a q n hq.le hq' hscaled).2 0 (by decide) x
    simpa only [iteratedDeriv_zero,zero_add,pow_one] using H
  have hR : r+x=R-z := by unfold r x R T; push_cast; ring
  obtain ⟨ef,eDef⟩ := R43_fixed_left_tilt_displacement a μ q x ha hμ hq (k:=n+15) hN (by omega)
  change R41_referenceDensity a t (r+x)=
    (actionMGF a (-q)^t*weightExp (q*r)).toReal*Real.exp (q*x)*g x at ef
  have eA : (actionMGF a (-q)^t*weightExp (q*r)).toReal=A := by
    unfold A r
    rw [mul_assoc]
  rw [eA,hR] at ef
  have eF := (R43_fixed_left_tilt_displacement a μ q 0 ha hμ hq (k:=n+16) hN (by omega)).1
  change R41_referenceDensity a (t+1) (R+0)=
    (actionMGF a (-q)^(t+1)*weightExp (q*R)).toReal*Real.exp (q*0)*G 0 at eF
  have eA' : (actionMGF a (-q)^(t+1)*weightExp (q*R)).toReal=A' := by
    unfold A' R
    rw [mul_assoc]
  rw [add_zero,eA',mul_zero,Real.exp_zero,mul_one] at eF
  have hF : f=A'*G 0 := eF
  have hF₀ : 0<f := by rw [hF]; exact mul_pos hA'₀ ((by positivity : 0<c/τ).trans_le hgL)
  have hF₁ : A'*(c/τ)≤f := by rw [hF]; exact mul_le_mul_of_nonneg_left hgL hA'₀.le
  have hC : 0≤R41_densityConst 0 := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hx : q*x= -q*z+q*y := by unfold x; ring
  have main (J k : ℝ) (hk : 0≤k) (hJ : |J|≤k/τ) :
      |A*Real.exp (q*x)*J|≤(2*k/c)*f*Real.exp (q*x) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤A*Real.exp (q*x))]
    calc
      _ ≤ (2*A'*Real.exp (q*x))*(k/τ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hAr (Real.exp_nonneg _)) hJ (abs_nonneg _) (by positivity)
      _ = (2*k/c)*(A'*(c/τ))*Real.exp (q*x) := by
        field_simp [hc.ne',hτ.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF₁ (by positivity)) (Real.exp_nonneg _)
  refine ⟨hF₀,?_,?_,?_⟩
  · intro J k hk hJ
    rw [← hx]
    exact main J k hk hJ
  · rw [ef,← hx]
    exact (main (g x) (32*R41_densityConst 0) (by positivity) hgU).trans_eq (by ring)
  · let J := ∫ u : ℝ in Ioi 0,R43_signedLeftWeight N q u*g (x-u)
    change R43_trueDeficit a N t (r+x)=
      ((actionMGF a (-q)^t*weightExp (q*r)).toReal*Real.exp (q*x))*J at eDef
    rw [eA,hR] at eDef
    have hg' := (R43_signed_spatial_density_jets a q n hq.le hq' hscaled)
    have hJ := (R43_signed_affine_integral_bound N q (32*R41_densityConst 0/τ) 0 hq
      (by positivity) le_rfl (fun u => g (x-u)) (hg'.1.continuous.comp (by fun_prop))
      (fun u _ => by
        simpa only [iteratedDeriv_zero,zero_add,pow_one,zero_mul,add_zero] using
          hg'.2 0 (by decide) (x-u))).2
    change |J|≤_ at hJ
    have hN₀ : 0<(N:ℝ) := by exact_mod_cast hN
    have hqN : 1/((N:ℝ)*q^2)≤1/q := by
      apply (div_le_div_iff₀ (by positivity) hq).2
      have H := mul_le_mul_of_nonneg_right hGate hq.le
      nlinarith only [H]
    have hRes : |J|≤(64*R41_densityConst 0/q)/τ := by
      simp only [zero_mul,add_zero] at hJ
      refine hJ.trans ((mul_le_mul_of_nonneg_left (add_le_add (le_refl (1/q)) hqN)
        (show 0≤32*R41_densityConst 0/τ by positivity)).trans_eq (by ring))
    rw [eDef,← hx]
    exact (main J (64*R41_densityConst 0/q) (by positivity) hRes).trans_eq (by ring)

#print axioms R43_all_left_predecessor_factor
#print axioms R43_all_left_predecessor_reference_envelope
end StrongMaximalEndpoint
