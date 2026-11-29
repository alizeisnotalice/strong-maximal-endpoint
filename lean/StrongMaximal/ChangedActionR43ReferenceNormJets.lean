import StrongMaximal.ChangedActionR43ActualDeficitAllRates

namespace StrongMaximalEndpoint
open scoped ContDiff ENNReal

private theorem R43_reference_norm_numeric (q C d : ℝ) (F : ℕ→ℝ) (j : ℕ)
    (hq : q≠0) (hC : C≠0) (hd : d≠0) :
    (C*∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*q^(j-i)*F i)/(q^j*(C*d)) =
      ∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*(F i/(q^i*d)) := by
  have E (x : ℝ) : C*x/(q^j*(C*d))=x/(q^j*d) := by
    field_simp [hC,hd,pow_ne_zero j hq]
  rw [E,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i≤ j := by have H := Finset.mem_range.mp hi; omega
  have e : q^j=q^i*q^(j-i) := by rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp [hd,pow_ne_zero i hq,pow_ne_zero (j-i) hq] <;> ring

set_option maxHeartbeats 5800000 in
theorem R43_actual_reference_normalized_jets :
    ∃ C : ℝ, 0≤ C ∧ ∀ (a q : ℝ) (n : ℕ),
    0< q → q≤1/12 → |(1+q)*a|≤3 →
    (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
    R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
    let t := n+16
    let T := (t:ℝ)
    let τ := Real.sqrt T
    let r := T*saddleMean a (-q)
    let F := fun u => R41_referenceDensity a t (r+u)
    let W := τ*q
    1≤ W → C/W≤1 →
    0< F 0 ∧ ContDiff ℝ 3 F ∧ ∀ j≤3, |iteratedDeriv j F 0/(q^j*F 0)-1|≤129*(C/W) := by
  let c := halfNormalFloor/28
  let D := 32*(R41_densityConst 1+R41_densityConst 2+R41_densityConst 3)
  let C := D/c
  have hc : 0< c := by unfold c; positivity [halfNormalFloor_pos]
  have hKi (j : ℕ) : 0≤ R41_densityConst j := by unfold R41_densityConst; positivity [Real.pi_pos]
  have hD : 0≤ D := by unfold D; positivity [hKi 1,hKi 2,hKi 3]
  have hC : 0≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro a q n hq hq' hscaled hCut hSkew hErr t T τ r F W hW hSmall
  let g := actualCenteredTiltedDensity a (-q) (n+15)
  let A := (actionMGF a (-q)^t*weightExp (q*r)).toReal
  have hθ : -q<1 := by linarith only [hq]
  have hA : 0< A := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a (-q) hθ).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a (-q) hθ)) (weightExp_ne_top _))
  have hEq : F=fun u => A*Real.exp (q*u)*g u := by
    funext u
    have e := R36_actual_density_shift_signed a (-q) (k:=n+15) (by omega) hθ (-u)
    simpa only [show n+15+1=n+16 by omega,sub_neg_eq_add,neg_neg,neg_mul_neg,A,F,g,r,T,t] using e
  have hT : 0< T := by unfold T t; positivity
  have hτ : 0<τ := Real.sqrt_pos.mpr hT
  have hg₀ : c/τ≤ g 0 := (R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr).2.1
  have hd : 0< g 0 := (by positivity : 0< c/τ).trans_le hg₀
  have eF : F 0=A*g 0 := by rw [hEq]; simp only [mul_zero,Real.exp_zero,mul_one]
  obtain ⟨hG,H⟩ := R43_signed_spatial_density_jets a q n hq.le hq' hscaled
  have hg : ContDiff ℝ 3 g := hG.of_le (by norm_num)
  have hExp : ContDiff ℝ 3 (fun u : ℝ => A*Real.exp (q*u)) := by fun_prop
  have hf : ContDiff ℝ 3 F := by rw [hEq]; exact hExp.mul hg
  let w := fun j : ℕ => iteratedDeriv j g 0/(q^j*g 0)
  have ew : w 0=1 := by unfold w; simp [hd.ne']
  have hh (i : ℕ) (hi₀ : 0< i) (hi : i≤3) : |w i|≤8*(C/W) := by
    have hD' : 32*R41_densityConst i≤ D := by
      interval_cases i <;> unfold D <;> linarith only [hKi 1,hKi 2,hKi 3]
    have h : |iteratedDeriv i g 0|≤ D/τ^(i+1) :=
      (H i (by omega) 0).trans (div_le_div_of_nonneg_right hD' (by positivity))
    have H₀ : |w i|≤ C/W := by
      unfold w C W
      rw [abs_div,abs_of_pos (by positivity : 0< q^i*g 0)]
      refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0< q^i*(c/τ))
        (mul_le_mul_of_nonneg_left hg₀ (by positivity))).trans ?_
      have e : (D/τ^(i+1))/(q^i*(c/τ))=(D/c)/(τ*q)^i := by
        rw [pow_succ τ,mul_pow]
        field_simp [hc.ne',hτ.ne',hq.ne',pow_ne_zero i hτ.ne',pow_ne_zero i hq.ne'] <;> ring
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        simpa only [pow_one] using pow_le_pow_right₀ hW hi₀)
    have H : 0≤ C/W := by positivity
    linarith only [H₀,H]
  refine ⟨by rw [eF]; positivity,hf,?_⟩
  intro j hj
  have he : iteratedDeriv j F 0/(q^j*F 0)=1*∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*w i := by
    rw [show iteratedDeriv j F 0=iteratedDeriv j (fun u => A*Real.exp (q*u)*g u) 0 by rw [hEq],
      R43_exponential_factor_jets q A g hg.contDiffAt j hj,eF,one_mul]
    exact R43_reference_norm_numeric q A (g 0) (fun i => iteratedDeriv i g 0) j hq.ne' hA.ne' hd.ne'
  exact R43_normalized_affine_jet_numeric 1 _ (C/W) w j hj (by positivity) hSmall
    (by simp; positivity) ew hh he

#print axioms R43_actual_reference_normalized_jets
end StrongMaximalEndpoint
