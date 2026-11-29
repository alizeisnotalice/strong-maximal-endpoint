import StrongMaximal.ChangedActionR43AdjacentAuxShift

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter
open scoped ENNReal

theorem R43_adjacent_relative_quotient_numeric (J J' g g' u v : ℝ)
    (hJ : 0< J) (hg : 0< g) (hU : |J'/J-1|≤ u)
    (hV : |g'/g-1|≤ v) (hv : v≤1/2) :
    0< g' ∧ |(J'/g')/(J/g)-1|≤2*(u+v) := by
  let A := J'/J
  let B := g'/g
  have hB : (1/2:ℝ)≤ B := by
    have H := (abs_le.mp hV).1
    change -v≤ B-1 at H
    linarith only [H,hv]
  have hp : 0< B := (by norm_num : (0:ℝ)<1/2).trans_le hB
  have hg' : 0< g' := by
    have h := (lt_div_iff₀ hg).1 hp
    linarith only [h]
  have hE : (J'/g')/(J/g)-1=((A-1)-(B-1))/B := by
    unfold A B
    field_simp [hJ.ne',hg.ne',hg'.ne'] <;> ring
  refine ⟨hg',?_⟩
  rw [hE,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  have H := (abs_sub _ _).trans (add_le_add hU hV)
  have hUV : 0≤ u+v := add_nonneg ((abs_nonneg _).trans hU) ((abs_nonneg _).trans hV)
  have h := mul_le_mul_of_nonneg_left hB (show 0≤2*(u+v) by positivity)
  exact H.trans (by linarith only [h])

set_option maxHeartbeats 4100000 in
/-- Fixed-tilt expression for h=A/f at a spatial displacement on a single
layer. The nonzero common physical factor cancels exactly. -/
theorem R43_fixed_tilt_deficit_ratio (a μ q x : ℝ) (N n : ℕ)
    (ha : 0≤ a) (hμ : μ=1+Real.exp (-μ)) (hq : 0< q) (hN : 0< N) :
    let t := n+16
    let r := (t:ℝ)*saddleMean a (-q)
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    let W := R43_signedLeftWeight N q
    R43_trueDeficit a N t (r+x)/R41_referenceDensity a t (r+x)=
      (∫ u : ℝ in Ioi 0,W u*g (x-u))/g x := by
  intro t r g W
  have hθ : -q<1 := by linarith only [hq]
  let A := (actionMGF a (-q)^t*weightExp (q*r)).toReal
  have hA : 0< A := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a (-q) hθ).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a (-q) hθ)) (weightExp_ne_top _))
  obtain ⟨hf,hDef⟩ := R43_fixed_left_tilt_displacement a μ q x ha hμ hq (k:=n+15) hN (by omega)
  change R41_referenceDensity a t (r+x)=A*Real.exp (q*x)*g x at hf
  change R43_trueDeficit a N t (r+x)=(A*Real.exp (q*x))*(∫ u : ℝ in Ioi 0,W u*g (x-u)) at hDef
  rw [hf,hDef,mul_div_mul_left _ _ (mul_pos hA (Real.exp_pos _)).ne']

set_option maxHeartbeats 7200000 in
theorem R43_actual_adjacent_deficit_ratio_rates :
    ∃ C : ℝ, 0≤ C ∧ ∀ (a μ q x : ℝ) (N n : ℕ),
      0< N → 0≤ a → μ=1+Real.exp (-μ) → 0< q → q≤1/12 → |(1+q)*a|≤3 →
      2*(1+q)≤(N:ℝ)*q →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let T' := ((t+1:ℕ):ℝ)
      let τ := Real.sqrt T
      let y := saddleMean a (-q)
      let r := T*y
      let R := T'*y
      let c := halfNormalFloor/56
      let h := R43_trueDeficit a N (t+1) R/R41_referenceDensity a (t+1) R
      let h' := R43_trueDeficit a N t (r+x)/R41_referenceDensity a t (r+x)
      let D := (C/τ^3)*(|x|+11)+((C/τ^3)/2)*(x^2+10)
      let E := (C/τ^3)*(|x|+11)
      let v := D*τ/c
      let u := (D*(1/q+1/((N:ℝ)*q^2))+E*(1/q^2+2/((N:ℝ)*q^3)))*8*τ*q/c
      R43_earlyMillsConst/(T'*q^2)≤1/2 → v≤1/2 →
      0<R41_referenceDensity a t (r+x) ∧ 0<R41_referenceDensity a (t+1) R ∧
      (1/8:ℝ)/q≤ h ∧ |h'/h-1|≤2*(u+v) := by
  obtain ⟨C,hC,HC⟩ := R43_actual_adjacent_signed_numerator
  refine ⟨C,hC,?_⟩
  intro a μ q x N n hN ha hμ hq hq' hscaled hGate hCut hSkew hErr t T T' τ y r R c h h' D E v u hM hv
  let g := actualCenteredTiltedDensity a (-q) (n+15)
  let G := actualCenteredTiltedDensity a (-q) (n+16)
  let W := R43_signedLeftWeight N q
  let J := ∫ w : ℝ in Ioi 0,W w*G (-w)
  let J' := ∫ w : ℝ in Ioi 0,W w*g (x-w)
  let τ' := Real.sqrt T'
  have hT : 1≤ T := by unfold T t; exact_mod_cast (show 1≤ n+16 by omega)
  have hτ : 0<τ := by unfold τ; positivity
  have hτ' : 0<τ' := by unfold τ' T' t; positivity
  have hc : 0< c := by unfold c; positivity [halfNormalFloor_pos]
  have eT : n+1+16=t+1 := by unfold t; omega
  have hle : T≤ T' := by unfold T T'; exact_mod_cast (show t≤ t+1 by omega)
  have hBig : τ'≤2*τ := by
    unfold τ' τ
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity : 0≤ T)]
    have e : T'=T+1 := by unfold T' T; push_cast; rfl
    rw [e]
    nlinarith only [hT]
  have hCut' : (16:ℝ)^6≤((n+1+16:ℕ):ℝ) := by rw [eT]; exact hCut.trans hle
  have hSkew' : (43:ℝ)^2≤((n+1+16:ℕ):ℝ) := by rw [eT]; exact hSkew.trans hle
  have hErr' : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+1+16:ℕ):ℝ) := by
    rw [eT]
    exact hErr.trans (mul_le_mul_of_nonneg_left hle (by positivity [Real.pi_pos,halfNormalFloor_pos]))
  have hg : c/τ≤ G 0 := by
    have H := (R43_signed_centered_bounds a q (n+1) hq hq' hscaled hCut' hSkew' hErr').2.1
    simp only [show n+1+15=n+16 by omega,eT] at H
    change halfNormalFloor/28/τ'≤ G 0 at H
    refine LE.le.trans ?_ H
    have H' := div_le_div_of_nonneg_left (by positivity [halfNormalFloor_pos] : 0≤ halfNormalFloor/28)
      hτ' hBig
    exact (show c/τ=halfNormalFloor/28/(2*τ) by unfold c; ring).le.trans H'
  have hg₀ : 0< G 0 := (by positivity : 0< c/τ).trans_le hg
  have hrat := R43_fixed_tilt_deficit_ratio a μ q 0 N (n+1) ha hμ hq hN
  simp only [eT,show n+1+15=n+16 by omega,add_zero,zero_sub] at hrat
  change h=J/G 0 at hrat
  have hrat' : h'=J'/g x := R43_fixed_tilt_deficit_ratio a μ q x N n ha hμ hq hN
  have H := R43_contact_relative_deficit_mass_floor a μ q N (n+1) hN ha hμ hq hq' hscaled hGate
    hCut' hSkew' hErr' (by simpa only [eT] using hM)
  have H₀ : (1/8:ℝ)≤ q*h := by simpa only [eT] using H.2
  have hh : (1/8:ℝ)/q≤ h := (div_le_iff₀ hq).2 (by rw [mul_comm]; exact H₀)
  have hJ : (c/τ)*((1/8:ℝ)/q)≤ J := by
    rw [hrat] at hh
    have H := mul_le_mul hg hh (by positivity) hg₀.le
    refine H.trans_eq ?_
    field_simp [hg₀.ne'] <;> ring
  have hJ₀ : 0< J := (by positivity : 0<(c/τ)*((1/8:ℝ)/q)).trans_le hJ
  obtain ⟨hgDiff,hJDiff⟩ := HC a q x N n hq hq' hscaled hCut hSkew hErr
  have hu : |J'/J-1|≤ u := by
    have eq : J'/J-1=(J'-J)/J := by rw [sub_div,div_self hJ₀.ne']
    rw [eq,abs_div,abs_of_pos hJ₀]
    refine (div_le_div_of_nonneg_right hJDiff hJ₀.le).trans ?_
    have hD₀ : 0≤ D*(1/q+1/((N:ℝ)*q^2))+E*(1/q^2+2/((N:ℝ)*q^3)) := (abs_nonneg _).trans hJDiff
    refine (div_le_div_of_nonneg_left hD₀ (by positivity) hJ).trans_eq ?_
    unfold u
    field_simp [hc.ne',hτ.ne',hq.ne'] <;> ring
  have hgDiff' : |g x-G 0|≤D := hgDiff
  have hv' : |g x/G 0-1|≤ v := by
    have eq : g x/G 0-1=(g x-G 0)/G 0 := by rw [sub_div,div_self hg₀.ne']
    rw [eq,abs_div,abs_of_pos hg₀]
    refine (div_le_div_of_nonneg_right hgDiff' hg₀.le).trans ?_
    refine (div_le_div_of_nonneg_left ((abs_nonneg _).trans hgDiff') (by positivity) hg).trans_eq ?_
    unfold v
    field_simp [hc.ne',hτ.ne'] <;> ring
  obtain ⟨hg',hquot⟩ := R43_adjacent_relative_quotient_numeric J J' (G 0) (g x) u v hJ₀ hg₀ hu hv' hv
  have hθ : -q<1 := by linarith only [hq]
  have hFactor (k : ℕ) (b : ℝ) : 0<(actionMGF a (-q)^k*weightExp b).toReal :=
    ENNReal.toReal_pos
      (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a (-q) hθ).ne') (weightExp_pos _).ne')
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a (-q) hθ)) (weightExp_ne_top _))
  have hf := (R43_fixed_left_tilt_displacement a μ q x ha hμ hq (k:=n+15) hN (by omega)).1
  change R41_referenceDensity a t (r+x)=
    (actionMGF a (-q)^t*weightExp (q*r)).toReal*Real.exp (q*x)*g x at hf
  have hF := (R43_fixed_left_tilt_displacement a μ q 0 ha hμ hq (k:=n+16) hN (by omega)).1
  change R41_referenceDensity a (t+1) (R+0)=
    (actionMGF a (-q)^(t+1)*weightExp (q*R)).toReal*Real.exp (q*0)*G 0 at hF
  rw [add_zero] at hF
  refine ⟨?_,?_,hh,?_⟩
  · rw [hf]; exact mul_pos (mul_pos (hFactor _ _) (Real.exp_pos _)) hg'
  · rw [hF]; exact mul_pos (mul_pos (hFactor _ _) (Real.exp_pos _)) hg₀
  · rw [hrat,hrat']; exact hquot

#print axioms R43_adjacent_relative_quotient_numeric
#print axioms R43_fixed_tilt_deficit_ratio
#print axioms R43_actual_adjacent_deficit_ratio_rates
end StrongMaximalEndpoint
