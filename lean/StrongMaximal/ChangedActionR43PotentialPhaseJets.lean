import StrongMaximal.ChangedActionR43AuxRatioJets
import StrongMaximal.ChangedActionPoissonClosed

namespace StrongMaximalEndpoint
open Filter
open scoped ContDiff Topology ENNReal

theorem R43_scaled_quadratic_jet (P T z : ℝ) :
    let f := fun x : ℝ => P/T*(z+x)^2
    deriv f 0=2*P*z/T ∧ iteratedDeriv 2 f 0=2*P/T ∧ iteratedDeriv 3 f 0=0 := by
  intro f
  have e₁ : deriv f=fun x => 2*P/T*(z+x) := by
    funext x
    let L := fun u : ℝ => z+u
    have hL : HasDerivAt L 1 x := by
      simpa only [L,id_eq] using (hasDerivAt_id x).const_add z
    have h := (hL.pow 2).const_mul (P/T)
    change deriv f x = _
    have hd : deriv f x=P/T*(2*(z+x)^(2-1)*1) := h.deriv
    rw [hd]
    ring
  have e₂ : iteratedDeriv 2 f=fun _ => 2*P/T := by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,e₁]
    funext x
    have h := ((hasDerivAt_id x).const_add z).const_mul (2*P/T)
    simpa only [id_eq,mul_one] using h.deriv
  have e₃ : iteratedDeriv 3 f=fun _ => 0 := by
    rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,e₂]
    simp
  refine ⟨?_,congrFun e₂ 0,congrFun e₃ 0⟩
  rw [e₁]
  change 2*P/T*(z+0)=_
  ring

set_option maxHeartbeats 4200000 in
/-- Exact true potential-to-density ratio near the center. The harmonic term
and the source remain present; the quadratic phase does not replace them. -/
theorem R43_potential_ratio_local_formula (a q ℓ α : ℝ) (n : ℕ) (s : ℕ→ℝ)
    (ha : 0≤a) (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    let P := α*(actionP a/8)
    let L := P*(R36_harmonic t-1)
    let R := fun x => R36_actualPairFullDensity a (n+13) (r+x)/R41_referenceDensity a t (r+x)
    let B := fun x => R41_poissonPotential a ℓ α s t (r+x)/R41_referenceDensity a t (r+x)
    B=ᶠ[𝓝 0] (fun x => P/T*(r-T*ℓ+x)^2+L*R x+s t) := by
  intro t T r P L R B
  let θ := -q
  let g := actualCenteredTiltedDensity a θ (n+15)
  let A := (actionMGF a θ^t*weightExp (-θ*r)).toReal
  have hθ : θ<1 := by unfold θ; linarith only [hq]
  have hT : T≠0 := by unfold T t; positivity
  have hA : 0<A := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a θ hθ).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a θ hθ)) (weightExp_ne_top _))
  obtain ⟨hG,hd,-⟩ := R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr
  have h₀ : 0<g 0 := (by positivity [halfNormalFloor_pos] :
    0<halfNormalFloor/28/Real.sqrt T).trans_le hd
  have hden (x : ℝ) : R41_referenceDensity a t (r+x)=A*Real.exp (-θ*x)*g x := by
    have h := R36_actual_density_shift_signed a θ (k:=n+15) (by omega) hθ (-x)
    simpa only [show n+15+1=n+16 by omega,sub_neg_eq_add,neg_neg,mul_neg,neg_mul,A,r,t,g] using h
  filter_upwards [hG.continuous.continuousAt.eventually_ne h₀.ne'] with x hx
  have hf : R41_referenceDensity a t (r+x)≠0 := by
    rw [hden]
    exact mul_ne_zero (mul_pos hA (Real.exp_pos _)).ne' hx
  have he := R36_poisson_closed_pointwise ha ℓ (n+13) (r+x)
  unfold R36_closedPoisson at he
  simp only [show n+13+3=n+16 by omega] at he
  change R41_poisson a ℓ t (r+x) = _ at he
  unfold B R41_poissonPotential R L P
  rw [he]
  change (α*(actionP a/8*(T*(R41_referenceDensity a t (r+x)*((r+x)/T-ℓ)^2)+_))+
    s t*R41_referenceDensity a t (r+x)) / R41_referenceDensity a t (r+x)=_
  field_simp [hf,hT] <;> ring

set_option maxHeartbeats 5600000 in
theorem R43_potential_ratio_spatial_jets (a q ℓ α : ℝ) (n : ℕ) (s : ℕ→ℝ) (hn : 0<n)
    (ha : 0≤a) (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    let P := α*(actionP a/8)
    let L := P*(R36_harmonic t-1)
    let R := fun x => R36_actualPairFullDensity a (n+13) (r+x)/R41_referenceDensity a t (r+x)
    let B := fun x => R41_poissonPotential a ℓ α s t (r+x)/R41_referenceDensity a t (r+x)
    B 0=P/T*(r-T*ℓ)^2+L*R 0+s t ∧
    deriv B 0=2*P*(r-T*ℓ)/T+L*deriv R 0 ∧
    iteratedDeriv 2 B 0=2*P/T+L*iteratedDeriv 2 R 0 ∧
    iteratedDeriv 3 B 0=L*iteratedDeriv 3 R 0 := by
  intro t T r P L R B
  let z := r-T*ℓ
  let H := fun x : ℝ => P/T*(z+x)^2
  let G := fun x : ℝ => L*R x
  let S := H+G
  have hEq : B=ᶠ[𝓝 0] (fun x => S x+s t) :=
    R43_potential_ratio_local_formula a q ℓ α n s ha hq hq' hscaled hCut hSkew hErr
  have hR : ContDiffAt ℝ 3 R 0 :=
    (R43_actual_aux_ratio_spatial_jet a q n hn hq hq' hscaled hCut hSkew hErr).1
  have hH : ContDiff ℝ 3 H := by unfold H; fun_prop
  have hG : ContDiffAt ℝ 3 G 0 := contDiffAt_const.mul hR
  have hJ (j : ℕ) (hj₀ : 0<j) (hj : j≤3) :
      iteratedDeriv j B 0=iteratedDeriv j H 0+L*iteratedDeriv j R 0 := by
    have h' : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
    have e := iteratedDeriv_add (hH.contDiffAt.of_le h') (hG.of_le h')
    rw [hEq.iteratedDeriv_eq j]
    change iteratedDeriv j (S+(fun _ : ℝ => s t)) 0=_
    rw [add_comm S]
    change iteratedDeriv j (fun x => s t+S x) 0=_

    rw [iteratedDeriv_const_add hj₀,e]
    change iteratedDeriv j H 0+iteratedDeriv j (fun x => L*R x) 0=_
    exact congrArg (fun u : ℝ => iteratedDeriv j H 0+u) (iteratedDeriv_const_mul_field (n:=j) (x:=0) L R)
  obtain ⟨e₁,e₂,e₃⟩ := R43_scaled_quadratic_jet P T z
  change deriv H 0=2*P*z/T at e₁
  change iteratedDeriv 2 H 0=2*P/T at e₂
  change iteratedDeriv 3 H 0=0 at e₃
  refine ⟨?_,?_,?_,?_⟩
  · have e := hEq.eq_of_nhds
    simpa only [S,H,G,z,Pi.add_apply,add_zero] using e
  · simpa only [iteratedDeriv_one,e₁,z] using hJ 1 (by norm_num) (by norm_num)
  · simpa only [e₂] using hJ 2 (by norm_num) (by norm_num)
  · simpa only [e₃,zero_add] using hJ 3 (by norm_num) (by norm_num)

theorem R43_potential_ratio_contDiffAt (a q ℓ α : ℝ) (n : ℕ) (s : ℕ→ℝ) (hn : 0<n)
    (ha : 0≤ a) (hq : 0<q) (hq' : q≤1/12) (hscaled : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let r := T*saddleMean a (-q)
    let B := fun x => R41_poissonPotential a ℓ α s t (r+x)/R41_referenceDensity a t (r+x)
    ContDiffAt ℝ 3 B 0 := by
  intro t T r B
  let P := α*(actionP a/8)
  let L := P*(R36_harmonic t-1)
  let R := fun x => R36_actualPairFullDensity a (n+13) (r+x)/R41_referenceDensity a t (r+x)
  let H := fun x : ℝ => P/T*(r-T*ℓ+x)^2
  have h := R43_potential_ratio_local_formula a q ℓ α n s ha hq hq' hscaled hCut hSkew hErr
  have hR : ContDiffAt ℝ 3 R 0 :=
    (R43_actual_aux_ratio_spatial_jet a q n hn hq hq' hscaled hCut hSkew hErr).1
  have hH : ContDiffAt ℝ 3 H 0 := by unfold H; fun_prop
  have hS : ContDiffAt ℝ 3 (fun x => H x+L*R x+s t) 0 :=
    (hH.add (contDiffAt_const.mul hR)).add contDiffAt_const
  exact hS.congr_of_eventuallyEq h

#print axioms R43_potential_ratio_contDiffAt
#print axioms R43_potential_ratio_spatial_jets
#print axioms R43_scaled_quadratic_jet
#print axioms R43_potential_ratio_local_formula
end StrongMaximalEndpoint
