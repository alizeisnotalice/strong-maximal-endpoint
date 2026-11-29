import StrongMaximal.ChangedActionR43PhysicalDeficitHigher

namespace StrongMaximalEndpoint
open Filter
open scoped ContDiff Topology ENNReal

theorem R43_exponential_factor_jets (q A₀ : ℝ) (G : ℝ→ℝ)
    (hG : ContDiffAt ℝ 3 G 0) :
    let A := fun u => A₀*Real.exp (q*u)*G u
    ∀ j≤3, iteratedDeriv j A 0=
      A₀*∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*q^(j-i)*iteratedDeriv i G 0 := by
  intro A j hj
  let E := fun u : ℝ => Real.exp (q*u)
  have hE : ContDiff ℝ 3 E := by unfold E; fun_prop
  have he (i : ℕ) : iteratedDeriv i E 0=q^i := by
    unfold E
    rw [iteratedDeriv_exp_const_mul]
    simp only [mul_zero,Real.exp_zero,mul_one]
  have H : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
  have ee : A=(fun u => A₀*(G*E) u) := by funext u; change A₀*Real.exp (q*u)*G u=A₀*(G u*Real.exp (q*u)); ring
  rw [ee]
  · rw [iteratedDeriv_const_mul_field (n:=j) (x:=0) A₀ (G*E),
      iteratedDeriv_mul (hG.of_le H) (hE.contDiffAt.of_le H)]
    apply congrArg (A₀*·)
    apply Finset.sum_congr rfl
    intro i hi
    rw [he]
    ring

set_option maxHeartbeats 6200000 in
/-- The actual affine deficit has the fixed-tilt exponential factor.
Only on the neighborhood where the reference density is nonzero is the
physical product A=f h used. -/
theorem R43_actual_deficit_exponential_jets (a μ q : ℝ) (N n : ℕ)
    (hN : 0<N) (ha : 0≤ a) (hμ : μ=1+Real.exp (-μ)) (hq : 0<q) (hq' : q≤1/12)
    (hscaled : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let r := (t:ℝ)*saddleMean a (-q)
    let f := R41_referenceDensity a t
    let A := fun u => R43_trueDeficit a N t (r+u)
    let h := fun u => A u/f (r+u)
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    ContDiffAt ℝ 3 A 0 ∧ ∀ j≤3,
      iteratedDeriv j A 0/f r =
       (∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*q^(j-i)*iteratedDeriv i (g*h) 0)/g 0 := by
  intro t r f A h g
  have hθ : -q<1 := by linarith only [hq]
  let H := (actionMGF a (-q)^t*weightExp (q*r)).toReal
  have hH : 0<H := ENNReal.toReal_pos
    (mul_ne_zero (pow_ne_zero _ (actionMGF_pos a (-q) hθ).ne') (weightExp_pos _).ne')
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (actionMGF_ne_top a (-q) hθ)) (weightExp_ne_top _))
  have hF (u : ℝ) : f (r+u)=H*Real.exp (q*u)*g u :=
    (R43_fixed_left_tilt_displacement a μ q u ha hμ hq (k:=n+15) hN (by omega)).1
  have hg₀ : 0<g 0 := (by positivity [halfNormalFloor_pos] :
    0<halfNormalFloor/28/Real.sqrt ((n+16:ℕ):ℝ)).trans_le
      (R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr).2.1
  have hf₀ : f r=H*g 0 := by
    simpa only [add_zero,mul_zero,Real.exp_zero,mul_one] using hF 0
  have ⟨hg,_⟩ := R43_signed_spatial_density_jets a q n hq.le hq' hscaled
  have hg' : ContDiffAt ℝ 3 g 0 := (hg.of_le (by norm_num : (3:ℕ∞ω)≤4)).contDiffAt
  have hh := (R43_contact_relative_deficit_spatial_recurrence a μ q N n hN ha hμ hq hq'
    hscaled hCut hSkew hErr).1
  have hP : ContDiffAt ℝ 3 (g*h) 0 := hg'.mul hh
  have hE : A=ᶠ[𝓝 0] fun u => H*Real.exp (q*u)*(g*h) u := by
    filter_upwards [hg'.continuousAt.eventually_ne hg₀.ne'] with u hu
    change A u=H*Real.exp (q*u)*(g u*(A u/f (r+u)))
    rw [hF]
    field_simp [hu,hH.ne',(Real.exp_pos _).ne']
  have hExp : ContDiffAt ℝ 3 (fun u : ℝ => H*Real.exp (q*u)) 0 := by fun_prop
  have hAP : ContDiffAt ℝ 3 (fun u => H*Real.exp (q*u)*(g*h) u) 0 := hExp.mul hP
  refine ⟨hAP.congr_of_eventuallyEq hE,?_⟩
  intro j hj
  rw [hE.iteratedDeriv_eq j,R43_exponential_factor_jets q H (g*h) hP j hj,hf₀]
  exact mul_div_mul_left _ _ hH.ne'

#print axioms R43_exponential_factor_jets
#print axioms R43_actual_deficit_exponential_jets
end StrongMaximalEndpoint
