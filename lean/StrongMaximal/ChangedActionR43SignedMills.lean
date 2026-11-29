import StrongMaximal.ChangedActionR36ProfileIntegrability

namespace StrongMaximalEndpoint
open Set MeasureTheory

private theorem earlyPowExp_integrable (r : ℝ) (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun z : ℝ => z^k*Real.exp (-r*z)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s:=(k:ℝ)) (p:=1) (b:=r) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num) hr
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using h

private theorem earlyPowExp_integral (r : ℝ) (hr : 0 < r) (k : ℕ) :
    (∫ z : ℝ in Ioi 0, z^k*Real.exp (-r*z)) = (k.factorial:ℝ)/r^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (r:=r) (by positivity) hr
  rw [show (k:ℝ)+1-1 = (k:ℝ) by ring] at h
  simp only [Real.rpow_natCast] at h
  rw [show (k:ℝ)+1=((k+1:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast,
    Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial] at h
  simp_rw [neg_mul] 
  rw [h,div_pow,one_pow,one_div,div_eq_mul_inv]
  exact mul_comm _ _

noncomputable def R43_signedLeftWeight (N : ℕ) (lambda u : ℝ) : ℝ :=
  (1-u/(N:ℝ)-Real.exp (-u))*Real.exp (-lambda*u)

noncomputable def R43_signedLeftMass (N : ℕ) (lambda : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi 0,R43_signedLeftWeight N lambda u

/-- The finite-N early-left terminal weight is signed, including
its genuine linear contribution. This is its exact total integral. -/
theorem R43_signedLeftMass_exact (N : ℕ) {x : ℝ} (hx : 0<x) :
    R43_signedLeftMass N x=1/(x*(1+x))-1/((N:ℝ)*x^2) := by
  have i₀ := earlyPowExp_integrable x hx 0
  have i₁ := (earlyPowExp_integrable x hx 1).const_mul ((N:ℝ)⁻¹)
  have i₂ := earlyPowExp_integrable (1+x) (by positivity) 0
  have eq (u : ℝ) : R43_signedLeftWeight N x u=
      u^0*Real.exp (-x*u)-(N:ℝ)⁻¹*(u^1*Real.exp (-x*u))-
      u^0*Real.exp (-(1+x)*u) := by
    unfold R43_signedLeftWeight
    rw [show -(1+x)*u=-u+(-x*u) by ring,Real.exp_add]
    ring
  unfold R43_signedLeftMass
  simp_rw [eq]
  have hE : (∫ u in Ioi (0:ℝ),u^0*Real.exp (-x*u)-(N:ℝ)⁻¹*(u^1*Real.exp (-x*u))-
      u^0*Real.exp (-(1+x)*u)) =
    (∫ u in Ioi (0:ℝ),u^0*Real.exp (-x*u))-
    (∫ u in Ioi (0:ℝ),(N:ℝ)⁻¹*(u^1*Real.exp (-x*u)))-
    (∫ u in Ioi (0:ℝ),u^0*Real.exp (-(1+x)*u)) := by
    exact (integral_sub (i₀.sub i₁) i₂).trans
      (congrArg (fun z : ℝ => z-(∫ u in Ioi (0:ℝ),u^0*Real.exp (-(1+x)*u))) (integral_sub i₀ i₁))
  rw [hE,integral_const_mul,earlyPowExp_integral x hx 0,earlyPowExp_integral x hx 1,
    earlyPowExp_integral (1+x) (by positivity) 0]
  norm_num [Nat.factorial]
  have he : 1/x-1/(1+x)=1/(x*(1+x)) := by field_simp [hx.ne',show 1+x≠0 by positivity]; ring
  simp only [one_div,mul_inv_rev] at he
  nlinarith only [he]

theorem R43_signedLeftMass_floor {N : ℕ} (hN : 0<N) {x : ℝ} (hx : 0<x)
    (hGate : 2*(1+x)≤(N:ℝ)*x) :
    1/(2*x*(1+x))≤R43_signedLeftMass N x := by
  have HN : 0<(N:ℝ) := by exact_mod_cast hN
  rw [R43_signedLeftMass_exact N hx]
  have h : 1/((N:ℝ)*x^2)≤1/(2*x*(1+x)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have H := mul_le_mul_of_nonneg_right hGate hx.le
    nlinarith only [H]
  have eq : (1:ℝ)/(x*(1+x))=2*(1/(2*x*(1+x))) := by field_simp [hx.ne',show 1+x≠0 by positivity]
  linarith only [h,eq]

/-- The total variation moments control the finite signed weight; no
positivity is asserted outside the physical support. -/
theorem R43_signedLeft_abs_moment (N k : ℕ) {x : ℝ} (hx : 0<x) :
    IntegrableOn (fun u : ℝ => u^k* |R43_signedLeftWeight N x u|) (Ioi 0) ∧
    (∫ u : ℝ in Ioi 0,u^k* |R43_signedLeftWeight N x u|)≤
      (k.factorial:ℝ)/x^(k+1)+((k+1).factorial:ℝ)/((N:ℝ)*x^(k+2)) := by
  let F := fun u : ℝ => u^k* |R43_signedLeftWeight N x u|
  let A := fun u : ℝ => u^k*Real.exp (-x*u)
  let B := fun u : ℝ => (N:ℝ)⁻¹*(u^(k+1)*Real.exp (-x*u))
  have hm : Continuous F := by unfold F R43_signedLeftWeight; fun_prop
  have ha : Integrable A (volume.restrict (Ioi 0)) := earlyPowExp_integrable x hx k
  have hb : Integrable B (volume.restrict (Ioi 0)) := (earlyPowExp_integrable x hx (k+1)).const_mul _
  have hF (u : ℝ) (hu : 0≤u) : 0≤F u ∧ F u≤A u+B u := by
    have hp : 0≤u/(N:ℝ) := by positivity
    have hE : Real.exp (-u)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have hA : |1-u/(N:ℝ)-Real.exp (-u)|≤1+u/(N:ℝ) := by
      rw [show 1-u/(N:ℝ)-Real.exp (-u)=(1-Real.exp (-u))-u/(N:ℝ) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hE),abs_of_nonneg hp]
      linarith only [Real.exp_pos (-u)]
    refine ⟨by unfold F; positivity,?_⟩
    unfold F R43_signedLeftWeight
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (Real.exp_nonneg (-x*u)))
      (pow_nonneg hu k)
    refine h.trans_eq ?_
    unfold A B
    rw [pow_succ]
    ring
  have hF' : Integrable F (volume.restrict (Ioi 0)) := by
    refine (ha.add hb).mono' hm.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (hF u hu.le).1]
    exact (hF u hu.le).2
  refine ⟨hF',?_⟩
  have H := integral_mono_ae hF' (ha.add hb) (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    exact (hF u hu.le).2)
  refine H.trans_eq ?_
  have hAB : (∫ u : ℝ in Ioi 0,A u+B u)=(∫ u : ℝ in Ioi 0,A u)+(∫ u : ℝ in Ioi 0,B u) := integral_add ha hb
  change (∫ u : ℝ in Ioi 0,A u+B u)=_
  rw [hAB]
  unfold A B
  rw [integral_const_mul,earlyPowExp_integral x hx k,earlyPowExp_integral x hx (k+1)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms R43_signedLeftMass_exact
#print axioms R43_signedLeftMass_floor
#print axioms R43_signedLeft_abs_moment
end StrongMaximalEndpoint
