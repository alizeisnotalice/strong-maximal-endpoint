import StrongMaximal.ChangedActionR43FixedTiltContact

namespace StrongMaximalEndpoint
open Set MeasureTheory

private theorem R43_pow_exp_integrable (r : ℝ) (hr : 0<r) (k : ℕ) :
    IntegrableOn (fun z : ℝ => z^k*Real.exp (-r*z)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s:=(k:ℝ)) (p:=1) (b:=r) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num) hr
  simpa only [Real.rpow_natCast,Real.rpow_one,neg_mul] using h

private theorem R43_pow_exp_integral (r : ℝ) (hr : 0<r) (k : ℕ) :
    (∫ z : ℝ in Ioi 0, z^k*Real.exp (-r*z))=(k.factorial:ℝ)/r^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (r:=r) (by positivity) hr
  rw [show (k:ℝ)+1-1=(k:ℝ) by ring] at h
  simp only [Real.rpow_natCast] at h
  rw [show (k:ℝ)+1=((k+1:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast,
    Nat.cast_add,Nat.cast_one,Real.Gamma_nat_eq_factorial] at h
  simp_rw [neg_mul]
  rw [h,div_pow,one_pow,one_div,div_eq_mul_inv]
  exact mul_comm _ _

/-- Exact signed moments of the genuine finite-N early-left weight. -/
theorem R43_signed_left_moment_exact (N k : ℕ) {q : ℝ} (hq : 0<q) :
    IntegrableOn (fun u : ℝ => u^k*R43_signedLeftWeight N q u) (Ioi 0) ∧
    (∫ u : ℝ in Ioi 0, u^k*R43_signedLeftWeight N q u)=
      (k.factorial:ℝ)/q^(k+1)-((k+1).factorial:ℝ)/((N:ℝ)*q^(k+2))-(k.factorial:ℝ)/(1+q)^(k+1) := by
  let A := fun u : ℝ => u^k*Real.exp (-q*u)
  let B := fun u : ℝ => (N:ℝ)⁻¹*(u^(k+1)*Real.exp (-q*u))
  let C := fun u : ℝ => u^k*Real.exp (-(1+q)*u)
  have ha : IntegrableOn A (Ioi 0) := R43_pow_exp_integrable q hq k
  have hb : IntegrableOn B (Ioi 0) := (R43_pow_exp_integrable q hq (k+1)).const_mul _
  have hc : IntegrableOn C (Ioi 0) := R43_pow_exp_integrable (1+q) (by positivity) k
  have eq (u : ℝ) : u^k*R43_signedLeftWeight N q u=A u-B u-C u := by
    unfold R43_signedLeftWeight A B C
    rw [show -(1+q)*u=-u+(-q*u) by ring,Real.exp_add,pow_succ]
    ring
  simp_rw [eq]
  refine ⟨(ha.sub hb).sub hc,?_⟩
  have hE : (∫ u in Ioi (0:ℝ),A u-B u-C u)=
      (∫ u in Ioi (0:ℝ),A u)-(∫ u in Ioi (0:ℝ),B u)-(∫ u in Ioi (0:ℝ),C u) :=
    (integral_sub (ha.sub hb) hc).trans
      (congrArg (fun z : ℝ => z-(∫ u in Ioi (0:ℝ),C u)) (integral_sub ha hb))
  rw [hE]
  unfold A B C
  rw [integral_const_mul,R43_pow_exp_integral q hq k,R43_pow_exp_integral q hq (k+1),
    R43_pow_exp_integral (1+q) (by positivity) k]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The normalized signed first moment differs from 1 by a small explicit
quantity after multiplying by the fixed tilt. This is the input for h'/h. -/
theorem R43_signed_left_normalized_first_moment (N : ℕ) (hN : 0<N)
    {q : ℝ} (hq : 0<q) (hq₁ : q≤1) (hGate : 2*(1+q)≤(N:ℝ)*q) :
    let M := R43_signedLeftMass N q
    let M₁ := ∫ u : ℝ in Ioi 0, u*R43_signedLeftWeight N q u
    |q*M₁/M-1|≤2*q+4/((N:ℝ)*q) := by
  intro M M₁
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hM₀ : 1/(2*q*(1+q))≤M := R43_signedLeftMass_floor hN hq hGate
  have hM : 0<M := (by positivity : 0<1/(2*q*(1+q))).trans_le hM₀
  have he₀ : M=1/(q*(1+q))-1/((N:ℝ)*q^2) := R43_signedLeftMass_exact N hq
  have he₁ : M₁=1/q^2-2/((N:ℝ)*q^3)-1/(1+q)^2 := by
    have h := (R43_signed_left_moment_exact N 1 hq).2
    norm_num [Nat.factorial] at h
    simpa only [one_div] using h
  have hdiff : q*M₁-M=1/(1+q)^2-1/((N:ℝ)*q^2) := by
    rw [he₀,he₁]
    field_simp [hq.ne',hNp.ne',show 1+q≠0 by positivity] <;> ring
  rw [show q*M₁/M-1=(q*M₁-M)/M by field_simp [hM.ne'],abs_div,abs_of_pos hM,hdiff]
  have hP : 0<1/(2*q*(1+q)) := by positivity
  have H : |1/(1+q)^2-1/((N:ℝ)*q^2)|≤1/(1+q)^2+1/((N:ℝ)*q^2) := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (by positivity : 0≤1/(1+q)^2),abs_of_nonneg (by positivity : 0≤1/((N:ℝ)*q^2))]
  refine (div_le_div_of_nonneg_right H hM.le).trans
    ((div_le_div_of_nonneg_left (by positivity) hP hM₀).trans ?_)
  have he : (1/(1+q)^2+1/((N:ℝ)*q^2))/(1/(2*q*(1+q)))=
      2*q/(1+q)+2*(1+q)/((N:ℝ)*q) := by
    field_simp [hq.ne',hNp.ne',show 1+q≠0 by positivity] <;> ring
  rw [he]
  have h₀ : 2*q/(1+q)≤2*q := div_le_self (by positivity) (by linarith only [hq])
  have h₁ := div_le_div_of_nonneg_right
    (show 2*(1+q)≤4 by linarith only [hq₁]) (show 0≤(N:ℝ)*q by positivity)
  exact add_le_add h₀ h₁

#print axioms R43_signed_left_moment_exact
#print axioms R43_signed_left_normalized_first_moment
end StrongMaximalEndpoint
