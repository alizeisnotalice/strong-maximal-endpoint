import StrongMaximal.ChangedActionPhaseExpectationTransport

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

set_option maxHeartbeats 1300000 in
/-- Uniform physical phase transport, including arbitrarily large actions. -/
theorem R41_phase_uniform_transport (α S K : ℝ)
    (hα : 0≤α) (hS : 0≤S) (hK : 0≤K) :
    ∃ G F : ℝ, 0≤G ∧ 0≤F ∧ ∀ (a c ℓ θ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → a≤3 → 0≤c → 0<θ → 2*θ<1/12 → 8≤n →
      0 ≤ s (n+16) → s (n+16)≤S →
       |saddleMean a 0-ℓ|≤K*θ →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      4*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      G≤((n+16:ℕ):ℝ)*θ^2 → 20≤((n+16:ℕ):ℝ)*θ →
      96*R41_payoffConst*changedActionMomentConst≤((n+16:ℕ):ℝ)*θ →
      let t := n+16
      let r := ((n+17:ℕ):ℝ)*saddleMean a θ
      let w := R41_actualPhase a ℓ α s N t
      |(∫ z,w (r-z) ∂R41_payoffDoob a c N t r)-(∫ z,w (r-z) ∂R41_payoffDoob a a N t r)| ≤
        F*θ^2 := by
  obtain ⟨G,hG,A,hA,hLocal⟩ := R41_actualPhase_equation13_short_interval α S K hα hS hK
  obtain ⟨B,hB,hGlobal⟩ := R41_phase_global_envelope α S K hα hS hK
  let M := 16*(R41_densityConst 0/R41_floorConst)
  let P := R41_doobMomentPolyConst
  let F := 3*A*P*M+2*R41_phaseRemainderConst A B*M
  have hM : 0≤M := by unfold M R41_densityConst; positivity [R41_floorConst_pos]
  have hP : 0≤P := R41_doobMomentPolyConst_pos.le
  have hR : 0≤R41_phaseRemainderConst A B := R41_phaseRemainderConst_nonneg hA hB
  have hF : 0≤F := by unfold F; positivity
  refine ⟨G,F,hG,hF,?_⟩
  intro a c ℓ θ s N n hN ha0 ha hc hθ hθ2 hn hs hsS hMatch
    hCut hSkew hErr hWidth hGate hscale hsize t r w
  let T := (t:ℝ)
  let y := saddleMean a θ
  let ν := R41_payoffDoob a c N t r
  let ν₀ := R41_payoffDoob a a N t r
  have hT : 0<T := by dsimp [T,t]; positivity
  have hT1 : 1≤T := by dsimp [T,t]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hz := Real.log_nonneg hT1
  have hθ1 : θ≤1/12 := by linarith
  have hη : θ<1 := by linarith
  have hp : 9≤n+13 := by omega
  have e₁ : n+13+3=n+16 := by omega
  have e₂ : n+13+4=n+17 := by omega
  have hd : ((n+16:ℕ):ℝ)≤((n+17:ℕ):ℝ) := by exact_mod_cast (show n+16≤n+17 by omega)
  have hCut' : (16:ℝ)^6≤((n+17:ℕ):ℝ) := hCut.trans hd
  have hSkew' : (43:ℝ)^2≤((n+17:ℕ):ℝ) := hSkew.trans hd
  have hErr' : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+17:ℕ):ℝ) :=
    hErr.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg Real.pi_pos.le halfNormalFloor_pos.le))
  have hWidth' : 4≤((n+17:ℕ):ℝ)*θ^2 :=
    (show 4≤T*θ^2 by nlinarith only [hWidth,hz]).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg θ))
  have hs' : |s (n+16)|≤S := by rwa [abs_of_nonneg hs]
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha0]
  have hLoc := hLocal a ℓ θ (1/4) s N n hN ha0 ha' hθ hθ2 (by omega) (by norm_num) (by linarith) hs'
    hCut hSkew hErr hMatch hWidth hGate
  have hC (u : ℝ) (hu : u∈Icc (r-T*θ/4) r) : ContDiffAt ℝ 3 w u ∧
      |deriv w u|≤A*θ^2 ∧ |iteratedDeriv 2 w u|≤A*θ/T ∧ |iteratedDeriv 3 w u|≤A/T^2 := by
    apply hLoc u
    refine ⟨?_,hu.2⟩
    change r-max ((1/4:ℝ)*T*θ) 5≤u
    rw [show (1/4:ℝ)*T*θ=T*θ/4 by ring]
    exact (sub_le_sub_left (le_max_left _ _) _).trans hu.1
  have hE (u : ℝ) (hu : u≤r) : 0≤w u ∧ w u≤B*T*θ^3 :=
    hGlobal a ℓ θ u s N n hN ha0 ha hθ hθ2 hn hs hsS hCut hSkew hErr hu hMatch
      (by nlinarith only [hWidth,hz]) (by linarith)
  have ht (d : ℝ) (hd : 0≤d) :
      let ν := R41_payoffDoob a d N t r
      Integrable (fun z : ℝ => Real.exp (z/4)) ν ∧ (∫ z,Real.exp (z/4) ∂ν)≤M := by
    have h := R41_Doob_weight_integrable a d θ hN hp ha0 ha hd hθ hθ1
      (by rwa [e₂]) (by rwa [e₂]) (by rwa [e₂]) (by rwa [e₂]) (by rwa [e₁])
    simpa only [e₁,show n+16+1=n+17 by omega,t,r,M] using h
  letI : IsProbabilityMeasure ν := R41_payoffDoob_probability a c θ hN t r hθ hη
  letI : IsProbabilityMeasure ν₀ := R41_payoffDoob_probability a a θ hN t r hθ hη
  have hy : |y|≤5 := saddleMean_abs_le_five a θ ha0 ha hθ1
  have moment (k : ℕ) (hk : k≤2) (d : ℝ) (hd : 0≤d) :
      |∫ z,(y-z)^k ∂R41_payoffDoob a d N t r|≤P*M := by
    let τ := R41_payoffDoob a d N t r
    have hI := (ht d hd).1
    have hE (z : ℝ) (hz : 0≤z) : |(y-z)^k|≤P*Real.exp (z/4) := by
      rw [abs_pow]
      exact (R41_centered_pow_exp8 hy hz k (by omega)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hP)
    have hAe : ∀ᵐ z ∂τ, ‖(y-z)^k‖≤P*Real.exp (z/4) := (R41_payoffDoob_nonneg_ae a d N t r hd).mono fun z hz => by
      rw [Real.norm_eq_abs]; exact hE z hz
    have hi : Integrable (fun z : ℝ => (y-z)^k) τ :=
      (hI.const_mul P).mono' (by fun_prop) hAe
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm (hI.const_mul P) hAe).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ht d hd).2 hP
  have h₁ : |(∫ z,y-z ∂ν)-(∫ z,y-z ∂ν₀)|≤2*P*M := by
    refine (abs_sub _ _).trans ?_
    have H := add_le_add (moment 1 (by decide) c hc) (moment 1 (by decide) a ha0)
    simpa only [pow_one, two_mul, add_mul, ν, ν₀] using H
  have h₂ : |(∫ z,(y-z)^2 ∂ν)-(∫ z,(y-z)^2 ∂ν₀)|≤2*P*M := by
    refine (abs_sub _ _).trans ?_
    have H := add_le_add (moment 2 le_rfl c hc) (moment 2 le_rfl a ha0)
    simpa only [two_mul, add_mul, ν, ν₀] using H
  have H := R41_phase_expectation_transport (μ:=ν₀) (ν:=ν) (w:=w) (r:=r) (y:=y)
    (R41_actualPhase_measurable a ℓ α s N t) (R41_saddleMean_positive a θ ha0 hη).le
    ((le_abs_self _).trans (saddleMean_abs_le_five a θ ha0 ha hθ1)) hθ hT
    (by nlinarith only [hWidth,hz]) hscale hA hB hM hC hE
    (R41_payoffDoob_nonneg_ae a a N t r ha0) (R41_payoffDoob_nonneg_ae a c N t r hc)
    (ht a ha0).1 (ht c hc).1 (ht a ha0).2 (ht c hc).2 h₁ h₂
  refine H.trans ?_
  have hθ' : θ≤1 := by linarith
  have hscale' : 1≤T*θ := by linarith
  have hq : θ/T≤θ^2 := by
    apply (div_le_iff₀ hT).mpr
    have h := mul_le_mul_of_nonneg_left hscale' hθ.le
    nlinarith only [h]
  have hq' : θ^4≤θ^2 := by
    have v := pow_le_pow_left₀ hθ.le hθ' 2
    have v' := mul_le_mul_of_nonneg_right v (sq_nonneg θ)
    nlinarith only [v']
  change A*θ^2*(2*P*M)+(A*θ/T/2)*(2*P*M)+2*R41_phaseRemainderConst A B*M*θ^4 ≤ F*θ^2
  have h₂' := mul_le_mul_of_nonneg_left hq (show 0≤A*P*M by positivity)
  have h₄' := mul_le_mul_of_nonneg_left hq' (show 0≤2*R41_phaseRemainderConst A B*M by positivity)
  rw [mul_div_assoc A θ T]
  unfold F
  nlinarith only [h₂',h₄']

#print axioms R41_phase_uniform_transport
end StrongMaximalEndpoint
