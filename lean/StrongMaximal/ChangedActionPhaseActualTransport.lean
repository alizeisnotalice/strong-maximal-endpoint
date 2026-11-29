import StrongMaximal.ChangedActionPhaseExpectationTransport

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

set_option maxHeartbeats 1300000 in
/-- Physical phase transport for nearby actions in R41 (16). -/
theorem R41_phase_near_transport (α S K K₀ K₁ : ℝ)
    (hα : 0≤α) (hS : 0≤S) (hK : 0≤K) (hK₀ : 0≤K₀) (hK₁ : 0≤K₁) :
    ∃ G : ℝ, 0≤G ∧ ∃ C : ℝ, 0≤C ∧ ∀ (a c ℓ θ μ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → a≤3 → 0≤c → 0<θ → 2*θ<1/12 → 8≤n →
      0 ≤ s (n+16) → s (n+16)≤S → 0≤μ → μ=1+Real.exp (-μ) →
      |a-μ|≤K₀*θ → |c-a|≤K₁*θ → |saddleMean a 0-ℓ|≤K*θ →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      4*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      G≤((n+16:ℕ):ℝ)*θ^2 → 20≤((n+16:ℕ):ℝ)*θ →
      96*R41_payoffConst*changedActionMomentConst≤((n+16:ℕ):ℝ)*θ →
      let t := n+16
      let r := ((n+17:ℕ):ℝ)*saddleMean a θ
      let w := R41_actualPhase a ℓ α s N t
      |(∫ z,w (r-z) ∂R41_payoffDoob a c N t r)-(∫ z,w (r-z) ∂R41_payoffDoob a a N t r)| ≤
        C*(θ/(t:ℝ)+θ^4) := by
  obtain ⟨G,hG,A,hA,hLocal⟩ := R41_actualPhase_equation13_short_interval α S K hα hS hK
  obtain ⟨B,hB,hGlobal⟩ := R41_phase_global_envelope α S K hα hS hK
  let M := 16*(R41_densityConst 0/R41_floorConst)
  let D := K₀+K₁+3
  let J := R41_doobMomentTransportConst
  let P := R41_doobMomentPolyConst
  let X := 4*A*D*K₁+2*R41_phaseRemainderConst A B*M
  let Y := (A*J+A*(18*P+J)/2)*K₁
  have hM : 0≤M := by unfold M R41_densityConst; positivity [R41_floorConst_pos]
  have hJ : 0≤J := R41_doobMomentTransportConst_nonneg
  have hP : 0≤P := R41_doobMomentPolyConst_pos.le
  have hD : 0≤D := by unfold D; positivity
  have hX : 0≤X := by unfold X; positivity [R41_phaseRemainderConst_nonneg hA hB]
  have hY : 0≤Y := by unfold Y; positivity
  refine ⟨G,hG,X+Y,by positivity,?_⟩
  intro a c ℓ θ μ s N n hN ha0 ha hc hθ hθ2 hn hs hsS hμ hroot hNear hChange hMatch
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
  have hA₀ : |(1-θ)*a-μ|≤(K₀+3)*θ := by
    rw [show (1-θ)*a-μ=(a-μ)-(θ*a) by ring]
    have h := abs_sub (a-μ) (θ*a)
    rw [abs_of_nonneg (mul_nonneg hθ.le ha0)] at h
    nlinarith only [h,hNear,mul_le_mul_of_nonneg_left ha hθ.le]
  have hA₁ : |(1-θ)*a-μ|≤D*θ := by
    refine hA₀.trans ?_
    unfold D
    nlinarith only [mul_nonneg hK₁ hθ.le]
  have hC₁ : |(1-θ)*c-μ|≤D*θ := by
    rw [show (1-θ)*c-μ=((1-θ)*a-μ)+(1-θ)*(c-a) by ring]
    have h := abs_add_le ((1-θ)*a-μ) ((1-θ)*(c-a))
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤1-θ)] at h
    have hb := mul_le_of_le_one_left (abs_nonneg (c-a)) (show 1-θ≤1 by linarith)
    unfold D
    nlinarith only [h,hb,hA₀,hChange]
  have hMo := R41_doob_moment_rates a c θ μ (D*θ) hN hp ha0 ha hc hθ hθ1 hμ hroot hA₁ hC₁
    (by rwa [e₂]) (by rwa [e₂]) (by rwa [e₂]) (by rwa [e₂]) (by rwa [e₁])
    (by rw [e₁]; linarith)
  simp only [e₁,show n+16+1=n+17 by omega] at hMo
  letI : IsProbabilityMeasure ν := R41_payoffDoob_probability a c θ hN t r hθ hη
  letI : IsProbabilityMeasure ν₀ := R41_payoffDoob_probability a a θ hN t r hθ hη
  have H := R41_phase_expectation_transport (μ:=ν₀) (ν:=ν) (w:=w) (r:=r) (y:=y)
    (R41_actualPhase_measurable a ℓ α s N t) (R41_saddleMean_positive a θ ha0 hη).le
    ((le_abs_self _).trans (saddleMean_abs_le_five a θ ha0 ha hθ1)) hθ hT
    (by nlinarith only [hWidth,hz]) hscale hA hB hM hC hE
    (R41_payoffDoob_nonneg_ae a a N t r ha0) (R41_payoffDoob_nonneg_ae a c N t r hc)
    (ht a ha0).1 (ht c hc).1 (ht a ha0).2 (ht c hc).2 hMo.1 hMo.2
  refine H.trans ?_
  change A*θ^2*((4*(D*θ)+J/(T*θ))*|c-a|)+(A*θ/T/2)*((18*P+J)*|c-a|)+
    2*R41_phaseRemainderConst A B*M*θ^4 ≤ _
  have e : A*θ^2*((4*(D*θ)+J/(T*θ))*|c-a|)+(A*θ/T/2)*((18*P+J)*|c-a|)=
      (4*A*D*θ^3+(A*J+A*(18*P+J)/2)*(θ/T))*|c-a| := by field_simp <;> ring
  rw [e]
  have h := mul_le_mul_of_nonneg_left hChange
    (show 0≤4*A*D*θ^3+(A*J+A*(18*P+J)/2)*(θ/T) by positivity)
  have q : θ^2/T≤θ/T := by
    apply div_le_div_of_nonneg_right _ hT.le
    nlinarith only [mul_le_mul_of_nonneg_left (show θ≤1 by linarith) hθ.le]
  calc
    _ ≤ (4*A*D*θ^3+(A*J+A*(18*P+J)/2)*(θ/T))*(K₁*θ)+2*R41_phaseRemainderConst A B*M*θ^4 :=
      add_le_add h le_rfl
    _ = X*θ^4+Y*(θ^2/T) := by unfold X Y; ring
    _ ≤ X*θ^4+Y*(θ/T) := add_le_add le_rfl (mul_le_mul_of_nonneg_left q hY)
    _ ≤ _ := by
      change X*θ^4+Y*(θ/T)≤(X+Y)*(θ/T+θ^4)
      nlinarith only [mul_nonneg hY (pow_nonneg hθ.le 4),mul_nonneg hX (div_nonneg hθ.le hT.le)]

#print axioms R41_phase_near_transport
end StrongMaximalEndpoint
