import StrongMaximal.ChangedActionR36AdjacentSlope
import StrongMaximal.ChangedActionR36MatchedScale

namespace StrongMaximalEndpoint
open MeasureTheory Set

set_option maxHeartbeats 12000000 in
/-- A small explicit tube scale verifies the near and far tests for the actual
finite-terminal derivatives. The nonlinear slope bound is the one supplied
by the physical normalized tube theorem. -/
theorem R36_physical_tube_near_far (a μ θ η ℓ α ρ δ ε CF : ℝ) (s : ℕ→ℝ)
    (n N : ℕ) (hN : 0<N) (hn : 0<n) (htN : n+16≤N)
    (ha : 0≤a) (ha3 : a≤3) (hμ : μ=1+Real.exp (-μ))
    (hθ : |θ|≤1/12) (hη : |η|≤1/12) (hηU : η≤3/64) (hθη : θ≤η)
    (hsc₁ : |(1-θ)*a|≤3) (hsc₀ : |(1-η)*a|≤3)
    (hθρ : |θ|≤ρ) (hηρ : |η|≤ρ) (hρ₁ : ρ≤1) (hCF : 0≤CF)
    (hδ : 0<δ) (hδ' : δ≤1) (hμ₀ : δ≤μ) (hμ₁ : μ+δ≤3)
    (hε : 0<ε) (hε' : ε≤1/2)
    (hcoef : ∀ c∈Icc (μ-δ) (μ+δ), (1-ε/2)*actionP a≤R36_actionCurvatureMain c)
    (hNear : μ-R36_farMeanBudget δ/2≤actionMean a)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) :
    let t := n+16
    let T := (t:ℝ)
    let τ := Real.sqrt T
    let r := ((t+1:ℕ):ℝ)*saddleMean a θ
    let f := R41_referenceDensity a (t+1) r
    let Q := 1-R43_leftPrimitive (R41_referenceDensity a (t+1)) r
    let d := -deriv (fun x => (referencePayoff a N (t+1) x).toReal) r
    let F := R36_nonlinearCorrection a ℓ α s N t
    let V := R36_correctedReal a ℓ α s N t
    let K := fun c => ∫ z,V (r-z) ∂incrementLaw c
    let JC := 8321*(6*R41_densityConst 0+5*(2*R41_centerConst 1+2*R41_densityConst 2)+16*R41_densityConst 2)
    let BC := (224/halfNormalFloor)*JC
    let BC' := 8*R41_doobMomentPolyConst*BC
    let u := τ^2*ρ^3
    let J := R36_signedLaplaceConst
    1≤τ*ρ → r=T*saddleMean a η →
    (2+12*J)*ρ≤ε →
    2*BC'*u≤1/2 →
    32*R41_doobMomentPolyConst*(BC+CF)*u≤R36_farMeanBudget δ/4 →
    2*((8*R41_doobMomentPolyConst+12*Real.exp (3/8))*(BC+CF)+5*BC')*u≤(ε/2)*actionP a →
    (∀ z≥0, |deriv F (r-z)|≤CF*f*u*Real.exp (z/8)) →
    0 < f ∧ 0≤Q ∧ Q≤1 ∧ Q/(N:ℝ)≤d ∧ (1-ε)*f≤d ∧
    (∀ c∈Ioo (μ-δ) (μ+δ), actionP c*((2*actionP c-1)*(K c-V (r-c))+deriv V (r-c)) ≤
      -((1-ε)*actionP a*d)) ∧
    (∀ c≥0, c∉Icc (μ-δ) (μ+δ) → K c≤K a) := by
  intro t T τ r f Q d F V K JC BC BC' u J hτρ hr hLapSmall hdSmall hFarSmall hNearSmall hF
  have hT : 0<T := by unfold T t; positivity
  have hτ : 0<τ := Real.sqrt_pos.mpr hT
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha]
  have ht : 2≤t := by unfold t; omega
  have hρ : 0≤ρ := (abs_nonneg θ).trans hθρ
  have hl₀ : ρ≤u := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ 2
    change (1:ℝ)^2≤(τ*ρ)^2 at H
    rw [one_pow,mul_pow] at H
    have h := mul_le_mul_of_nonneg_right H hρ
    unfold u
    nlinarith only [h]
  have hJ : 0≤J := by unfold J R36_signedLaplaceConst R41_centerConst R41_densityConst; positivity [Real.pi_pos,halfNormalFloor_pos]
  have hJC : 0≤JC := by unfold JC R41_centerConst R41_densityConst; positivity [Real.pi_pos]
  have hBC : 0≤BC := by unfold BC; positivity [halfNormalFloor_pos]
  have hBC' : 0≤BC' := by unfold BC'; positivity [R41_doobMomentPolyConst_pos]
  let T₁ := ((t+1:ℕ):ℝ)
  have hT₁ : T≤T₁ := by unfold T T₁; exact_mod_cast (show t≤t+1 by omega)
  have hT₁p : 0<T₁ := hT.trans_le hT₁
  have hf' : n+1+16=t+1 := by unfold t; omega
  have hc₁ := hCut.trans hT₁
  have hs₁ := hSkew.trans hT₁
  have he₁ := hErr.trans (mul_le_mul_of_nonneg_left hT₁ (by positivity [Real.pi_pos,halfNormalFloor_pos]))
  have hj := R36_actual_reference_saddle_jets a μ θ N (n+1) ha hμ hN hθ hsc₁
    (by simpa only [hf'] using hc₁) (by simpa only [hf'] using hs₁) (by simpa only [hf'] using he₁)
  simp only [hf'] at hj
  obtain ⟨hf,hQ,hQ₁,hSlope,hQd,_,hLap⟩ := hj
  change 0<f at hf
  let q := 1-θ
  let R := R36_exponentialBackward (R41_referenceDensity a (t+1)) r
  change d=R+Q/(N:ℝ) at hSlope
  change |R/f-1/q|≤J/T₁*(1/q^2+1/q^3) at hLap
  let v := fun x => (referencePayoff a N t x).toReal
  let d₀ := -deriv v r
  have hq : 0<q := by unfold q; have e := (abs_le.mp hθ).2; linarith only [e]
  have hqi : 1/q≤2 := by
    apply (div_le_iff₀ hq).2
    unfold q
    have h := (abs_le.mp hθ).2
    linarith only [h]
  have hqp (j : ℕ) : 1/q^j≤2^j := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1/q) hqi j
    rwa [div_pow,one_pow] at h
  have hqe : 1/q^2+1/q^3≤12 := by
    have e₂ := hqp 2
    have e₃ := hqp 3
    nlinarith only [e₂,e₃]
  have hTρ : 1≤T*ρ^2 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ 2
    rwa [one_pow,mul_pow,Real.sq_sqrt hT.le] at H
  have hI : 1/T₁≤ρ^2 := (div_le_iff₀ hT₁p).2 (by
    nlinarith only [hTρ,mul_le_mul_of_nonneg_right hT₁ (sq_nonneg ρ)])
  have hρ₂ : ρ^2≤ρ := by nlinarith only [mul_le_mul_of_nonneg_right hρ₁ hρ]
  have hE : J/T₁*(1/q^2+1/q^3)≤12*J*ρ := by
    have H := mul_le_mul (mul_le_mul_of_nonneg_left (hI.trans hρ₂) hJ) hqe (by positivity) (by positivity)
    rw [← div_eq_mul_one_div] at H
    exact H.trans_eq (by ring)
  have hq0 : 1-2*ρ≤1/q := by
    have H := mul_le_mul hθρ hqi (by positivity : 0≤1/q) hρ
    have hEq : 1/q=1+θ/q := by
      field_simp [hq.ne']
      unfold q
      ring
    have hA : -θ/q≤2*ρ := by
      refine (div_le_div_of_nonneg_right (neg_le_abs θ) hq.le).trans ?_
      rw [div_eq_mul_one_div]
      nlinarith only [H]
    rw [hEq]
    rw [neg_div] at hA
    linarith only [hA]
  have hRratio : 1-ε≤R/f := by
    nlinarith only [(abs_le.mp hLap).1,hE,hq0,hLapSmall]
  have hd : (1-ε)*f≤d := by
    have h := (le_div_iff₀ hf).1 hRratio
    rw [hSlope]
    exact h.trans (le_add_of_nonneg_right (div_nonneg hQ (Nat.cast_nonneg _)))
  have hd' : 0<d := (mul_pos (by linarith only [hε']) hf).trans_le hd
  have hfd : f≤2*d := by
    have e := mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤1-ε by linarith only [hε']) hf.le
    nlinarith only [e,hd]
  have hηp : η<1 := by have e := (abs_le.mp hη).2; linarith only [e]
  let A := (actionMGF a η^t*weightExp (-η*r)).toReal
  let B := A*R36_predecessorCurvatureSize a η N n
  let L := CF*f*u
  have hA : 0≤A := ENNReal.toReal_nonneg
  have hAf := R36_tube_predecessor_likelihood_next_density a θ η n ha ha3 hθ hsc₁ hθη hηp hc₁ hs₁ he₁ hr
  have hB₁ := (R36_predecessor_reference_tube_shapes a η ρ n N hη hηρ hρ₁ htN hτρ).1
  have hsmall := R36_small_reference_curvature a μ η N n ha hμ hN hn hη hηU hsc₀ hCut hSkew hErr
  have hB : 0≤B := mul_nonneg hA hsmall.1
  have hL : 0≤L := by unfold L u; positivity
  have hBf : B≤BC*f*ρ := by
    refine (mul_le_mul hAf hB₁ hsmall.1 (by positivity [halfNormalFloor_pos] : 0≤(224/halfNormalFloor)*τ*f)).trans_eq ?_
    unfold BC
    change ((224/halfNormalFloor)*τ*f)*(JC*ρ/τ)=_
    field_simp [hτ.ne'] <;> ring
  have hBsp (x : ℝ) (hx : x≤r) :
      |deriv (deriv v) x|≤B*Real.exp ((1/8:ℝ)*(r-x)) := by
    let z := r-x
    have hz : 0≤z := sub_nonneg.mpr hx
    have h := hsmall.2 z hz
    change |deriv (deriv v) (T*saddleMean a η-z)|≤
      R36_predecessorCurvatureSize a η N n*
        (actionMGF a η^t*weightExp (-η*(T*saddleMean a η))).toReal*Real.exp (z/16) at h
    rw [← hr,show r-z=x by unfold z; ring,mul_comm (R36_predecessorCurvatureSize a η N n) _] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold z at hz; linarith only [hz])) hB)
  have hLF (x : ℝ) (hx : x≤r) : DifferentiableAt ℝ F x ∧ |deriv F x|≤L*Real.exp ((1/8:ℝ)*(r-x)) := by
    have hv := (R36_reference_actual_derivatives a μ ha hμ hN ht x).1.differentiableAt
    have hu := R36_actual_potential_globally_differentiable a ℓ α s ha ha' n hn x
    have H := R36_correction_jet_first v (R41_poissonPotential a ℓ α s t) x _ _
      (R36_reference_toReal_finite a hN t x).1.ne' hv.hasDerivAt hu.hasDerivAt
    have h := hF (r-x) (sub_nonneg.mpr hx)
    rw [sub_sub_cancel,show (r-x)/8=(1/8:ℝ)*(r-x) by ring] at h
    exact ⟨H.differentiableAt,h⟩
  have hdv := R36_reference_adjacent_slope_variation a μ ha ha3 hμ hN ht r B hB hBsp
  have hdv' : |d-d₀|≤BC'*f*u := by
    have e : d-d₀= -(deriv (fun x => (referencePayoff a N (t+1) x).toReal) r - deriv v r) := by unfold d d₀; ring
    rw [e,abs_neg]
    have H := mul_le_mul_of_nonneg_left (hBf.trans (mul_le_mul_of_nonneg_left hl₀ (by positivity : 0≤BC*f)))
      (by positivity [R41_doobMomentPolyConst_pos] : 0≤8*R41_doobMomentPolyConst)
    exact hdv.trans (H.trans_eq (by unfold BC'; ring))
  have hPos : 0<d₀ := by
    have H := mul_le_mul_of_nonneg_left hfd (show 0≤BC'*u by unfold u; positivity)
    have H' := mul_le_mul_of_nonneg_right hdSmall hd'.le
    have h := (abs_le.mp hdv').2
    nlinarith only [H,H',h,hd']
  have hd₀ : d/2≤d₀ := by
    have H := mul_le_mul_of_nonneg_left hfd (show 0≤BC'*u by unfold u; positivity)
    have H' := mul_le_mul_of_nonneg_right hdSmall hd'.le
    have h := (abs_le.mp hdv').2
    nlinarith only [H,H',h]
  have hBL : B+L≤(BC+CF)*f*u := by
    have H := hBf.trans (mul_le_mul_of_nonneg_left hl₀ (by positivity : 0≤BC*f))
    unfold L
    nlinarith only [H]
  have hG := (R36_far_mean_uniform hμ hδ hδ' (c:=μ+δ)
    (show δ≤|μ+δ-μ| by rw [show μ+δ-μ=δ by ring,abs_of_pos hδ])).1
  have hFarSpend : 16*R41_doobMomentPolyConst*(B+L)≤(R36_farMeanBudget δ/2)*d₀ := by
    have H := mul_le_mul_of_nonneg_left hBL (by positivity [R41_doobMomentPolyConst_pos] : 0≤16*R41_doobMomentPolyConst)
    have H' := mul_le_mul_of_nonneg_left hfd (show 0≤16*R41_doobMomentPolyConst*(BC+CF)*u by unfold u; positivity [R41_doobMomentPolyConst_pos])
    have H'' := mul_le_mul_of_nonneg_right hFarSmall hd'.le
    have Hb := mul_le_mul_of_nonneg_left hd₀ (show 0≤R36_farMeanBudget δ/2 by positivity)
    nlinarith only [H,H',H'',Hb]
  have hNearSpend :
      (8*R41_doobMomentPolyConst+12*Real.exp (3/8))*(B+L)+5*|d-d₀|≤(ε/2)*actionP a*d := by
    let H := 8*R41_doobMomentPolyConst+12*Real.exp (3/8)
    have hH : 0≤H := by unfold H; positivity [R41_doobMomentPolyConst_pos]
    have A := mul_le_mul_of_nonneg_left hBL hH
    have HB := mul_le_mul_of_nonneg_left hdv' (by norm_num : (0:ℝ)≤5)
    have C := mul_le_mul_of_nonneg_left hfd (show 0≤(H*(BC+CF)+5*BC')*u by unfold u; positivity)
    have D := mul_le_mul_of_nonneg_right hNearSmall hd'.le
    change 2*(H*(BC+CF)+5*BC')*u*d≤_ at D
    change H*(B+L)+5*|d-d₀|≤_
    nlinarith only [A,HB,C,D]
  obtain ⟨hNn,hFf⟩ := R36_all_action_comparisons_from_spatial a μ ℓ α s hN ha ha' hμ n hn
    r δ ε d d₀ B L hδ hδ' hd' hPos hB hL hμ₀ hμ₁ hcoef hNear hFarSpend hNearSpend
    (by unfold d₀; ring) hBsp hLF
  exact ⟨hf,hQ,hQ₁,hQd,hd,hNn,hFf⟩

#print axioms R36_physical_tube_near_far
end StrongMaximalEndpoint
