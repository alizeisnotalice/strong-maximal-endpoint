import StrongMaximal.ChangedActionR43CentralCombineClock
import StrongMaximal.ChangedActionR36CentralConstants
import StrongMaximal.ChangedActionR36PhysicalNormalized
import StrongMaximal.ChangedActionR36PhysicalReferenceLead

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter

set_option maxHeartbeats 24000000 in
/-- Physical finite-terminal central-tube step for every nonnegative action.
The clock coefficient is fixed first and the later clock gate uses a time
cutoff, not a circular bound on the clock. -/
theorem R43_central_physical_bounded_clock (μ α K D : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hα : 1<α) (hK : 0≤K) (hD : 1≤D) :
    ∃ Λ B U δa : ℝ, ∃ s : ℕ→ℝ, ∃ t₀ : ℕ,
      0≤Λ ∧ 0≤B ∧ 0<U ∧ 0<δa ∧ Monotone s ∧ (∀ t, 0 ≤ s t ∧ s t ≤ 1) ∧
      (∀ t≥t₀, s (t+1)-s t=B*R36_logCubeSource t) ∧
    ∀ (a θ η ζ ρ : ℝ) (N n : ℕ),
      0<N → 16≤n → n+16≤N → t₀≤n+16 → 0≤a → a≤3 → |a-μ|≤δa →
      |θ|≤1/12 → |η|≤1/32 → θ≤η → θ≤ζ → |(1-θ)*a|≤3 → |(1-η)*a|≤3 →
      |θ|≤ρ → |η|≤ρ → |actionMean a-a|≤ρ →
      let ℓ := 2*a-actionMean a
      |saddleMean a η-ℓ|≤ρ →
      0<ζ → ζ≤ρ → 2*ζ<1/12 → |saddleMean a 0-ℓ|≤K*ζ →
      1+Real.log ((n+16:ℕ):ℝ)≤((n+16:ℕ):ℝ)*ζ^2 → 5≤((n+16:ℕ):ℝ)*ζ →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      (96*R41_payoffConst*changedActionMomentConst)^2≤2*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let τ := Real.sqrt T
      let r := ((t+1:ℕ):ℝ)*saddleMean a θ
      let V := R36_correctedReal a ℓ α s N
      1≤τ*ρ → τ^2*ρ^3≤U → T*ρ^2≤D*Real.log T →
      r=T*saddleMean a η →
      ∀ c≥0, (∫ z,V t (r-z) ∂incrementLaw c)≤
        V (t+1) r+Λ*((actionMean a-a)^2/N) := by
  have hα₀ : 0≤α := zero_le_one.trans hα.le
  obtain ⟨ε,σ,hε,hε₁,hσ,hGain⟩ := R36_central_gain_constants α hα
  have hε' : ε<1 := hε₁.trans_lt (by norm_num)
  obtain ⟨δ,δa,hδ,hδ₁,hδa,hδa',hδμ,hδμ',hNear⟩ :=
    R36_central_action_neighborhood μ ε hμ hε hε₁
  obtain ⟨CJ,CA,CF,hCJ,hCA,hCF,hNorm⟩ := R36_physical_tube_normalized α K hα₀ hK
  obtain ⟨CR,hCR,hRef⟩ := R36_physical_tube_reference_lead
  let Λ := (1+1/σ)/(1-ε)
  let CJ' := CJ*D^4
  let CE' := 4*(CR+CA)^2*D^6
  let B := CJ'+Λ*(CE'/(1-ε))
  let JC := 8321*(6*R41_densityConst 0+5*(2*R41_centerConst 1+2*R41_densityConst 2)+16*R41_densityConst 2)
  let BC := (224/halfNormalFloor)*JC
  let BC' := 8*R41_doobMomentPolyConst*BC
  let P₁ := 2+12*R36_signedLaplaceConst
  let P₂ := 2*BC'
  let P₃ := 32*R41_doobMomentPolyConst*(BC+CF)
  let P₄ := 2*((8*R41_doobMomentPolyConst+12*Real.exp (3/8))*(BC+CF)+5*BC')
  let H := 1+P₁+P₂+P₃+P₄
  let S := min 1 (min ε (min (1/2) (min (R36_farMeanBudget δ/4) ((ε/2)*actionP 3))))
  let U := S/H
  have hΛ : 0≤Λ := by unfold Λ; positivity
  have hCE' : 0≤CE' := by unfold CE'; positivity
  have hB : 0≤B := by unfold B CJ' CE'; positivity
  have hJC : 0≤JC := by unfold JC R41_centerConst R41_densityConst; positivity [Real.pi_pos]
  have hBC : 0≤BC := by unfold BC; positivity [halfNormalFloor_pos]
  have hBC' : 0≤BC' := by unfold BC'; positivity [R41_doobMomentPolyConst_pos]
  have hJ : 0≤R36_signedLaplaceConst := by
    unfold R36_signedLaplaceConst R41_centerConst R41_densityConst
    positivity [Real.pi_pos,halfNormalFloor_pos]
  have hP₁ : 0≤P₁ := by unfold P₁; positivity
  have hP₂ : 0≤P₂ := by unfold P₂; positivity
  have hP₃ : 0≤P₃ := by unfold P₃; positivity [R41_doobMomentPolyConst_pos]
  have hP₄ : 0≤P₄ := by unfold P₄; positivity [R41_doobMomentPolyConst_pos]
  have hH : 1≤H := by unfold H; linarith only [hP₁,hP₂,hP₃,hP₄]
  have hH' : 0<H := zero_lt_one.trans_le hH
  have hG : 0<R36_farMeanBudget δ := (R36_far_mean_uniform hμ hδ hδ₁ (c:=μ+δ)
    (show δ≤|μ+δ-μ| by rw [show μ+δ-μ=δ by ring,abs_of_pos hδ])).1
  have hS : 0<S := by unfold S; positivity [actionP_pos 3]
  have hU : 0<U := by unfold U; positivity
  have hU₁ : U≤1 := by
    apply (div_le_iff₀ hH').2
    exact (min_le_left _ _ : S≤1).trans (by simpa only [one_mul] using hH)
  obtain ⟨s,clock₀,hMon,hBound,hClock⟩ := R43_delayed_bounded_clock B hB
  have hLog : ∀ᶠ t : ℕ in atTop, 1≤Real.log (t:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨log₀,hTime⟩ := eventually_atTop.mp hLog
  let t₀ := max clock₀ log₀
  have hClock' : ∀ t≥t₀, s (t+1)-s t=B*R36_logCubeSource t :=
    fun t ht => hClock t ((le_max_left _ _).trans ht)
  refine ⟨Λ,B,U,δa,s,t₀,hΛ,hB,hU,hδa,hMon,hBound,hClock',?_⟩
  intro a θ η ζ ρ N n hN hn htN ht₀ ha ha₃ haδ hθ hη hθη hθζ hsc₁ hsc₀ hθρ hηρ hb ℓ hdisp
    hζ hζρ hζs hdisp₀ hlog hlarge hCut hSkew hErr hBig t T τ r V hτρ hu hLogρ hr
  let f := R41_referenceDensity a (t+1) r
  let u := τ^2*ρ^3
  have hρ : 0≤ρ := hζ.le.trans hζρ
  have hu₀ : 0≤u := by unfold u; positivity
  have hρu : ρ≤u := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ 2
    change (1:ℝ)^2≤(τ*ρ)^2 at H
    rw [one_pow,mul_pow] at H
    have e := mul_le_mul_of_nonneg_right H hρ
    unfold u
    nlinarith only [e]
  have hu₁ := hu.trans hU₁
  have hρ₁ := hρu.trans hu₁
  have hNearA := hNear a haδ
  have hUto (p : ℝ) (hp : p≤H) : p*u≤S := by
    refine (mul_le_mul_of_nonneg_right hp hu₀).trans ?_
    have h := mul_le_mul_of_nonneg_left hu hH'.le
    have eq : H*U=S := by unfold U; field_simp [hH'.ne']
    exact h.trans_eq eq
  have hSε : S≤ε := (min_le_right _ _).trans (min_le_left _ _)
  have hS₂ : S≤(1/2:ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hS₃ : S≤R36_farMeanBudget δ/4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hS₄ : S≤(ε/2)*actionP 3 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hSM : (ε/2)*actionP 3≤(ε/2)*actionP a := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold actionP
    simpa only [one_div] using (div_le_div_of_nonneg_left zero_le_one (show 0<1+Real.exp a by positivity)
      (add_le_add le_rfl (Real.exp_le_exp.mpr ha₃)))
  have h₁ : P₁*ρ≤ε :=
    (mul_le_mul_of_nonneg_left hρu hP₁).trans ((hUto P₁ (by unfold H; linarith only [hP₂,hP₃,hP₄])).trans hSε)
  have h₂ : P₂*u≤1/2 := (hUto P₂ (by unfold H; linarith only [hP₁,hP₃,hP₄])).trans hS₂
  have h₃ : P₃*u≤R36_farMeanBudget δ/4 := (hUto P₃ (by unfold H; linarith only [hP₁,hP₂,hP₄])).trans hS₃
  have h₄ : P₄*u≤(ε/2)*actionP a := (hUto P₄ (by unfold H; linarith only [hP₁,hP₂,hP₃])).trans (hS₄.trans hSM)
  have hLog₀ := hTime t ((le_max_right _ _).trans ht₀)
  have hs := (hBound t).1
  have hsLog := (hBound t).2.trans hLog₀
  have hsM := hMon (Nat.le_succ t)
  have hC : s (n+17)-s (n+16)=B*R36_logCubeSource (n+16) := by
    simpa only [show n+16+1=n+17 by omega,t] using hClock' t ht₀
  have hη' := hη.trans (by norm_num : (1/32:ℝ)≤1/12)
  have hηU := (le_abs_self η).trans (hη.trans (by norm_num : (1/32:ℝ)≤3/64))
  have hrf : r≤((t+1:ℕ):ℝ)*saddleMean a ζ := by
    have hζ₁ : ζ<1 := by linarith only [hζs]
    have hθ₁ : θ<1 := hθζ.trans_lt hζ₁
    exact mul_le_mul_of_nonneg_left (R36_saddle_mean_mono a
      (show θ∈Iio 1 from hθ₁) (show ζ∈Iio 1 from hζ₁) hθζ) (Nat.cast_nonneg _)
  obtain ⟨hJ,hA,hF⟩ := hNorm a μ θ η ζ ℓ ρ s n N hN hn htN ha ha₃ hμ hθ hη hθη hsc₁ hsc₀ hηρ hb
    hdisp hζ hζρ hζs hdisp₀ hlog hlarge hs hsLog hsM hCut hSkew hErr hBig hτρ hu₁ hrf hr
  obtain ⟨hf,hQ,hQ₁,hQd,hfd,hNc,hFc⟩ := R36_physical_tube_near_far a μ θ η ℓ α ρ δ ε CF s n N
    hN (by omega) htN ha ha₃ hμ hθ hη' hηU hθη hsc₁ hsc₀ hθρ hηρ hρ₁ hCF
    hδ hδ₁ hδμ hδμ' hε hε₁ hNearA.2 hNearA.1 hCut hSkew hErr hτρ hr h₁ h₂ h₃ h₄ (fun z hz => by
      have hh := hF z hz
      convert hh using 1 <;> ring)
  have hf' : 0<f := hf
  have hR := hRef a μ θ η ρ N n ha ha₃ hμ hN (by omega) htN hθ hη' hηU hθη
    hsc₀ hsc₁ hθρ hηρ hb hρ₁ hCut hSkew hErr hτρ hr
  have hrt : r/((t+1:ℕ):ℝ)=saddleMean a θ := by unfold r; field_simp
  let X := r/((t+1:ℕ):ℝ)-ℓ
  have hX : X=saddleMean a θ-(2*a-actionMean a) := by unfold X ℓ; rw [hrt]
  have hR' : |deriv (fun c => ∫ z,(referencePayoff a N t (r-z)).toReal ∂incrementLaw c) a-
      actionP a*(f*X/2+(actionMean a-a)*(1-R43_leftPrimitive (R41_referenceDensity a (t+1)) r)/N)|≤
      actionP a*f*CR*ρ^2 := by rw [hX]; exact hR
  have ⟨hJ',hE'⟩ := R36_tube_errors_fit_calibrated_clock t ρ D f CJ CR CA (by unfold t; omega)
    hρ hD hf'.le hCJ hCR hCA hLog₀ hτρ hLogρ
  have hq : actionP a*(1+1/σ)/(1-ε)≤Λ := by
    unfold Λ
    exact div_le_div_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (actionP_le_one a) (show 0≤1+1/σ by positivity))
      (sub_pos.mpr hε').le
  have hFin : CJ'+(actionP a*(1+1/σ)/(1-ε))*(CE'/(1-ε))≤B :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hq (by positivity))
  exact R43_central_step_combined_clock a μ α ε δ σ ρ CJ CR CA B Λ r s n N hC hN (by omega) ha
    (by rwa [abs_of_nonneg ha]) hμ hε' hσ hδ (haδ.trans hδa') hGain hCJ hCR hCA hρ le_rfl
    hf hQ hQ₁ hQd hfd hR' hA hJ hNc hFc ⟨CJ',CE',hJ',hE',hFin⟩

#print axioms R43_central_physical_bounded_clock
end StrongMaximalEndpoint
