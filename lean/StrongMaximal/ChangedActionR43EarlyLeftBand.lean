import StrongMaximal.ChangedActionR43ScalarChoose
import StrongMaximal.ChangedActionR43CoefficientBudgetApply
import Mathlib.Analysis.Complex.ExponentialBounds

namespace StrongMaximalEndpoint
open Set MeasureTheory

set_option maxHeartbeats 45000000 in
/-- Early-left R43 comparison under the matched finite-terminal hypotheses.
All auxiliary scalar gates are discharged by one uniform time threshold.
The lower edge uses the convenient fixed constant 6. -/
theorem R43_early_left_band_matched
    (μ α Λ U Sb Ss SΔ : ℝ) (hμ : μ=1+Real.exp (-μ)) (hα : 1<α)
    (hΛ : 0 ≤ Λ) (hU : 0 ≤ U) (hSb : 0 ≤ Sb) (hSs : 0 ≤ Ss) (hSΔ : 0 ≤ SΔ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ (a q : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      let t := n+16
      let T := (t:ℝ)
      let b := actionMean a-a
      let ℓ := actionMean a-2*b
      let g := Λ*b^2
      let y := saddleMean a (-q)
      let r := ((t+1:ℕ):ℝ)*y
      let L := fun k : ℕ => fun x : ℝ => 1-x/(N:ℝ)+(k:ℝ)*μ/N
      let I := fun k : ℕ => fun x : ℝ => R36_correctedReal a ℓ α s N k x+g*(k:ℝ)/N
      T₀ ≤ T → T^2 ≤ (N:ℝ) → 0 ≤ a → a ≤ μ → 0<q →
      36*Real.log T ≤ T*q^2 → T*q^3 ≤ U^3 →
      0 ≤ b → b^2 ≤ Sb*Real.log (N:ℝ)/(N:ℝ) →
      g ≥ μ-actionMean a →
      0 ≤ s t → s t ≤ s (t+1) → s (t+1) ≤ Ss →
      |s t-s (t+1)| ≤ SΔ*(Real.log T)^6/(Real.sqrt T)^3 →
      ∀ c≥0, (∫ z,min (L t (r-z)) (I t (r-z)) ∂incrementLaw c) ≤ min (L (t+1) r) (I (t+1) r) := by
  let A := actionP μ*μ^2/8
  have hμ₁ : 1<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₂ : μ ≤ 2 := by
    have H := Real.exp_le_one_iff.mpr (by linarith only [hμ₁] : -μ ≤ 0)
    linarith only [H,hμ]
  have hA : 0<A := by unfold A; positivity [actionP_pos μ]
  obtain ⟨h,hh,hh₁,hhA,hSp⟩ := R43_strict_phase_spend_slack A α hA hα
  have hh' : h<1 := by linarith only [hh₁]
  have hα₀ : 0<α := by linarith only [hα]
  obtain ⟨ρ,hρ,hρ₁,hρ₀,HR⟩ := R43_matched_action_near_radius μ h hμ hh hh'.le
  obtain ⟨ρ₁,hρ₁',HLoss⟩ := R43_matched_action_coefficient_slack μ h hμ hh
  obtain ⟨ρ₂,hρ₂',HSrc⟩ := R43_signed_phase_coefficient_slack μ h hμ hh
  have hFar : 0<R36_farMeanBudget ρ := (R36_far_mean_uniform (c:=μ+ρ) hμ hρ hρ₁ (by
    rw [add_sub_cancel_left,abs_of_pos hρ])).1
  let D : ℝ := 20
  let P₀ := α/8
  let K : ℝ := 3077
  let Δ := (24:ℝ)^6*SΔ
  let S₀ := Ss/(α*(actionP 3/8))
  have hD : 0 ≤ D := by norm_num [D]
  have hP₀ : 0 ≤ P₀ := by unfold P₀; positivity
  have hK : 0 ≤ K := by norm_num [K]
  have hΔ : 0 ≤ Δ := by unfold Δ; positivity
  have hS₀ : 0 ≤ S₀ := by unfold S₀; positivity [actionP_pos 3]
  obtain ⟨l,Ccontact,hl,hCcontact,Hcontact⟩ := R43_current_contact_forces_scale P₀ D Ss U hP₀ hD hSs hU
  obtain ⟨B,C₀,C₁,C₂,M,D₀,D₁,D₂,D₃,hB,hC₀,hC₁,hC₂,hM,hD₀,hD₁,hD₂,hD₃,Hwin⟩ :=
    R43_uniform_physical_short_window K D U Δ P₀ l S₀ hK hD hU hΔ hP₀ hl hS₀
  obtain ⟨Ct,hCt,HTail⟩ := R43_actual_early_gap_tail P₀ D Ss hP₀ hD hSs
  obtain ⟨Cr,Br,hCr,hBr,HClip⟩ := R43_physical_early_left_clip_of_uniform_loss P₀ D Ss hP₀ hD hSs
  let c₀ := 3/(80*(U^3+1))
  have hc₀ : 0<c₀ := by unfold c₀; positivity
  let H₀ := R43_earlyMillsConst
  have hH₀ : 0 ≤ H₀ := by unfold H₀ R43_earlyMillsConst R41_centerConst R41_densityConst; positivity [halfNormalFloor_pos,Real.pi_pos]
  let K₁ := 129*(C₂+H₀+5/2)+2*((11/2)*C₀+2*C₁*(1+H₀)+12*M)+40
  let K₂ := 129*(D₀+H₀+D₁+5/2)+3*P₀*(2*D+1)+3720*P₀*D₂+2*P₀
  let Cb := 2*Real.sqrt Sb
  let Ca := (1+Λ)*Cb
  let Cp := 4*(86+2*Cb)
  let Cm := 15200*R41_doobMomentPolyConst+(Ct+8*R41_doobMomentPolyConst*(10*Ct+1788))/c₀
  have hCb : 0 ≤ Cb := by unfold Cb; positivity
  have hCa : 0 ≤ Ca := by unfold Ca; positivity
  have hCm : 0 ≤ Cm := by unfold Cm; positivity [R41_doobMomentPolyConst_pos]
  let Ls : List ℝ := [1,2,B,H₀,Ccontact,Cr,Br,K₁,K₂,19*(K₁+2*B)+46*B,18*K₂+23*B,
    (11/2)*D₃,Cb,Ca,Cp,4*Cb,Λ*Cb,Cm,8*(Cm+120),4*(Cm+60)]
  let Rs : List ℝ := [1/48,1/32,1/2,h/2,h,ρ,ρ₁,ρ₂,R36_farMeanBudget ρ/2,R36_farMeanBudget ρ,R41_zeroTiltFloorConst/2]
  have hRt : ∀ ε∈Rs, 0<ε := by
    intro ε hε
    simp only [Rs,List.mem_cons,List.not_mem_nil,or_false] at hε
    rcases hε with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals positivity [R41_zeroTiltFloorConst_pos]
  obtain ⟨u,hu,hu₁,hArr⟩ := R43_choose_scalar_tolerance Ls Rs hRt
  have huSmall : u ≤ 1/48 := by simpa only [one_mul] using hArr 1 (by simp [Ls]) (1/48) (by simp [Rs])
  let R₀ := max (max (4*K) (8*M)) 2
  obtain ⟨Tmin,hTmin,Htime⟩ := R43_early_band_elementary_threshold U u R₀ hU hu hu₁
  let T₀ := max Tmin (max (17:ℝ) (max ((16:ℝ)^6) (max ((43:ℝ)^2)
    (R41_zeroConst/(Real.pi*halfNormalFloor)))))
  refine ⟨T₀,hTmin.trans (le_max_left _ _),?_⟩
  intro a q N n s t T b ℓ g y r L I hTime hTerm ha haμ hq hBand hUp hb hbN hFloor hs hMon hSrc hClock c hc
  have hT : 1 ≤ T := (hTmin.trans (le_max_left _ _)).trans hTime
  have hTpos : 0<T := by linarith only [hT]
  have hn : 0<n := by
    have H : (17:ℝ) ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hTime)
    by_contra hn
    have Hn : n=0 := by omega
    unfold T t at H
    rw [Hn] at H
    norm_num at H
  have hN : 0<N := by
    have H : 0<(N:ℝ) := (by positivity : 0<T^2).trans_le hTerm
    exact_mod_cast H
  have hCut : (16:ℝ)^6 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hTime))
  have hSkew : (43:ℝ)^2 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hTime)))
  have hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*T := by
    have H : R41_zeroConst/(Real.pi*halfNormalFloor) ≤ T := by
      unfold T₀ at hTime
      have a := le_max_right ((43:ℝ)^2) (R41_zeroConst/(Real.pi*halfNormalFloor))
      exact a.trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hTime)))
    have J := (div_le_iff₀ (show 0<Real.pi*halfNormalFloor by positivity [halfNormalFloor_pos,Real.pi_pos])).1 H
    simpa only [mul_comm T] using J
  let τ := Real.sqrt (n:ℝ)
  have hτ : 0<τ := by unfold τ; positivity [show 0<(n:ℝ) by exact_mod_cast hn]
  have hτlo : Real.sqrt T/5 ≤ τ := by
    have H : T ≤ 25*(n:ℝ) := by
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      unfold T t
      push_cast
      linarith only [hn']
    apply (div_le_iff₀ (show (0:ℝ)<5 by norm_num)).2
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by rw [mul_pow]; unfold τ; rw [Real.sq_sqrt (by positivity)]; norm_num; nlinarith only [H]⟩
  have hLog₀ : 0 ≤ Real.log T := Real.log_nonneg hT
  have hLog : Real.log T ≤ T*q^2 := by linarith only [hBand,hLog₀]
  let w := T^((1:ℝ)/24)
  let z := T^((1:ℝ)/12)
  let W := Real.sqrt T*(q/2)
  have Htime' := Htime T (N:ℝ) q τ ((le_max_left _ _).trans hTime) hTerm hq hLog hUp hτlo
  obtain ⟨hR,hInv,hw,hwT,hz,hSqrt,hWu,hWInv,hqSmall,hTi,hZi,hNi,hQi,hQi',hLn,hLn₂,hLn₃⟩ := Htime'
  have hw₀ : 0<w := by linarith only [hw]
  have hq₀ : q ≤ 1/48 := hqSmall.trans huSmall
  have hq₁ : q ≤ 1/12 := hq₀.trans (by norm_num)
  have ha₂ : a ≤ 2 := haμ.trans hμ₂
  have ha₃ : a ≤ 3 := ha₂.trans (by norm_num)
  have hsc : |(1+(3/2)*q)*a| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have H := mul_le_mul (show 1+(3/2)*q ≤ 1+(3/2)*(1/48) by linarith only [hq₀])
      ha₂ ha (by norm_num)
    linarith only [H]
  have hsc' : |(1+q)*a| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have H := mul_le_mul_of_nonneg_right (show 1+q ≤ 1+(3/2)*q by linarith only [hq]) ha
    exact H.trans ((le_abs_self _).trans hsc)
  have hg₃ : 4 ≤ (N:ℝ)*(q/2) := by
    have HH := (div_le_iff₀ (show 0<(N:ℝ)*(q/2) by positivity)).1 (hNi.trans (huSmall.trans (by norm_num : (1:ℝ)/48≤1/4)))
    linarith only [HH]
  have hg : 2*(1+(3/2)*q) ≤ (N:ℝ)*(q/2) := by linarith only [hq₀,hg₃]
  have hGate : 2*(1+q) ≤ (N:ℝ)*q := by nlinarith only [hg₃,hq₀]
  have hGate₁ : 1 ≤ (N:ℝ)*q := by linarith only [hGate,hq]
  have hW : 2 ≤ W := by
    have H : (2:ℝ) ≤ 1/u := (le_div_iff₀ hu).2 (by linarith only [huSmall])
    exact H.trans hWu
  have hTW : T*(q/2)^2=W^2 := by unfold W; rw [mul_pow,Real.sq_sqrt hTpos.le]
  have hsW : 4 ≤ T*(q/2)^2 := by
    rw [hTW]
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hW 2
    norm_num at H
    exact H
  have hTq₂ : 1 ≤ T*q^2 := by nlinarith only [hsW]
  have hTq : 10 ≤ T*q := by
    have H := mul_le_mul_of_nonneg_left (show q ≤ 1 by linarith only [hq₀]) (show 0 ≤ T*q by positivity)
    nlinarith only [H,hsW]
  have hLog32 : 32*Real.log T ≤ T*q^2 := by linarith only [hBand,hLog₀]
  have hPow (C : ℝ) (hC : 0 ≤ C) (j : ℕ) (hj : 1 ≤ j) : C/w^j ≤ C*u := by
    have J' : 1/w^j ≤ u := (div_le_div_of_nonneg_left zero_le_one hw₀
      (by simpa only [pow_one] using pow_le_pow_right₀ hw hj)).trans hInv
    refine (show C/w^j=C*(1/w^j) by ring).le.trans (mul_le_mul_of_nonneg_left J' hC)
  have hPowT (C : ℝ) (hC : 0 ≤ C) (j : ℕ) (hj : 1 ≤ j) : C/T^j ≤ C*u := by
    have J' : 1/T^j ≤ u := (div_le_div_of_nonneg_left zero_le_one hTpos
      (by simpa only [pow_one] using pow_le_pow_right₀ hT hj)).trans hTi
    exact (show C/T^j=C*(1/T^j) by ring).le.trans (mul_le_mul_of_nonneg_left J' hC)
  have hLow : w^12 ≤ T*q := by
    have H := mul_le_mul_of_nonneg_left (show 1 ≤ Real.sqrt T*q by unfold W at hW; linarith only [hW]) (Real.sqrt_nonneg T)
    rw [show Real.sqrt T*(Real.sqrt T*q)=T*q by rw [← mul_assoc,← pow_two,Real.sq_sqrt hTpos.le],mul_one,hSqrt] at H
    exact H
  have hUp' : w^8*q ≤ U := by
    apply (pow_le_pow_iff_left₀ (by positivity) hU (by decide : (3:ℕ)≠0)).1
    rw [mul_pow,← pow_mul,show (8:ℕ)*3=24 by decide,hwT]
    exact hUp
  have hDrift : |b|/q ≤ Cb/w^6 := R43_matched_drift_power_budget b Sb N T q w hSb hTerm hw hwT hq hLow hbN
  have hDrift' : |b|/q ≤ Cb*u := hDrift.trans (hPow Cb hCb 6 (by decide))
  have hBsmall : b ≤ 1 := by
    have H := (div_le_iff₀ hq).1 hDrift'
    have Hu := hArr Cb (by simp [Ls]) (1/2) (by simp [Rs])
    have HH := mul_le_mul Hu (show q ≤ 1 by linarith only [hq₀]) hq.le (by norm_num)
    rw [abs_of_nonneg hb] at H
    linarith only [H,HH]
  have hB' : b ≤ Cb*u := by
    have H := (div_le_iff₀ hq).1 hDrift'
    rw [abs_of_nonneg hb] at H
    exact H.trans (by
      have H' := mul_le_mul_of_nonneg_left (show q ≤ 1 by linarith only [hq₀]) (show 0 ≤ Cb*u by positivity)
      linarith only [H'])
  have hMeanL : μ-actionMean a ≤ (Λ*Cb)*u := by
    have H := mul_le_mul_of_nonneg_right hBsmall hb
    have H' := mul_le_mul_of_nonneg_left hB' hΛ
    have HH := mul_le_mul_of_nonneg_left H hΛ
    unfold g at hFloor
    nlinarith only [hFloor,H',HH]
  have hAnear : |a-μ| ≤ Ca*u := by
    rw [abs_of_nonpos (sub_nonpos.mpr haμ)]
    unfold Ca b at *
    nlinarith only [hB',hMeanL]
  have hNear : |a-μ| ≤ ρ := hAnear.trans (hArr Ca (by simp [Ls]) ρ (by simp [Rs]))
  have hMean : μ-R36_farMeanBudget ρ/2 ≤ actionMean a := by
    have H := hMeanL.trans (hArr (Λ*Cb) (by simp [Ls]) (R36_farMeanBudget ρ/2) (by simp [Rs]))
    linarith only [H]
  have hDriftSmall : |b|/q ≤ h/2 := hDrift'.trans (hArr Cb (by simp [Ls]) (h/2) (by simp [Rs]))
  let dPhase := 2*Cb*u
  have hdPhase : 0 ≤ dPhase := by unfold dPhase; positivity
  have hTr : |actionMean a-ℓ| ≤ dPhase*q := by
    have H := (div_le_iff₀ hq).1 hDrift'
    have ee : actionMean a-ℓ=2*b := by unfold ℓ; ring
    rw [ee,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    unfold dPhase
    nlinarith only [H]
  have hPhase : 4*(86*q+dPhase) ≤ h := by
    have H := hArr Cp (by simp [Ls]) h (by simp [Rs])
    unfold Cp dPhase at *
    nlinarith only [H,hqSmall]
  have hTrC : |actionMean a-ℓ| ≤ (q/2)/z := by
    have H := (div_le_iff₀ hq).1 hDrift
    have ez : z=w^2 := hz
    have hC : 4*Cb/w^4 ≤ 1 := (hPow (4*Cb) (by positivity) 4 (by decide)).trans
      ((hArr (4*Cb) (by simp [Ls]) (1/2) (by simp [Rs])).trans (by norm_num))
    have H' := (div_le_iff₀ (show 0<w^4 by positivity)).1 hC
    have hR : 2*(Cb/w^6*q) ≤ (q/2)/z := by
      rw [ez]
      apply (le_div_iff₀ (show 0<w^2 by positivity)).2
      have J := mul_le_mul_of_nonneg_right H' (show 0 ≤ q/(2*w^4) by positivity)
      convert J using 1 <;> field_simp [hw₀.ne'] <;> ring
    have ee : actionMean a-ℓ=2*b := by unfold ℓ; ring
    rw [ee,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans hR
  let P := α*(actionP a/8)
  have hP : 0<P := by unfold P; positivity [actionP_pos a]
  have hP' : P ≤ P₀ := by
    unfold P P₀
    have H := mul_le_mul_of_nonneg_left (actionP_le_one a) (by positivity : 0 ≤ α/8)
    linarith only [H]
  have hSratio : |s t|/P ≤ S₀ := by
    rw [abs_of_nonneg hs]
    have H : actionP 3 ≤ actionP a := by
      unfold actionP
      exact inv_anti₀ (by positivity) (add_le_add (le_refl 1) (Real.exp_le_exp.mpr ha₃))
    have J : α*(actionP 3/8) ≤ P := by
      unfold P
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H (by norm_num)) hα₀.le
    exact (div_le_div_of_nonneg_right (hMon.trans hSrc) hP.le).trans
      (div_le_div_of_nonneg_left hSs (by positivity [actionP_pos 3]) J)
  have hv : 0<tiltedVariance a (-q) := tiltedVariance_pos _ _ (by linarith only [hq])
  have hvU : tiltedVariance a (-q) ≤ 10 := R43_negative_saddle_variance_ceiling a q hq.le hsc'
  have hPh : |y-ℓ| ≤ D*q := by
    have J := R43_contact_phase_geometry a q ℓ dPhase (by simpa only [abs_of_nonneg ha] using ha₃)
      hq hq₁ hdPhase hTr
    have J' : |(y-ℓ)/(tiltedVariance a (-q)*q)| ≤ 2 := by
      have J' := J.trans (hPhase.trans (by linarith only [hh₁] : h ≤ 1))
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp J').1],by linarith only [(abs_le.mp J').2]⟩
    rw [abs_div,abs_of_pos (mul_pos hv hq)] at J'
    have H := (div_le_iff₀ (mul_pos hv hq)).1 J'
    have HH := mul_le_mul_of_nonneg_right hvU hq.le
    unfold D
    linarith only [H,HH]
  have hClock' : |s t-s (t+1)| ≤ Δ/w^3 := by
    have H := R43_predecessor_window_clock_bounds T 0 SΔ q U 0 (s t-s (t+1)) hT
      (by norm_num) hSΔ hq hU (by norm_num) hClock (by unfold W at hW; linarith only [hW]) hUp
    exact H.2.1
  by_cases hAct : 0 < R43_earlyGap a ℓ α μ g s N (t+1) r
  swap
  · exact R43_early_clip_of_gap_step a ℓ α μ g c s ha hμ hN (by unfold t; omega) r hc
      (fun h => (hAct h).elim)
  let Q := R41_poissonPotential a ℓ α s (t+1) r/R43_trueDeficit a N (t+1) r
  let f := R41_referenceDensity a (t+1) r
  let G := R43_earlyLinearGap a ℓ α μ g s N t
  obtain ⟨_,hQ₀,hQ₁,hFloor'⟩ := R43_current_active_gap_controls a μ ℓ α g r N (t+1) s ha hα₀.le hN
    (hs.trans hMon) (sub_nonneg.mpr hFloor) hAct
  let σ := 1-Q
  let k := T*tiltedVariance a (-q)*q^2
  let d := if (1/2:ℝ) ≤ Q then Q/k else 0
  let H := H₀/(T*(q/2)^2)
  let δ := B/w^3
  let p := (3/2:ℝ)*q
  let nq := 1/((N:ℝ)*(q/2))
  let J := 1/T+p+nq+1/(T*(q/2)^2)+1/W
  let E := 129*(C₂/W+H+p+nq)+2*(C₀*J+C₁*(1/W+H)*(1+1/W)+12*(M/z))+40/(T*(q/2)^2)
  let Y := 129*(D₀/W+H+p+nq+D₁/W)+
      (3*P*(2*D+1)*q+P*D₂*Real.log T/τ)+
      (2*P/(T*(q/2))+P*D₂*Real.log T/(τ^2*(q/2)))+
      P*D₂*Real.log T/(τ^3*(q/2)^2)
  have hσ : 0 ≤ σ := sub_nonneg.mpr hQ₁
  have hσ' : σ ≤ 1 := by unfold σ; linarith only [hQ₀]
  obtain ⟨hδ,hH,hJ,hE,hY⟩ := R43_early_band_window_scalar_rates T N q τ w z u B C₀ C₁ C₂ M D₀ D₁ D₂ P P₀ D H₀
    hT (by exact_mod_cast hN) hq hτ hw (by unfold z; positivity) hu.le hu₁ hB hC₀ hC₁ hC₂ hM.le hD₀ hD₁ hD₂
    hP.le hP' hD hH₀ hInv hqSmall hTi hZi hNi hQi hQi' hWInv hLn hLn₂ hLn₃
  change δ ≤ B*u at hδ
  change H ≤ H₀*u at hH
  change J ≤ (11/2)*u at hJ
  change E ≤ K₁*u at hE
  change Y ≤ K₂*u at hY
  have hHhalf : H ≤ 1/2 := hH.trans (hArr H₀ (by simp [Ls]) (1/2) (by simp [Rs]))
  have hδ₈ : δ ≤ 1/8 := hδ.trans ((hArr B (by simp [Ls]) h (by simp [Rs])).trans hh₁.le)
  have hMNow : R43_earlyMillsConst/(((t+1:ℕ):ℝ)*q^2) ≤ 1/2 := by
    have J : T ≤ ((t+1:ℕ):ℝ) := by unfold T; exact_mod_cast (show t ≤ t+1 by omega)
    have J' := mul_le_mul J (pow_le_pow_left₀ (by positivity : 0 ≤ q/2) (show q/2 ≤ q by linarith only [hq]) 2)
      (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_left hH₀ (by positivity) J').trans hHhalf
  have hf : 0<f := (R43_all_left_predecessor_reference_envelope a μ q 0 N n ha hμ hN hq hq₁ hGate₁ hsc'
    hCut hSkew hErr).1
  have hLLog : Real.log T ≤ 24*w := by
    have H := Real.log_le_rpow_div hTpos.le (show (0:ℝ)<1/24 by norm_num)
    change Real.log T ≤ w/(1/24) at H
    linarith only [H]
  let Lw := 128*Real.log T
  have hLw : 0 ≤ Lw := by unfold Lw; positivity
  have hLw' : Lw+5 ≤ K*w := by unfold Lw K; linarith only [hLLog,hw]
  have h4K : 4*K ≤ w^11 := by
    have H : 4*K ≤ w := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    exact H.trans (by simpa only [pow_one] using pow_le_pow_right₀ hw (by decide : (1:ℕ)≤11))
  have h8M : 8*M ≤ z := by
    have H : 8*M ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have hZ : z=w^2 := hz
    rw [hZ]
    exact H.trans (by simpa only [pow_one] using pow_le_pow_right₀ hw (by decide : (1:ℕ)≤2))
  have hCsp (hC : (1/2:ℝ) ≤ Q) : |actionMean a-ℓ| ≤ (q/2)/z ∧ 0<P ∧ |s t|/P ≤ S₀ ∧
      l^3 ≤ T*q^3 ∧ 8*M ≤ z ∧ 19*(E+2*δ)+46*δ ≤ h := by
    have hHarm : Ccontact/w^7 ≤ 1/32 :=
      (hPow Ccontact hCcontact 7 (by decide)).trans (hArr Ccontact (by simp [Ls]) (1/32) (by simp [Rs]))
    have hCL : l^3 ≤ T*q^3 := Hcontact a μ q ℓ α N n s hN ha hμ hq hq₁ hsc' hGate hCut hSkew hErr
      hf hP.le hP' hSrc hPh hMNow hC hUp' hHarm
    have HH := hArr (19*(K₁+2*B)+46*B) (by simp [Ls]) h (by simp [Rs])
    exact ⟨hTrC,hP,hSratio,hCL,h8M,by nlinarith only [HH,hE,hδ]⟩
  have hNsp (_ : Q<1/2) : D₃*J ≤ 1 ∧ 18*Y+23*δ ≤ h := by
    have HH := hArr ((11/2)*D₃) (by simp [Ls]) (1/2) (by simp [Rs])
    have J' := mul_le_mul_of_nonneg_left hJ hD₃
    have HK := hArr (18*K₂+23*B) (by simp [Ls]) h (by simp [Rs])
    exact ⟨by nlinarith only [HH,J'],by nlinarith only [HK,hY,hδ]⟩
  obtain ⟨_,hd,hHpos,hJets⟩ := Hwin a μ q ℓ α g Lw h N n s hN hn ha hμ hq hq₀ hsc hg hCut hSkew hErr
    hLw hLw' hP.le hP' hs hQ₀ hQ₁ hW hHhalf hδ₈ h4K hUp hPh hClock' hCsp hNsp hh.le
    (by linarith only [hh₁])
  have hk : 1 ≤ k := by
    have hv' : 1/2 ≤ tiltedVariance a (-q) := R36_signed_saddle_variance_half a (-q)
      (by simpa only [abs_neg,abs_of_pos hq] using hq₁)
    have HH : 16 ≤ T*q^2 := by nlinarith only [hsW]
    have H := mul_le_mul hv' HH (by norm_num) (by positivity)
    unfold k
    nlinarith only [H]
  obtain ⟨hHl,hHu⟩ := R43_current_contact_or_noncontact_slope T q (tiltedVariance a (-q)) Q U
    hTpos hq (by linarith only [hq₀]) hv hvU hQ₀ hQ₁ hU hUp hk
  have hHlo : (4/3)*c₀*q ≤ σ+d := by
    have e₀ : (4/3)*c₀*q=q/(20*(U^3+1)) := by unfold c₀; field_simp [show 0<U^3+1 by positivity] <;> ring
    exact e₀.le.trans hHl
  have hdSmall : d ≤ h := by
    unfold d
    split_ifs with hC
    · have hk₀ : 0<k := by linarith only [hk]
      have hv' : 1/2 ≤ tiltedVariance a (-q) := R36_signed_saddle_variance_half a (-q)
        (by simpa only [abs_neg,abs_of_pos hq] using hq₁)
      have hK' : T*(q/2)^2 ≤ k := by
        have H := mul_le_mul_of_nonneg_left hv' (show 0 ≤ T*q^2 by positivity)
        unfold k
        nlinarith only [H,show 0 ≤ T*q^2 by positivity]
      refine ((div_le_div_of_nonneg_right hQ₁ hk₀.le).trans
        ((div_le_div_of_nonneg_left zero_le_one (by positivity) hK').trans hQi)).trans ?_
      exact (by simpa only [one_mul] using hArr 1 (by simp [Ls]) h (by simp [Rs]))
    · exact hh.le
  have hPhD : |y-ℓ| ≤ D := hPh.trans (by
    have H := mul_le_mul_of_nonneg_left (show q ≤ 1 by linarith only [hq₀]) hD
    linarith only [H])
  have hTail (u : ℝ) (hu' : 0 ≤ u) := HTail a μ q ℓ α g u Lw N n s ha hμ hN hn hq hq₁ hu' hLw hGate hsc'
    hCut hSkew hErr hP.le hP' hs (hMon.trans hSrc) hPhD hTq₂ hMNow (sub_nonneg.mpr hFloor) hFloor'
  have hLARGE : μ+ρ ≤ Lw := by
    have H : (17:ℝ) ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hTime)
    have H' := Real.log_le_log (Real.exp_pos 1) ((Real.exp_one_lt_three.le.trans (by norm_num : (3:ℝ)≤17)).trans H)
    rw [Real.log_exp] at H'
    unfold Lw
    linarith only [hμ₂,hρ₁,H']
  let Em := 15200*R41_doobMomentPolyConst*q+(Ct+8*R41_doobMomentPolyConst*(10*Ct+1788))/(c₀*T^14)
  have hEm₀ : 0 ≤ Em := by unfold Em; positivity [R41_doobMomentPolyConst_pos]
  have hEm : Em ≤ Cm*u := by
    let x := (Ct+8*R41_doobMomentPolyConst*(10*Ct+1788))/c₀
    have H := hPowT x (by unfold x; positivity [R41_doobMomentPolyConst_pos]) 14 (by decide)
    have H' := mul_le_mul_of_nonneg_left hqSmall (show 0 ≤ 15200*R41_doobMomentPolyConst by positivity [R41_doobMomentPolyConst_pos])
    have e₀ : x/T^14=(Ct+8*R41_doobMomentPolyConst*(10*Ct+1788))/(c₀*T^14) := by unfold x; rw [div_div]
    rw [e₀] at H
    unfold Em Cm x at *
    nlinarith only [H,H']
  have hEm' : Em ≤ Cm := hEm.trans (by
    have H := mul_le_mul_of_nonneg_left hu₁ hCm
    linarith only [H])
  have hEn : 8*(Em+120)*q ≤ h := by
    have H := mul_le_mul hEm' hqSmall hq.le hCm
    have H' := mul_le_mul_of_nonneg_left hqSmall (show (0:ℝ) ≤ 120 by norm_num)
    have K' := hArr (8*(Cm+120)) (by simp [Ls]) h (by simp [Rs])
    nlinarith only [H,H',K']
  have hEf : 4*(Em+60)*q ≤ R36_farMeanBudget ρ := by
    have H := mul_le_mul hEm' hqSmall hq.le hCm
    have H' := mul_le_mul_of_nonneg_left hqSmall (show (0:ℝ) ≤ 60 by norm_num)
    have K' := hArr (4*(Cm+60)) (by simp [Ls]) (R36_farMeanBudget ρ) (by simp [Rs])
    nlinarith only [H,H',K']
  let Gsrc := actionP a*(tiltedVariance a (-q))^2/8
  let Gloss := R43_matchedActionCoefficient a
  have hGloss : Gloss ≤ A+h := by
    have H := HLoss a (hAnear.trans (hArr Ca (by simp [Ls]) ρ₁ (by simp [Rs])))
    exact (abs_le.mp H).2 |> fun H => by unfold Gloss A; linarith only [H]
  have hGsrc : A-h ≤ Gsrc := by
    have H := HSrc a q (by simpa only [abs_of_nonneg ha] using ha₃) hsc' hq.le hq₁
      (hAnear.trans (hArr Ca (by simp [Ls]) ρ₂ (by simp [Rs])))
      (hqSmall.trans (by simpa only [one_mul] using hArr 1 (by simp [Ls]) ρ₂ (by simp [Rs])))
    unfold A Gsrc
    linarith only [(abs_le.mp H).1]
  let loss := Gloss*(1+h)/(1-h)*(((1+2*h)^2/(1-2*h))*(σ+12*d))+
    2*actionP a*(1+1/h)*(h/2+Em)^2/(1-h)
  have hloss : ∀ c≥0, (∫ z,G (r-z) ∂incrementLaw a)-(∫ z,G (r-z) ∂incrementLaw c) ≤ loss*(f*q^2) := by
    intro c hc
    have H := R43_actual_window_to_action_loss a ℓ α μ g r T q f σ d h Ct c₀ h h (h/2) ρ s
      hN (by omega) ha ha₃ hμ hT hq (by linarith only [hq₀]) hf hTq₂ hσ hd hHu hc₀ hHlo
      hh.le (by linarith only [hh₁]) hCt hh hh' hh (by positivity) hρ hρ₁ hρ₀ HR
      hNear hLARGE hMean hDriftSmall hEn hEf hJets (hTail 0 le_rfl).1 (fun c hc => (hTail c hc).2) c hc
    change (∫ z,G (r-z) ∂incrementLaw a)-(∫ z,G (r-z) ∂incrementLaw c) ≤
      ((actionP a*(1+h)*(tiltedVariance a 0+(actionMean a-a)^2)^2/(8*(1-h)))*
        (((1+2*h)^2/(1-2*h))*(σ+12*d)) + 2*actionP a*(1+1/h)*(h/2+Em)^2/(1-h))*(f*q^2) at H
    have hp : 0<1-h := by linarith only [hh']
    have e₀ : actionP a*(1+h)*(tiltedVariance a 0+(actionMean a-a)^2)^2/(8*(1-h))=
        Gloss*(1+h)/(1-h) := by
      unfold Gloss R43_matchedActionCoefficient
      field_simp [hp.ne'] <;> ring
    rw [e₀] at H
    exact H
  have hBrem : Br/T^7 ≤ R41_zeroTiltFloorConst/2 := (hPowT Br hBr 7 (by decide)).trans
    (hArr Br (by simp [Ls]) (R41_zeroTiltFloorConst/2) (by simp [Rs]))
  have hRem : Cr/T^5 ≤ h := (hPowT Cr hCr 5 (by decide)).trans (hArr Cr (by simp [Ls]) h (by simp [Rs]))
  have hSpend := R43_strict_phase_spend_monotone A α h σ d h (actionP a) Gsrc Gloss (h/2+Em) (Cr/T^5)
    (4*(86*q+dPhase)) hA hα₀.le hh hh₁ hhA hσ hσ' hd hdSmall hh.le le_rfl
    (actionP_pos a).le (actionP_le_one a) (by unfold Gloss R43_matchedActionCoefficient; positivity [actionP_pos a])
    hGloss hGsrc (by positivity) (by
      have H := hEm.trans (hArr Cm (by simp [Ls]) (h/2) (by simp [Rs]))
      linarith only [H])
    hRem (by positivity) hPhase hSp.le
  exact HClip a μ q ℓ α g dPhase loss N n s hN hn ha hμ hq hq₁ hGate₁ hsc' hCut hSkew hErr
    hP.le hP' hs (hMon.trans hSrc) hMon (sub_nonneg.mpr hFloor) hPhD hdPhase hTr
    (hPhase.trans hh'.le) hTq₂ hTq hLog32 hBrem hSpend hloss c hc

#print axioms R43_early_left_band_matched
end StrongMaximalEndpoint
