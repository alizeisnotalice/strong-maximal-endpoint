import StrongMaximal.ChangedActionR43WindowJetBudgetMajorants
import StrongMaximal.ChangedActionR43PredecessorNoncontact

namespace StrongMaximalEndpoint
open Set

set_option maxHeartbeats 26500000 in
/-- Populate the real common-scale short-window jet hypotheses from
actual predecessor geometry and analytic rate theorems. The remaining
gates are scalar and depend only on the current state and time. -/
theorem R43_uniform_physical_short_window
    (K D U S P₀ l S₀ : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D) (hU : 0 ≤ U) (hS : 0 ≤ S)
    (hP₀ : 0 ≤ P₀) (hl : 0<l) (hS₀ : 0 ≤ S₀) :
    ∃ B C₀ C₁ C₂ M D₀ D₁ D₂ D₃ : ℝ,
      0 ≤ B ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < M ∧
      0 ≤ D₀ ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ 0 ≤ D₃ ∧
      ∀ (a μ q ℓ α κ L ε : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0<N → 0<n → 0 ≤ a → μ=1+Real.exp (-μ) → 0<q → q ≤ 1/48 →
      |(1+(3/2)*q)*a| ≤ 3 → 2*(1+(3/2)*q) ≤ (N:ℝ)*(q/2) →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let τ := Real.sqrt (n:ℝ)
      let w := T^((1:ℝ)/24)
      let z := T^((1:ℝ)/12)
      let y := saddleMean a (-q)
      let R := ((t+1:ℕ):ℝ)*y
      let f := R41_referenceDensity a (t+1) R
      let P := α*(actionP a/8)
      let Q := R41_poissonPotential a ℓ α s (t+1) R/R43_trueDeficit a N (t+1) R
      let k := T*tiltedVariance a (-q)*q^2
      let δ := B/w^3
      let W := Real.sqrt T*(q/2)
      let H := R43_earlyMillsConst/(T*(q/2)^2)
      let p := (3/2:ℝ)*q
      let Nq := 1/((N:ℝ)*(q/2))
      let I := 1/T+p+Nq+1/(T*(q/2)^2)+1/W
      let E := 129*(C₂/W+H+p+Nq)+
        2*(C₀*I+C₁*(1/W+H)*(1+1/W)+12*(M/z))+40/(T*(q/2)^2)
      let Y := 129*(D₀/W+H+p+Nq+D₁/W)+
        (3*P*(2*D+1)*q+P*D₂*Real.log T/τ)+
        (2*P/(T*(q/2))+P*D₂*Real.log T/(τ^2*(q/2)))+
        P*D₂*Real.log T/(τ^3*(q/2)^2)
      let Kc := if (1/2:ℝ) ≤ Q then Q/k else 0
      let σ := 1-Q
      let G := R43_earlyLinearGap a ℓ α μ κ s N t
      0 ≤ L → L+5 ≤ K*w → 0 ≤ P → P ≤ P₀ → 0 ≤ s t → 0 ≤ Q → Q ≤ 1 →
      2 ≤ W → H ≤ 1/2 → δ ≤ 1/8 → 4*K ≤ w^11 → T*q^3 ≤ U^3 →
      |y-ℓ| ≤ D*q → |s t-s (t+1)| ≤ S/w^3 →
      ((1/2:ℝ) ≤ Q → |actionMean a-ℓ| ≤ (q/2)/z ∧ 0<P ∧ |s t|/P ≤ S₀ ∧
        l^3 ≤ T*q^3 ∧ 8*M ≤ z ∧ 19*(E+2*δ)+46*δ ≤ ε) →
      (Q < 1/2 → D₃*I ≤ 1 ∧ 18*Y+23*δ ≤ ε) →
      0 ≤ ε → ε ≤ 1/4 →
      0<f ∧ 0 ≤ Kc ∧ 0<σ+Kc ∧
      ∀ v∈Icc (R-L) R, DifferentiableAt ℝ G v ∧ DifferentiableAt ℝ (deriv G) v ∧
        |deriv G v/f-(σ+3*Kc)| ≤ ε*(σ+Kc) ∧
        |deriv (deriv G) v/(q*f)-(σ+6*Kc)| ≤ ε*(σ+Kc) ∧
        (∃ Z, HasDerivAt (deriv (deriv G)) Z v ∧ |Z/(q^2*f)| ≤ 1400*(σ+Kc)) := by
  obtain ⟨B,hB,HGeo⟩ := R43_actual_predecessor_window_geometry K D U S P₀ hK hD hU hS hP₀
  obtain ⟨C₀,C₁,C₂,M,hC₀,hC₁,hC₂,hM,HC⟩ := R43_uniform_predecessor_contact_buffers (l/2) ((3/2)*U) S₀
    (by positivity) (by positivity) hS₀
  obtain ⟨D₀,D₁,D₂,hD₀,hD₁,hD₂,HN⟩ := R43_predecessor_noncontact_gap_rates
  obtain ⟨D₃,hD₃,HD⟩ := R43_actual_contact_deficit_slope_rates
  refine ⟨B,C₀,C₁,C₂,M,D₀,D₁,D₂,D₃,hB,hC₀,hC₁,hC₂,hM,hD₀,hD₁,hD₂,hD₃,?_⟩
  intro a μ q ℓ α κ L ε N n s hN hn ha hμ hq hq₀ hsc hGate hCut hSkew hErr
    t T τ w z y R f P Q k δ W H p Nq I E Y Kc σ G
    hL hWin hP hP' hs hQ₀ hQ₁ hW hH hδ hK' hUp hPh hΔ hC hNC hε hε'
  have hT : 1 ≤ T := by unfold T t; exact_mod_cast (show 1 ≤ n+16 by omega)
  have hT₀ : 0<T := by linarith only [hT]
  have hn₀ : 0 < (N:ℝ) := by exact_mod_cast hN
  have hτ : 0<τ := by unfold τ; positivity
  have hz : 0<z := by unfold z; positivity
  have hMills : 0 ≤ R43_earlyMillsConst := by
    unfold R43_earlyMillsConst R41_centerConst R41_densityConst
    positivity [halfNormalFloor_pos,Real.pi_pos]
  have hδ₀ : 0 ≤ δ := by unfold δ w; positivity
  have hw : 1 ≤ w := Real.one_le_rpow hT (by norm_num)
  have hq₁ : q ≤ 1/12 := hq₀.trans (by norm_num)
  have ha' : a ≤ 3 := by
    have H' := (abs_le.mp hsc).2
    nlinarith only [H',mul_nonneg ha hq.le]
  have hY₀ : |y| ≤ 5 := R36_signed_saddle_abs_le_five a (-q) ha ha' (by linarith only [hq])
  have hW₀ : 4 ≤ Real.sqrt T*q := by unfold W at hW; linarith only [hW]
  have hν : 1/2 ≤ tiltedVariance a (-q) := R36_signed_saddle_variance_half a (-q)
    (by simpa only [abs_neg,abs_of_pos hq] using hq₁)
  have hk : 1 ≤ k := by
    have H' := pow_le_pow_left₀ (show (0:ℝ) ≤ 4 by norm_num) hW₀ 2
    rw [mul_pow,Real.sq_sqrt hT₀.le] at H'
    have H'' := mul_le_mul hν H' (by norm_num) (by positivity)
    unfold k
    nlinarith only [H'']
  have hk₀ : 0<k := by linarith only [hk]
  have ⟨_,_,hLow,hUp'⟩ := R43_predecessor_window_clock_bounds T 0 0 q U 0 0 hT
    (by norm_num) (by norm_num) hq hU (by norm_num) (by norm_num) (by linarith only [hW₀]) hUp
  change w^12 ≤ T*q at hLow
  change w^8*q ≤ U at hUp'
  have hMnow : R43_earlyMillsConst/(((t+1:ℕ):ℝ)*q^2) ≤ 1/2 := by
    have H' : T ≤ ((t+1:ℕ):ℝ) := by unfold T; exact_mod_cast (show t ≤ t+1 by omega)
    have H'' : T*(q/2)^2 ≤ ((t+1:ℕ):ℝ)*q^2 :=
      mul_le_mul H' (pow_le_pow_left₀ (by positivity : 0 ≤ q/2) (by linarith only [hq]) 2)
        (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_left hMills (by positivity) H'').trans hH
  have hr (v : ℝ) (hv : v∈Icc (R-L) R) : |v-T*y| ≤ K*w := by
    have H' : R=T*y+y := by unfold R T; push_cast; ring
    have hD' : |v-R| ≤ L := by
      have h₁ : R-L ≤ v := hv.1
      have h₂ : v ≤ R := hv.2
      exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂,hL]⟩
    have e : v-T*y=(v-R)+y := by rw [H']; ring
    rw [e]
    exact (abs_add_le _ _).trans ((add_le_add hD' hY₀).trans hWin)
  have allGeo (v : ℝ) (hv : v∈Icc (R-L) R) :=
    HGeo a μ q (v-T*y) ℓ α N n s hN hn ha hμ hq hq₀ hsc hGate hCut hSkew hErr
      hP hP' hs hQ₀ hQ₁ hMnow hδ hK' hLow hUp' (hr v hv) hPh hΔ
  have hf : 0<f := (allGeo R ⟨sub_le_self _ hL,le_rfl⟩).1
  have hσ : 0 ≤ σ := sub_nonneg.mpr hQ₁
  have hd : 0 ≤ Kc := by unfold Kc; split_ifs; exact div_nonneg hQ₀ hk₀.le; exact le_rfl
  have hd' : 0<σ+Kc := by
    unfold Kc
    split_ifs with h
    · have H' : 0<Q/k := by positivity
      linarith only [H',hσ]
    · unfold σ
      linarith only [lt_of_not_ge h]
  refine ⟨hf,hd,hd',?_⟩
  intro v hv
  have Hgeo := allGeo v hv
  have ex : T*y+(v-T*y)=v := by ring
  let x₀ := T*y+(v-T*y)
  let f₀ := R41_referenceDensity a t x₀
  let Q₀ := R41_poissonPotential a ℓ α s t x₀/R43_trueDeficit a N t x₀
  change 0<f ∧ 0<f₀ ∧ 0 ≤ Q₀ ∧ |Q₀-Q| ≤ δ ∧ |f₀/f-1| ≤ δ ∧
    ∃ β : ℝ, q/2 ≤ β ∧ β ≤ (3/2)*q ∧ x₀=T*saddleMean a (-β) ∧
      |β/q-1| ≤ δ ∧ |(T*tiltedVariance a (-β)*β^2)/k-1| ≤ δ ∧
      |saddleMean a (-β)-ℓ| ≤ (2*D+1)*β ∧
      ((1/2:ℝ) ≤ Q → |Q₀-Q| ≤ δ*(Q/k) ∧
        -(δ*(Q₀/(T*tiltedVariance a (-β)*β^2))) ≤ 1-Q₀) at Hgeo
  dsimp only [f₀,Q₀,x₀] at Hgeo
  rw [ex] at Hgeo
  obtain ⟨_,hfp,hQp,hQdiff,hfd,β,hβL,hβU,hβr,hβrat,hKrat,hβph,hCon⟩ := Hgeo
  let f' := R41_referenceDensity a t v
  let Q' := R41_poissonPotential a ℓ α s t v/R43_trueDeficit a N t v
  let k' := T*tiltedVariance a (-β)*β^2
  change 0<f' at hfp
  change 0 ≤ Q' at hQp
  change |Q'-Q| ≤ δ at hQdiff
  change |f'/f-1| ≤ δ at hfd
  change v=T*saddleMean a (-β) at hβr
  change |k'/k-1| ≤ δ at hKrat
  obtain ⟨hp,hp',hsc',hg',hM',hW',hk'⟩ := R43_own_saddle_base_gates a T q β N R43_earlyMillsConst
    ha hT₀ hn₀.le hq hq₀ hβL hβU hsc hGate hW₀ hMills hH
  have hW'' : 1 ≤ Real.sqrt T*β := (by norm_num : (1:ℝ) ≤ 2).trans hW'
  have Hreg := (R43_actual_linear_gap_jet_product a μ β ℓ α κ N n s hN hn ha hμ hp hp'
    hsc' hg' hCut hSkew hErr hM').1
  change ContDiffAt ℝ 3 (fun u => G (T*saddleMean a (-β)+u)) 0 at Hreg
  rw [← hβr] at Hreg
  by_cases hCon' : (1/2:ℝ) ≤ Q
  · obtain ⟨hTr,hPpos,hSpos,hLo,hBig,hSpend⟩ := hC hCon'
    obtain ⟨hQd,hSign⟩ := hCon hCon'
    obtain ⟨hLo',hUp'',hTr'⟩ := R43_own_saddle_contact_gates T q β l U (actionMean a-ℓ)
      hT₀ hq hl hU hβL hβU hLo hUp hTr
    have hErrC := R43_window_contact_error_majorant a T q β N z R43_earlyMillsConst C₀ C₁ C₂ M
      hT₀ hq hn₀ hz hMills hC₀ hC₁ hC₂ hM.le hβL hβU hp'
    let Uη := 129*(C₂/(Real.sqrt T*β)+R43_earlyMillsConst/(T*β^2)+β+1/((N:ℝ)*β))+
      2*(C₀*(1/T+β+1/((N:ℝ)*β)+1/(T*β^2)+1/(Real.sqrt T*β))+
        C₁*(1/(Real.sqrt T*β)+R43_earlyMillsConst/(T*β^2))*(1+1/(Real.sqrt T*β))+12*(M/z))+
        20/k'
    change Uη ≤ E at hErrC
    have hE₀ : 0 ≤ E := by unfold E H W p Nq I; positivity
    have hη₀ : 0 ≤ Uη := by unfold Uη k'; positivity
    have hE' : E ≤ 1 := by linarith only [hSpend,hδ₀,hε',hE₀]
    have Hjets := HC a μ β ℓ α κ δ N n s hN hn ha hμ hp hp' hsc' hg' hCut hSkew hErr
      hTr' hPpos hSpos hLo' hUp'' hBig hM' hW'' hk'
    try dsimp only at Hjets
    rw [← hβr,add_zero] at Hjets
    obtain ⟨hX,hY,hZ⟩ := Hjets hQp hδ₀ hSign (hErrC.trans hE')
    let J := fun u => G (v+u)
    have hX' : |deriv J 0/f'-(max (1-Q') 0+3*(Q'/k'))| ≤ (E+2*δ)*(max (1-Q') 0+5*(Q'/k')) :=
      hX.trans (mul_le_mul_of_nonneg_right (by linarith only [hErrC]) (by positivity [le_max_right (1-Q') 0]))
    have hY' : |iteratedDeriv 2 J 0/(β*f')-(max (1-Q') 0+6*(Q'/k'))| ≤
        (E+2*δ)*(max (1-Q') 0+12*(Q'/k')) :=
      hY.trans (mul_le_mul_of_nonneg_right (by linarith only [hErrC]) (by positivity [le_max_right (1-Q') 0]))
    have hZ' : |iteratedDeriv 3 J 0/(β^2*f')| ≤ 2*max (1-Q') 0+461*(Q'/k') := by
      have H' := mul_le_mul_of_nonneg_right hδ (show 0 ≤ Q'/k' by positivity)
      nlinarith only [hZ,H',show 0 ≤ Q'/k' by positivity]
    have Hgl := R43_physical_contact_point_glue G v f f' q β Q Q' k k' δ (E+2*δ)
      hf hfp hq hp (by linarith only [hCon']) hQ₁ hk hQp hδ₀ hδ (by positivity)
      (by linarith only [hSpend,hδ₀,hε']) hQd hKrat hfd hβrat Hreg hX' hY' hZ'
    rw [show Kc=Q/k by unfold Kc; rw [if_pos hCon']]
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Hgl
    have hSpend' := mul_le_mul_of_nonneg_right hSpend (show 0 ≤ σ+Q/k by positivity)
    exact ⟨h₁,h₂,h₃.trans hSpend',h₄.trans hSpend',h₅⟩
  · have hNC' : Q<1/2 := lt_of_not_ge hCon'
    obtain ⟨hSlope,hSpend⟩ := hNC hNC'
    have hQmax := (R43_predecessor_noncontact_margin Q Q' δ hNC'.le (hδ.trans (by norm_num)) hQdiff).1
    have hError := R43_window_noncontact_error_majorant T τ q β N R43_earlyMillsConst D₀ D₁ D₂ P (2*D+1)
      hT hτ hq hn₀ hMills hD₀ hD₁ hD₂ hP (by positivity) hβL hβU
    have hYpos : 0 ≤ Y := by unfold Y H W p Nq; positivity [Real.log_nonneg hT]
    have hY' : Y ≤ 1 := by linarith only [hSpend,hδ₀,hε',hYpos]
    obtain ⟨hWr,hNr,hTr,_,_,_,_⟩ := R43_window_common_reciprocals T τ q β N R43_earlyMillsConst
      hT₀ hτ hq hn₀ hMills hβL
    let hh := fun u => R43_trueDeficit a N t (v+u)/R41_referenceDensity a t (v+u)
    have Hslope := (HD a μ β N n hN ha hμ hp hp' hsc' hg' hCut hSkew hErr hM').2
    change |(T*tiltedVariance a (-β))*β*
      deriv (fun u => R43_trueDeficit a N t (T*saddleMean a (-β)+u)/R41_referenceDensity a t (T*saddleMean a (-β)+u)) 0/
      (R43_trueDeficit a N t (T*saddleMean a (-β)+0)/R41_referenceDensity a t (T*saddleMean a (-β)+0))-1| ≤ _ at Hslope
    rw [← hβr] at Hslope
    have Hslope' : |(T*tiltedVariance a (-β))*β*deriv hh 0/hh 0-1| ≤ 1 := by
      refine Hslope.trans ?_
      have H' := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (1/T)) hβU) hNr) hTr) hWr) hD₃
      exact H'.trans hSlope
    have Hjets := HN a μ β ℓ α κ (2*D+1) N n s hN hn ha hμ hp hp' hsc' hg' hCut hSkew hErr
      hP (by positivity) hβph hM' hW''
    try dsimp only at Hjets
    rw [← hβr] at Hjets
    simp only [add_zero] at Hjets
    obtain ⟨hX,hY,hZ⟩ := Hjets (by simpa only [hh,add_zero] using Hslope') hQp hQmax (hError.trans hY')
    let J := fun u => G (v+u)
    have hX' : |deriv J 0/f'-(1-Q')| ≤ 5*Y :=
      hX.trans (mul_le_mul_of_nonneg_left hError (by norm_num))
    have hY'' : |iteratedDeriv 2 J 0/(β*f')-(1-Q')| ≤ 9*Y :=
      hY.trans (mul_le_mul_of_nonneg_left hError (by norm_num))
    have Hgl := R43_physical_noncontact_point_glue G v f f' q β Q Q' δ Y
      hf hfp hq hp hNC'.le hδ₀ hδ hYpos (by linarith only [hSpend,hδ₀,hε'])
      hQdiff hfd hβrat Hreg hX' hY'' hZ
    rw [show Kc=0 by unfold Kc; rw [if_neg hCon']]
    simp only [mul_zero,add_zero]
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Hgl
    have hSpend' := mul_le_mul_of_nonneg_right hSpend hσ
    exact ⟨h₁,h₂,h₃.trans hSpend',h₄.trans hSpend',h₅⟩

#print axioms R43_uniform_physical_short_window
end StrongMaximalEndpoint
