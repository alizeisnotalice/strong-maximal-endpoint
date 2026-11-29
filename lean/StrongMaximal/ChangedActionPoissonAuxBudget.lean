import StrongMaximal.ChangedActionPoissonAuxJetRatio

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

noncomputable def R41_actualAuxiliaryRatio (a : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  let r := ((n+16:ℕ):ℝ)*saddleMean a θ
  R36_actualPairFullDensity a (n+13) r / R41_referenceDensity a (n+16) r

noncomputable def R41_auxiliaryRatioComplex (a : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  let g := (actualCenteredTiltedDensity a θ (n+15) 0:ℂ)
  R41_auxPrefactor₁ θ*((R41_auxPhysicalDensity a θ (n+17) (n+16) (n+16) 0 0:ℂ)/g) +
    R41_auxPrefactor₂ a θ*((R41_auxPhysicalDensity a θ (n+15) (n+14) (n+16) a 0:ℂ)/g)

theorem R41_actualAuxiliaryRatio_eq (a θ : ℝ) (n : ℕ) (ha0 : 0 ≤ a) (hθ : θ < 1) :
    (R41_actualAuxiliaryRatio a n θ:ℂ) = R41_auxiliaryRatioComplex a n θ := by
  have hY : 0 < saddleMean a θ := by
    unfold saddleMean
    have h := tiltedActionP_nonneg a θ
    have h' := sub_pos.mpr hθ
    positivity
  have hr : 0 < ((n+13+3:ℕ):ℝ)*saddleMean a θ := by positivity
  have e := R41_auxiliary_ratio_physical a θ (n+13) hθ hr
  simp only [show n+13+3=n+16 by omega,show n+13+2=n+15 by omega,
    show n+13+4=n+17 by omega,show n+13+1=n+14 by omega] at e
  rw [R41_actualAuxiliaryRatio]
  rw [e]
  unfold R41_auxiliaryRatioComplex R41_auxPrefactor₁ R41_auxPrefactor₂
  push_cast
  rfl

/-- Uniform tilt derivatives of the actual R36 auxiliary coefficient C_t/t
at the saddlepoint, without using a Bernoulli-factor inverse. -/
theorem R41_actualAuxiliaryRatio_jet_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ : ℝ) (n j : ℕ),
      0 ≤ a → |a| ≤ 3 → 0 < θ → θ < 1/12 → 0 < n → j ≤ 3 →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      ContDiffAt ℝ 3 (R41_actualAuxiliaryRatio a n) θ ∧
      |iteratedDeriv j (R41_actualAuxiliaryRatio a n) θ| ≤ C := by
  obtain ⟨A,hA,hAux⟩ := R41_auxPhysicalDensity_center_jets
  obtain ⟨B,hB,hDen⟩ := R41_actualCenteredDensity_mixed_direct_bound 0 (by decide)
  obtain ⟨P,hP,hPr⟩ := R41_auxPrefactors_jets
  let m := halfNormalFloor/28
  let Q := 8*(2*A)*(max 1 (8*B/m))^3/m
  have hm : 0 < m := div_pos halfNormalFloor_pos (by norm_num)
  have hP0 : 0 ≤ P := by linarith
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨16*P*Q,by positivity,?_⟩
  intro a θ n j ha0 ha h0 h1 hn hj hCut hSkew hErr
  let f₁ := fun η => (R41_auxPhysicalDensity a η (n+17) (n+16) (n+16) 0 0:ℂ)
  let f₂ := fun η => (R41_auxPhysicalDensity a η (n+15) (n+14) (n+16) a 0:ℂ)
  let g := fun η => (actualCenteredTiltedDensity a η (n+15) 0:ℂ)
  let s := Real.sqrt ((n+2:ℕ):ℝ)
  have hs : 0 < s := by unfold s; positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hss : s ≤ 2*Real.sqrt (n:ℝ) := by
    unfold s
    refine (Real.sqrt_le_sqrt (show ((n+2:ℕ):ℝ) ≤ 4*(n:ℝ) by push_cast; linarith)).trans ?_
    rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt 4=2 by norm_num]
  have hTime : n+2+14=n+16 := by omega
  have hAux₁ (k : ℕ) (hk : k≤3) : ContDiffAt ℝ 3 f₁ θ ∧ ‖iteratedDeriv k f₁ θ‖ ≤ A/s := by
    simpa only [f₁,s,show n+2+15=n+17 by omega,hTime] using
      hAux a θ 0 (n+2) (n+16) k ha h0 h1 (by omega) hk (by rw [hTime]; simp)
  have hAux₂ (k : ℕ) (hk : k≤3) : ContDiffAt ℝ 3 f₂ θ ∧ ‖iteratedDeriv k f₂ θ‖ ≤ 2*A/s := by
    obtain ⟨hc,hb⟩ := hAux a θ a n (n+16) k ha h0 h1 hn hk
      (by push_cast; ring_nf; norm_num)
    refine ⟨hc,hb.trans ?_⟩
    apply (div_le_div_iff₀ (by positivity) hs).mpr
    have H := mul_le_mul_of_nonneg_left hss hA
    nlinarith only [H]
  have hG : ContDiffAt ℝ 3 g θ := by
    simpa only [g,show n+2+13=n+15 by omega] using R41_actualDensity_eta_contDiffAt a θ (n+2) 0 ha h0 h1
  have hGJ (k : ℕ) (hk : k≤3) : ‖iteratedDeriv k g θ‖ ≤ B/s := by
    simpa only [g,s,show n+2+13=n+15 by omega,iteratedDeriv_zero,zero_add,pow_one]
      using hDen a θ (n+2) k 0 ha h0 h1 (by omega) hk
  have hfloor : m/s ≤ actualCenteredTiltedDensity a θ (n+15) 0 := by
    simpa only [m,s,show n+2+13=n+15 by omega] using
      R41_actual_center_floor a θ (n+2) ha h0.le h1.le (by omega)
        (by simpa only [hTime] using hCut) (by simpa only [hTime] using hSkew) (by simpa only [hTime] using hErr)
  have hp : 0 < actualCenteredTiltedDensity a θ (n+15) 0 := (div_pos hm hs).trans_le hfloor
  have hF : m/s ≤ ‖g θ‖ := by simpa only [g,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] using hfloor
  let R₁ := fun η => f₁ η/g η
  let R₂ := fun η => f₂ η/g η
  have hb₁ (k : ℕ) (hk : k≤3) : ‖iteratedDeriv k R₁ θ‖ ≤ Q :=
    R41_division_jet_budget (hAux₁ 0 (by decide)).1 hG (by positivity) hB hm hs
      (fun i hi => ((hAux₁ i hi).2).trans (by gcongr; linarith)) hGJ hF k hk
  have hb₂ (k : ℕ) (hk : k≤3) : ‖iteratedDeriv k R₂ θ‖ ≤ Q :=
    R41_division_jet_budget (hAux₂ 0 (by decide)).1 hG (by positivity) hB hm hs
      (fun i hi => (hAux₂ i hi).2) hGJ hF k hk
  have hne : g θ ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hR₁ : ContDiffAt ℝ 3 R₁ θ := R41_division_contDiffAt (hAux₁ 0 (by decide)).1 hG hne
  have hR₂ : ContDiffAt ℝ 3 R₂ θ := R41_division_contDiffAt (hAux₂ 0 (by decide)).1 hG hne
  obtain ⟨hP₁,hP₂,_,_⟩ := hPr a θ 0 ha h0.le h1.le (by decide)
  let F₁ := R41_auxPrefactor₁ * R₁
  let F₂ := R41_auxPrefactor₂ a * R₂
  have hF₁ : ContDiffAt ℝ 3 F₁ θ := hP₁.mul hR₁
  have hF₂ : ContDiffAt ℝ 3 F₂ θ := hP₂.mul hR₂
  have hC : ContDiffAt ℝ 3 (F₁+F₂) θ := hF₁.add hF₂
  have hj' : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have b₁ := R41_iteratedDeriv_mul_budget j (hP₁.of_le hj') (hR₁.of_le hj') hP0 hQ
    (fun i hi => (hPr a θ i ha h0.le h1.le (hi.trans hj)).2.2.1) (fun i hi => hb₁ i (hi.trans hj))
  have b₂ := R41_iteratedDeriv_mul_budget j (hP₂.of_le hj') (hR₂.of_le hj') hP0 hQ
    (fun i hi => (hPr a θ i ha h0.le h1.le (hi.trans hj)).2.2.2) (fun i hi => hb₂ i (hi.trans hj))
  have hJ : ‖iteratedDeriv j (F₁+F₂) θ‖ ≤ 16*P*Q := by
    rw [iteratedDeriv_add (hF₁.of_le hj') (hF₂.of_le hj')]
    have h := (norm_add_le _ _).trans (add_le_add b₁ b₂)
    have h8 : (2:ℝ)^j ≤ 8 := by interval_cases j <;> norm_num
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 hP0) hQ
    linarith only [h,H]
  have hEq : R41_actualAuxiliaryRatio a n =ᶠ[𝓝 θ] (Complex.reCLM ∘ (F₁+F₂)) := by
    filter_upwards [gt_mem_nhds (show θ<1 by linarith)] with η hη
    change _ = (R41_auxiliaryRatioComplex a n η).re
    rw [← R41_actualAuxiliaryRatio_eq a η n ha0 hη,Complex.ofReal_re]
  have hcr : ContDiffAt ℝ 3 (Complex.reCLM ∘ (F₁+F₂)) θ :=
    Complex.reCLM.contDiff.contDiffAt.comp θ hC
  refine ⟨hcr.congr_of_eventuallyEq hEq,?_⟩
  rw [hEq.iteratedDeriv_eq,iteratedDeriv,
    Complex.reCLM.iteratedFDeriv_comp_left hC hj']
  change |(iteratedDeriv j (F₁+F₂) θ).re| ≤ _
  exact (Complex.abs_re_le_norm _).trans hJ

#print axioms R41_actualAuxiliaryRatio_jet_bound
end StrongMaximalEndpoint
