import StrongMaximal.ChangedActionPoissonAuxRates
import StrongMaximal.ChangedActionTiltRatio

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R41_division_jet_budget {f g : ℝ→ℂ} {θ C A m s : ℝ}
    (hf : ContDiffAt ℝ 3 f θ) (hg : ContDiffAt ℝ 3 g θ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hm : 0 < m) (hs : 0 < s)
    (hfB : ∀ j ≤ 3, ‖iteratedDeriv j f θ‖ ≤ C/s)
    (hgB : ∀ j ≤ 3, ‖iteratedDeriv j g θ‖ ≤ A/s)
    (hFloor : m/s ≤ ‖g θ‖) (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedDeriv j (fun η => f η / g η) θ‖ ≤
      8*C*(max 1 (8*A/m))^3/m := by
  let I := fun η => (g η)⁻¹
  let R := max 1 (8*A/m)
  have hR : 1 ≤ R := le_max_left _ _
  have hI (i : ℕ) (hi : i ≤ 3) : ‖iteratedDeriv i I θ‖ ≤ R^3*s/m := by
    have H := R41_inverse_jet_budget hg (div_pos hm hs) hFloor (div_nonneg hA hs.le) hgB i hi
    have e : 8*(A/s)/(m/s) = 8*A/m := by field_simp
    rw [e] at H
    refine H.trans ?_
    rw [show (max 1 (8*A/m))^i/(m/s)=R^i*s/m by unfold R; field_simp]
    gcongr
  have hc : ContDiffAt ℝ 3 I θ := hg.inv (norm_pos_iff.mp ((div_pos hm hs).trans_le hFloor))
  have hj' : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have H := R41_iteratedDeriv_mul_budget j (hf.of_le hj') (hc.of_le hj')
    (div_nonneg hC hs.le) (by positivity : 0 ≤ R^3*s/m)
    (fun i hi => hfB i (hi.trans hj)) (fun i hi => hI i (hi.trans hj))
  simp_rw [div_eq_mul_inv]
  change ‖iteratedDeriv j (f*I) θ‖ ≤ _
  refine H.trans ?_
  have h8 : (2:ℝ)^j ≤ 8 := by interval_cases j <;> norm_num
  calc
    _ ≤ 8*(C/s)*(R^3*s/m) := by gcongr
    _ = _ := by change 8*(C/s)*(R^3*s/m) = 8*C*R^3*m⁻¹; field_simp

theorem R41_division_contDiffAt {f g : ℝ→ℂ} {θ : ℝ}
    (hf : ContDiffAt ℝ 3 f θ) (hg : ContDiffAt ℝ 3 g θ) (h0 : g θ ≠ 0) :
    ContDiffAt ℝ 3 (fun η => f η/g η) θ := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (hg.inv h0)

noncomputable def R41_auxPrefactor₁ (η : ℝ) : ℂ := (1-(η:ℂ))⁻¹^2
noncomputable def R41_auxPrefactor₂ (a η : ℝ) : ℂ :=
  (a:ℂ)^2*(tiltedActionP a η:ℂ)*(1-(tiltedActionP a η:ℂ))

theorem R41_auxPrefactors_jets :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a θ : ℝ) (j : ℕ), |a|≤3 → 0 ≤ θ → θ ≤ 1/12 → j ≤ 3 →
      ContDiffAt ℝ 3 R41_auxPrefactor₁ θ ∧ ContDiffAt ℝ 3 (R41_auxPrefactor₂ a) θ ∧
      ‖iteratedDeriv j R41_auxPrefactor₁ θ‖ ≤ C ∧
      ‖iteratedDeriv j (R41_auxPrefactor₂ a) θ‖ ≤ C := by
  let F : R41_SpectralPoint→ℂ := fun v => R41_auxPrefactor₁ v.2.1
  let G : R41_SpectralPoint→ℂ := fun v => R41_auxPrefactor₂ v.1 v.2.1
  have hF : ContDiffOn ℝ ⊤ F R41_jointDomain := by
    intro v hv
    let T : R41_SpectralPoint→ℂ := fun w => (w.2.1:ℂ)
    have hθ : v.2.1 < 1 := hv
    have hT : ContDiffAt ℝ ⊤ T v := Complex.ofRealCLM.contDiff.contDiffAt.comp v (by fun_prop)
    have hne : (1:ℂ)-T v ≠ 0 := by
      unfold T
      exact_mod_cast (sub_pos.mpr hθ).ne'
    exact (((contDiffAt_const.sub hT).inv hne).pow 2).contDiffWithinAt
  have hG : ContDiffOn ℝ ⊤ G R41_jointDomain := by
    let A : R41_SpectralPoint→ℂ := fun w => (w.1:ℂ)
    let P : R41_SpectralPoint→ℂ := fun w => (tiltedActionP w.1 w.2.1:ℂ)
    have hA : ContDiff ℝ ⊤ A := Complex.ofRealCLM.contDiff.comp (by fun_prop)
    have hP : ContDiff ℝ ⊤ P := Complex.ofRealCLM.contDiff.comp R41_joint_posterior_smooth
    exact (((hA.pow 2).mul hP).mul (contDiff_const.sub hP)).contDiffOn
  obtain ⟨A,hA,hAf⟩ := R41_compact_eta_jets hF 3
  obtain ⟨B,hB,hBg⟩ := R41_compact_eta_jets hG 3
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro a θ j ha h0 h1 hj
  have hz : θ < 1 := by linarith
  have H : Iio (1:ℝ) ∈ 𝓝 θ := isOpen_Iio.mem_nhds hz
  refine ⟨(((R41_eta_slice_smooth hF a 0) θ hz).contDiffAt H).of_le le_top,
    (((R41_eta_slice_smooth hG a 0) θ hz).contDiffAt H).of_le le_top,?_⟩
  exact ⟨(hAf a θ j ha h0 h1 hj).trans (le_max_left _ _),
    (hBg a θ j ha h0 h1 hj).trans (le_max_right _ _)⟩

#print axioms R41_division_jet_budget
#print axioms R41_auxPrefactors_jets
end StrongMaximalEndpoint
