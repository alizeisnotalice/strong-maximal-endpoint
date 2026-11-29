import StrongMaximal.ChangedActionTiltRatio
import StrongMaximal.ChangedActionMillsFiniteJet

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff ENNReal

noncomputable def R41_terminalW (N : ℕ) (θ u : ℝ) : ℝ :=
  (terminalTiltWeight N θ u).toReal

theorem R41_terminalW_eq (N : ℕ) (θ u : ℝ) :
    R41_terminalW N θ u = Real.exp (θ*u)*(upperPayoffModel N u).toReal := by
  simp [R41_terminalW,terminalTiltWeight,weightExp,ENNReal.toReal_mul,Real.exp_nonneg]

theorem R41_terminalW_nonneg (N : ℕ) (θ u : ℝ) : 0 ≤ R41_terminalW N θ u :=
  ENNReal.toReal_nonneg

theorem R41_terminalW_endpoints (N : ℕ) {l θ r : ℝ} (hl : l ≤ θ) (hr : θ ≤ r) (u : ℝ) :
    R41_terminalW N θ u ≤ R41_terminalW N l u+R41_terminalW N r u := by
  by_cases hu : 0 ≤ u
  · have h := mul_le_mul_of_nonneg_right hr hu
    have h' : R41_terminalW N θ u ≤ R41_terminalW N r u := by
      simp only [R41_terminalW_eq]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) ENNReal.toReal_nonneg
    linarith only [h',R41_terminalW_nonneg N l u]
  · have h := mul_le_mul_of_nonpos_right hl (le_of_not_ge hu)
    have h' : R41_terminalW N θ u ≤ R41_terminalW N l u := by
      simp only [R41_terminalW_eq]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) ENNReal.toReal_nonneg
    linarith only [h',R41_terminalW_nonneg N r u]

theorem R41_terminalW_hasDerivAt (N p : ℕ) (θ u : ℝ) :
    HasDerivAt (fun η => ((u^p*R41_terminalW N η u:ℝ):ℂ))
      ((u^(p+1)*R41_terminalW N θ u:ℝ):ℂ) θ := by
  have e : HasDerivAt (fun η : ℝ => η*u) u θ := by
    simpa using (hasDerivAt_id θ).mul_const u
  have h : HasDerivAt (fun η => (u^p)*(Real.exp (η*u)*(upperPayoffModel N u).toReal))
      (u^p*(Real.exp (θ*u)*u*(upperPayoffModel N u).toReal)) θ :=
    (e.exp.mul_const _).const_mul _
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ h
  convert hc using 1
  · funext η; simp only [Function.comp_apply, Complex.ofRealCLM_apply, R41_terminalW_eq]
  · simp only [Complex.ofRealCLM_apply, R41_terminalW_eq, pow_succ, Complex.ofReal_inj]; ring

theorem R41_terminal_moment_polynomial_integrable (N p : ℕ) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) :
    Integrable (fun u : ℝ => (|u|^p*(|u|+u^2))*R41_terminalW N θ u) := by
  refine ((terminalTiltMoment_integrable N (p+1) h0 h1).add
    (terminalTiltMoment_integrable N (p+2) h0 h1)).congr (Eventually.of_forall ?_)
  intro u
  dsimp [R41_terminalW]
  simp only [pow_add, pow_one, sq_abs]
  ring

noncomputable def R41_densityCorrectionAt (a : ℝ) (n : ℕ) (x θ : ℝ) : ℂ :=
  (actualCenteredTiltedDensity a θ (n+13) x:ℂ) /
    (actualCenteredTiltedDensity a θ (n+13) 0:ℂ) - 1

theorem R41_densityCorrectionAt_contDiffAt (a : ℝ) (n : ℕ) (x θ : ℝ)
    (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hn : 0 < n)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    ContDiffAt ℝ 3 (R41_densityCorrectionAt a n x) θ := by
  have hp : 0 < actualCenteredTiltedDensity a θ (n+13) 0 :=
    (show 0 < halfNormalFloor/28/Real.sqrt (n:ℝ) by
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      positivity [halfNormalFloor_pos]).trans_le
      (R41_actual_center_floor a θ n ha h0.le h1.le hn hCut hSkew hErr)
  let f (x η : ℝ) : ℂ := (actualCenteredTiltedDensity a η (n+13) x:ℂ)
  have h (x : ℝ) : ContDiffAt ℝ 3 (f x) θ := R41_actualDensity_eta_contDiffAt a θ n x ha h0 h1
  let I := fun η => (f 0 η)⁻¹
  have hI : ContDiffAt ℝ 3 I θ := (h 0).inv (Complex.ofReal_ne_zero.mpr hp.ne')
  have hP : ContDiffAt ℝ 3 (fun η => f x η * I η - 1) θ :=
    ((h x).mul hI).sub (contDiffAt_const (c:=(1:ℂ)))
  unfold R41_densityCorrectionAt
  simp only [div_eq_mul_inv]
  exact hP

theorem R41_densityCorrectionAt_jet_continuous (a : ℝ) (n j : ℕ) (θ : ℝ)
    (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hn : 0 < n) (hj : j ≤ 3)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    Continuous (fun x => iteratedDeriv j (R41_densityCorrectionAt a n x) θ) := by
  let f (x η : ℝ) : ℂ := (actualCenteredTiltedDensity a η (n+13) x:ℂ)
  let I := fun η => (f 0 η)⁻¹
  have hf (x : ℝ) : ContDiffAt ℝ 3 (f x) θ := R41_actualDensity_eta_contDiffAt a θ n x ha h0 h1
  have H : ∀ᶠ η in 𝓝 θ, η∈Ioo (0:ℝ) (1/12) := Ioo_mem_nhds h0 h1
  have hpos (η : ℝ) (hη : η ∈ Ioo (0:ℝ) (1/12)) : 0 < actualCenteredTiltedDensity a η (n+13) 0 :=
    (show 0 < halfNormalFloor/28/Real.sqrt (n:ℝ) by
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      positivity [halfNormalFloor_pos]).trans_le
      (R41_actual_center_floor a η n ha hη.1.le hη.2.le hn hCut hSkew hErr)
  have hI : ContDiffAt ℝ 3 I θ := (hf 0).inv (Complex.ofReal_ne_zero.mpr (hpos θ ⟨h0,h1⟩).ne')
  have hcast : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have e (x : ℝ) : R41_densityCorrectionAt a n x =ᶠ[𝓝 θ] (f x-f 0)*I := by
    filter_upwards [H] with η hη
    have hnz : f 0 η ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos η hη).ne'
    change f x η / f 0 η - 1 = (f x η-f 0 η)*(f 0 η)⁻¹
    field_simp
  have hb (i : ℕ) (hi : i ≤ 3) :
      Continuous (fun x => iteratedDeriv i (f x-f 0) θ) := by
    have eq : (fun x => iteratedDeriv i (f x-f 0) θ) = (fun x =>
        R41_centeredFourierJet a (n+14) 0 i x θ - R41_centeredFourierJet a (n+14) 0 i 0 θ) := by
      funext x
      have e : f x-f 0 =ᶠ[𝓝 θ] (fun η =>
          R41_centeredFourierJet a (n+14) 0 0 x η - R41_centeredFourierJet a (n+14) 0 0 0 η) := by
        filter_upwards [H] with η hη
        change f x η-f 0 η = _
        rw [show f x η = _ from R41_actualCenteredDensity_fourier_value a η
          (by omega) ha hη.1.le hη.2.le x,
          show f 0 η = _ from R41_actualCenteredDensity_fourier_value a η
          (by omega) ha hη.1.le hη.2.le 0]
      rw [e.iteratedDeriv_eq, R41_fourierJet_eta_difference_iterated a (n+14) 0 i x 0 θ
        (by omega) hi ha h0 h1]
    rw [eq]
    refine Continuous.sub ?_ continuous_const
    exact continuous_iff_continuousAt.mpr fun x =>
      (R41_centeredFourierJet_space_hasDerivAt a (n+14) 0 i x θ
        (by omega) hi ha h0.le h1.le).continuousAt
  have eq : (fun x => iteratedDeriv j (R41_densityCorrectionAt a n x) θ) =
      (fun x => ∑ i ∈ Finset.range (j+1), (j.choose i:ℂ) *
        iteratedDeriv i (f x-f 0) θ * iteratedDeriv (j-i) I θ) := by
    funext x
    rw [(e x).iteratedDeriv_eq]
    exact iteratedDeriv_mul (f:=f x-f 0) (g:=I) (((hf x).sub (hf 0)).of_le hcast) (hI.of_le hcast)
  rw [eq]
  apply continuous_finsetSum
  intro i hi
  exact (continuous_const.mul (hb i (by have H := Finset.mem_range.mp hi; omega))).mul continuous_const

#print axioms R41_terminalW_hasDerivAt
#print axioms R41_terminal_moment_polynomial_integrable
#print axioms R41_densityCorrectionAt_contDiffAt
#print axioms R41_densityCorrectionAt_jet_continuous
end StrongMaximalEndpoint
