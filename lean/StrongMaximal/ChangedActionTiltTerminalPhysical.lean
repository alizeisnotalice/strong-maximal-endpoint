import StrongMaximal.ChangedActionTiltTerminalDelta

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff ENNReal

noncomputable def R41_actualMillsCorrection (N : ℕ) (a : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (centeredWeightedPayoff a θ N (n+14) 0).toReal /
    (terminalTiltMoment N 0 θ*actualCenteredTiltedDensity a θ (n+13) 0)-1

theorem R41_finiteTerminalDelta_physical (N : ℕ) (a θ : ℝ) (n : ℕ)
    (hN : 0 < N) (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hn : 0 < n)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ)) (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    R41_finiteTerminalDelta N a n θ = (R41_actualMillsCorrection N a n θ:ℂ) := by
  let w := R41_terminalW N θ
  let g := actualCenteredTiltedDensity a θ (n+13)
  let M := terminalTiltMoment N 0 θ
  let V := (centeredWeightedPayoff a θ N (n+14) 0).toReal
  have hθ1 : θ < 1 := by linarith
  have hM : 0 < M := R41_terminalMass_pos hN h0 hθ1
  have hg0 : 0 < g 0 :=
    (show 0 < halfNormalFloor/28/Real.sqrt (n:ℝ) by
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      positivity [halfNormalFloor_pos]).trans_le
      (R41_actual_center_floor a θ n ha h0.le h1.le hn hCut hSkew hErr)
  have hW : Integrable w := terminalTiltWeight_toReal_integrable N h0 hθ1
  have hG : Continuous g := R41_actualCenteredDensity_continuous a θ (by omega)
  obtain ⟨D,hD,hB⟩ := R41_actualCenteredDensity_mixed_direct_bound 0 (by decide)
  have hg (u : ℝ) : |g u| ≤ D/Real.sqrt (n:ℝ) := by
    simpa only [iteratedDeriv_zero,Complex.norm_real,Real.norm_eq_abs,zero_add,pow_one,g]
      using hB a θ n 0 u ha h0 h1 hn (by omega)
  have hI : Integrable (fun u : ℝ => w u*g (-u)) := by
    refine (hW.mul_const (D/Real.sqrt (n:ℝ))).mono'
      (hW.aestronglyMeasurable.mul (hG.comp continuous_neg).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (R41_terminalW_nonneg N θ u)]
      exact mul_le_mul_of_nonneg_left (hg (-u)) (R41_terminalW_nonneg N θ u)
  have hv : V = ∫ u : ℝ, w u*g (-u) := by
    simpa only [w,g,V,R41_terminalW,zero_sub,show n+13+1=n+14 by omega] using centeredWeightedPayoff_toReal_eq_shifted_convolution
      a θ N (k:=n+13) (by omega) hθ1 0
  have hw : (∫ u : ℝ, w u) = M := by simp only [M,w,terminalTiltMoment,pow_zero,one_mul,R41_terminalW]
  have hJ : R41_terminalNumeratorMoment N a n 0 0 θ = ((V/(g 0)-M:ℝ):ℂ) := by
    unfold R41_terminalNumeratorMoment
    have e (u : ℝ) : R41_wJet N 0 0 (R41_actualCorrectionJet a n) θ u =
        (((w u*g (-u))*(g 0)⁻¹-w u:ℝ):ℂ) := by
      simp only [R41_wJet,pow_zero,one_mul,R41_actualCorrectionJet,iteratedDeriv_zero,
        R41_densityCorrectionAt,w,g,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv]
      rw [div_eq_mul_inv]
      ring
    simp_rw [e]
    rw [integral_complex_ofReal (f:=fun u : ℝ => w u*g (-u)*(g 0)⁻¹-w u),integral_sub (hI.mul_const _) hW,integral_mul_const,← hv,hw,div_eq_mul_inv]
  rw [R41_finiteTerminalDelta,hJ]
  change ((M⁻¹:ℝ):ℂ)*((V/g 0-M:ℝ):ℂ) = ((V/(M*g 0)-1:ℝ):ℂ)
  rw [← Complex.ofReal_mul,Complex.ofReal_inj]
  field_simp

theorem R41_actualMillsCorrection_jet_re (N : ℕ) (a θ : ℝ) (n j : ℕ)
    (hN : 0 < N) (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hn : 0 < n) (hj : j ≤ 3)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ)) (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    iteratedDeriv j (R41_actualMillsCorrection N a n) θ =
      (iteratedDeriv j (R41_finiteTerminalDelta N a n) θ).re := by
  let S := Ioo (0:ℝ) (1/12)
  let I := fun i η => (R41_massInverseJet N i η:ℂ)
  let J := R41_momentTower (R41_terminalNumeratorMoment N a n) 0
  let T := R41_productTower I J
  have eJ (η : ℝ) (hη : η∈S) (k : ℕ) (hk : k≤3) :
      iteratedDeriv k (R41_finiteTerminalDelta N a n) η = T k η :=
    R41_finiteTerminalDelta_iterated N a η n k hN ha hη.1 hη.2 hn hk hCut hSkew hErr
  suffices ∀ k≤3, ∀ η∈S, iteratedDeriv k (R41_actualMillsCorrection N a n) η = (T k η).re by
    rw [eJ θ ⟨h0,h1⟩ j hj]
    exact this j hj θ ⟨h0,h1⟩
  intro k hk
  induction k with
  | zero =>
    intro η hη
    rw [iteratedDeriv_zero]
    change _ = (R41_finiteTerminalDelta N a n η).re
    rw [R41_finiteTerminalDelta_physical N a η n hN ha hη.1 hη.2 hn hCut hSkew hErr,
      Complex.ofReal_re]
  | succ k ih =>
    intro η hη
    have H : ∀ᶠ b in 𝓝 η, b∈S := isOpen_Ioo.mem_nhds hη
    have e : iteratedDeriv k (R41_actualMillsCorrection N a n) =ᶠ[𝓝 η]
        (fun b => (T k b).re) := H.mono (fun b hb => ih (by omega) b hb)
    have hI (i : ℕ) (hi : i<3) : HasDerivAt (I i) (I (i+1) η) η :=
      R41_massInverseJet_step N hN hη.1 (hη.2.trans (by norm_num)) i hi
    have hJ (i : ℕ) (hi : i<3) : HasDerivAt (J i) (J (i+1) η) η := by
      refine R41_momentTower_step ?_ 0 i hi
      intro p r hr
      exact R41_actual_terminal_weighted_integral_step N p n a η ha hη.1 hη.2 hn hCut hSkew hErr r hr
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt η
      (R41_productTower_step hI hJ k (by omega))
    rw [iteratedDeriv_succ,e.deriv_eq]
    exact h.deriv

/-- The physical finite-terminal correction has the paper's uniform budget
through third tilt order, at time t=n+14. -/
theorem R41_actualMillsCorrection_eta_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N n j : ℕ) (a θ : ℝ),
      0 < N → |a| ≤ 3 → 0 < θ → θ < 1/12 → 0 < n → j ≤ 3 →
      (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ) →
      |iteratedDeriv j (R41_actualMillsCorrection N a n) θ| ≤ C/(((n+14:ℕ):ℝ)*θ^(j+2)) := by
  obtain ⟨D,hD,hB⟩ := R41_finiteTerminalDelta_bound
  refine ⟨15*D,by positivity,?_⟩
  intro N n j a θ hN ha h0 h1 hn hj hCut hSkew hErr
  rw [R41_actualMillsCorrection_jet_re N a θ n j hN ha h0 h1 hn hj hCut hSkew hErr]
  refine (Complex.abs_re_le_norm _).trans ((hB N n j a θ hN ha h0 h1 hn hj hCut hSkew hErr).trans ?_)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn14 : ((n+14:ℕ):ℝ) ≤ 15*(n:ℝ) := by push_cast; linarith
  have h := mul_le_mul_of_nonneg_right hn14 (show 0 ≤ D*θ^(j+2) by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [h]

#print axioms R41_finiteTerminalDelta_physical
#print axioms R41_actualMillsCorrection_eta_bound
end StrongMaximalEndpoint
