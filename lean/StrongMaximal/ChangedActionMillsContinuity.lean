import StrongMaximal.ChangedActionTiltTerminalPhysical

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R41_iteratedDeriv_continuousAt {F : ℝ→ℂ} {θ : ℝ} {j : ℕ}
    (hF : ContDiffAt ℝ 3 F θ) (hj : j≤3) :
    ContinuousAt (iteratedDeriv j F) θ := by
  have H : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  exact (continuous_eval_const _).continuousAt.comp (hF.continuousAt_iteratedFDeriv H)

set_option maxHeartbeats 500000 in
theorem R41_terminalNumeratorMoment_continuousAt (N : ℕ) (a θ : ℝ) (n p j : ℕ)
    (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hn : 0 < n) (hj : j ≤ 3)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ)) (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    ContinuousAt (R41_terminalNumeratorMoment N a n p j) θ := by
  obtain ⟨C,hC,hB⟩ := R41_actual_density_normalized_eta_bound
  let A := C/(n:ℝ)
  let l := θ/2
  let r := (θ+1/12)/2
  let B (v u : ℝ) := A*(|u|^p*(|u|+u^2)*R41_terminalW N v u)
  let F := R41_wJet N p j (R41_actualCorrectionJet a n)
  have hA : 0≤A := by unfold A; positivity
  have hl0 : 0<l := by unfold l; positivity
  have hr1 : r<1/12 := by unfold r; linarith
  have hlθ : l<θ := by unfold l; linarith
  have hθr : θ<r := by unfold r; linarith
  have H : ∀ᶠ η in 𝓝 θ, η ∈ Ioo l r := Ioo_mem_nhds hlθ hθr
  have hm (η : ℝ) (hη : η∈Ioo l r) : AEStronglyMeasurable (F η) volume :=
    R41_wJet_measurable ((R41_densityCorrectionAt_jet_continuous a n j η ha
      (hl0.trans hη.1) (hη.2.trans hr1) hn hj hCut hSkew hErr).comp continuous_neg).aestronglyMeasurable
  have hI (v : ℝ) (hv : 0 < v) (hv1 : v < 1) : Integrable (B v) :=
    (R41_terminal_moment_polynomial_integrable N p hv hv1).const_mul A
  have hb (η : ℝ) (hη : η∈Ioo l r) (u : ℝ) : ‖F η u‖ ≤ B l u+B r u := by
    have H := hB a η n j (-u) ha (hl0.trans hη.1) (hη.2.trans hr1) hn hj hCut hSkew hErr
    have he : ‖R41_actualCorrectionJet a n j η u‖ ≤ A*(|u|+u^2) := by
      unfold R41_actualCorrectionJet R41_densityCorrectionAt A
      simpa only [abs_neg,neg_sq,div_mul_eq_mul_div] using H
    refine (R41_wJet_bound he).trans ?_
    have Q := mul_le_mul_of_nonneg_left (R41_terminalW_endpoints N hη.1.le hη.2.le u)
      (show 0≤A*(|u|^p*(|u|+u^2)) by positivity)
    dsimp [B]
    nlinarith only [Q]
  change ContinuousAt (fun η => ∫ u : ℝ, F η u) θ
  refine continuousAt_of_dominated (bound:=fun u=>B l u+B r u) (μ:=volume)
    (H.mono hm) (H.mono (fun η hη=>Eventually.of_forall (hb η hη)))
    ((hI l hl0 (by linarith)).add (hI r (h0.trans hθr) (by linarith))) ?_
  exact Eventually.of_forall fun u =>
    (R41_terminalW_hasDerivAt N p θ u).continuousAt.mul
      (R41_iteratedDeriv_continuousAt (R41_densityCorrectionAt_contDiffAt a n (-u) θ
        ha h0 h1 hn hCut hSkew hErr) hj)

#print axioms R41_terminalNumeratorMoment_continuousAt
end StrongMaximalEndpoint
