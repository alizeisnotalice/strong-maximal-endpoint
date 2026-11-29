import StrongMaximal.ChangedActionPoissonAuxMultiplier
import StrongMaximal.ChangedActionTiltFourierRates

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R41_actual_power_abs_integral (k : ℕ) (hk : k ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ : ℝ) (n j : ℕ),
      |a| ≤ 3 → 0 ≤ θ → θ ≤ 1/12 → 0 < n → j ≤ 3 →
      (∫ u : ℝ, |u|^k * ‖iteratedDeriv j
        (fun η => (R41_trueCenteredFactor a η u)^(n+14)) θ‖) ≤ C/Real.sqrt (n:ℝ) := by
  obtain ⟨L,hL,hLo⟩ := R41_actual_power_lowFreq_integral k
  obtain ⟨H,hH,hHi⟩ := R41_highFreq_integral_n14
  refine ⟨L+H,add_nonneg hL hH,?_⟩
  intro a θ n j ha h0 h1 hn hj
  let F := R41_fourierJetKernel a (n+14) k j 0 θ
  let S := Icc (-1:ℝ) 1
  have hF := (R41_fourierJet_integrable a (n+14) k j 0 θ (by omega) hj ha h0 h1).norm
  have hcomp : Sᶜ = {u : ℝ | 1 < |u|} := by
    ext u
    change ¬ ((-1:ℝ) ≤ u ∧ u ≤ 1) ↔ 1 < |u|
    rw [← abs_le]
    exact not_le
  have hnorm (u : ℝ) : ‖F u‖ = _ := R41_fourierJet_norm a (n+14) k j 0 θ u
  have hLo' := hLo a θ (n+10) j ha h0 h1 (by omega) hj
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnle : (n:ℝ) ≤ ((n+10:ℕ):ℝ) := by push_cast; linarith
  have hs1 : 1 ≤ Real.sqrt (n:ℝ) :=
    (Real.le_sqrt (by norm_num) hn0.le).2 (by simpa using (show (1:ℝ) ≤ n by exact_mod_cast hn))
  have hfL : (∫ u in S, ‖F u‖) ≤ L/Real.sqrt (n:ℝ) := by
    unfold S
    simp_rw [hnorm]
    refine hLo'.trans ?_
    apply div_le_div_of_nonneg_left hL (by positivity)
    refine (Real.sqrt_le_sqrt hnle).trans ?_
    have hx := hs1.trans (Real.sqrt_le_sqrt hnle)
    simpa only [pow_one] using (pow_le_pow_right₀ hx (show (1:ℕ) ≤ k+1 by omega))
  have hfH := (hHi a θ n k j 0 ha h0 h1 hn (by omega) hj).trans
    (R41_nn_time_sqrt_div_comparison hn hH (p:=1) (by decide))
  simp_rw [← hnorm]
  rw [← integral_add_compl (s:=S) measurableSet_Icc hF, hcomp,add_div]
  exact add_le_add hfL (by simpa only [pow_one] using hfH)

noncomputable def R41_auxSpectralKernel (a b d : ℝ) (t : ℕ) (η u : ℝ) : ℂ :=
  (R41_trueCenteredFactor a η u)^t * R41_auxAmplitude a u b d η

theorem R41_auxSpectralKernel_eq (a θ b : ℝ) (k t : ℕ) (u : ℝ) :
    R41_auxFourierKernel a θ b k t u =
      R41_auxSpectralKernel a b ((t:ℝ)-((k+1:ℕ):ℝ)) (k+1) θ u := by
  unfold R41_auxFourierKernel R41_auxSpectralKernel R41_auxAmplitude R41_outerPhase
  rw [mul_assoc ((R41_trueCenteredFactor a θ u)^(k+1)), ← Complex.exp_add]
  apply congrArg (fun z : ℂ => (R41_trueCenteredFactor a θ u)^(k+1)*(R41_expPole u θ ^ 2*z))
  congr 1
  push_cast
  ring


theorem R41_auxSpectralKernel_joint_smooth (b d : ℝ) (t : ℕ) :
    ContDiffOn ℝ ⊤ (fun v : R41_SpectralPoint =>
      R41_auxSpectralKernel v.1 b d t v.2.1 v.2.2) R41_jointDomain := by
  have hP := R41_trueCenteredFactor_joint_smooth.pow t
  have hM : ContDiffOn ℝ ⊤ (fun v : R41_SpectralPoint =>
      R41_auxAmplitude v.1 v.2.2 b d v.2.1) R41_jointDomain := by
    intro v hv
    have hθ : v.2.1 < 1 := hv
    let Θ := fun v : R41_SpectralPoint => (v.2.1:ℂ)
    let U := fun v : R41_SpectralPoint => (v.2.2:ℂ)
    let Y := fun v : R41_SpectralPoint => (saddleMean v.1 v.2.1:ℂ)
    have hΘ : ContDiffAt ℝ ⊤ Θ v := Complex.ofRealCLM.contDiff.contDiffAt.comp v (by fun_prop)
    have hU : ContDiffAt ℝ ⊤ U v := Complex.ofRealCLM.contDiff.contDiffAt.comp v (by fun_prop)
    have hY : ContDiffAt ℝ ⊤ Y v :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp v (R41_joint_spectral_base v hv).2.2.1
    let D := fun v : R41_SpectralPoint => 1-Θ v-U v*Complex.I
    have hD : ContDiffAt ℝ ⊤ D v := (contDiffAt_const.sub hΘ).sub (hU.mul contDiffAt_const)
    have hn : D v ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      simp [D,Θ,U,Complex.mul_re] at hh
      linarith
    have hE : ContDiffAt ℝ ⊤ (fun v => (1-Θ v)*(D v)⁻¹) v :=
      (contDiffAt_const.sub hΘ).mul (hD.inv hn)
    have hF : ContDiffAt ℝ ⊤ (fun z => -(Y z)*(((d:ℂ)*U z)*Complex.I)) v :=
      hY.neg.mul ((contDiffAt_const.mul hU).mul contDiffAt_const)
    have hB : ContDiffAt ℝ ⊤ (fun z => U z*(b:ℂ)*Complex.I) v :=
      (hU.mul contDiffAt_const).mul contDiffAt_const
    have H := (hE.pow 2).mul (hF.cexp.mul hB.cexp)
    apply H.contDiffWithinAt.congr
    · intro w _
      simp only [R41_auxAmplitude,R41_expPole,R41_outerDen,R41_outerPhase,Θ,U,Y,D,
        div_eq_mul_inv,Complex.ofReal_mul]
    · simp only [R41_auxAmplitude,R41_expPole,R41_outerDen,R41_outerPhase,Θ,U,Y,D,
        div_eq_mul_inv,Complex.ofReal_mul]
  exact hP.mul hM

#print axioms R41_actual_power_abs_integral
#print axioms R41_auxSpectralKernel_joint_smooth
end StrongMaximalEndpoint
