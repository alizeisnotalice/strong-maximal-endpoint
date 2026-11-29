import StrongMaximal.ChangedActionMillsContinuity

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R41_momentTower_contDiffOn {J : ℕ→ℕ→ℝ→ℂ} {S : Set ℝ} (hS : IsOpen S)
    (hD : ∀ θ∈S, ∀ p j, j<3 → HasDerivAt (J p j) (J (p+1) j θ+J p (j+1) θ) θ)
    (hC : ∀ θ∈S, ∀ p j, j≤3 → ContinuousAt (J p j) θ)
    (p j r : ℕ) (hjr : j+r ≤ 3) :
    ContDiffOn ℝ r (R41_momentTower J p j) S := by
  induction r generalizing j with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro θ hθ
    have hc (q i : ℕ) (hi : i≤3) := hC θ hθ q i hi
    have hj : j≤3 := by omega
    interval_cases j
    · exact (hc p 0 (by decide)).continuousWithinAt
    · exact ((hc (p+1) 0 (by decide)).add (hc p 1 (by decide))).continuousWithinAt
    · exact (((hc (p+2) 0 (by decide)).add ((hc (p+1) 1 (by decide)).const_mul 2)).add
        (hc p 2 (by decide))).continuousWithinAt
    · exact ((((hc (p+3) 0 (by decide)).add ((hc (p+2) 1 (by decide)).const_mul 3)).add
        ((hc (p+1) 2 (by decide)).const_mul 3)).add (hc p 3 (by decide))).continuousWithinAt
  | succ r ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hS]
    refine ⟨fun θ hθ => ?_,by simp,?_⟩
    · exact (R41_momentTower_step (hD θ hθ) p j (by omega)).differentiableAt.differentiableWithinAt
    · apply (ih (j+1) (by omega)).congr
      intro θ hθ
      exact (R41_momentTower_step (hD θ hθ) p j (by omega)).deriv

theorem R41_terminalNumeratorMoment_contDiffAt (N : ℕ) (a θ : ℝ) (n : ℕ)
    (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hn : 0 < n)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ)) (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    ContDiffAt ℝ 3 (R41_terminalNumeratorMoment N a n 0 0) θ := by
  have H := R41_momentTower_contDiffOn (J:=R41_terminalNumeratorMoment N a n)
    (S:=Ioo (0:ℝ) (1/12)) isOpen_Ioo
    (fun η hη p j hj => R41_actual_terminal_weighted_integral_step N p n a η ha hη.1 hη.2 hn hCut hSkew hErr j hj)
    (fun η hη p j hj => R41_terminalNumeratorMoment_continuousAt N a η n p j ha hη.1 hη.2 hn hj hCut hSkew hErr)
    0 0 3 (by decide)
  exact (H θ ⟨h0,h1⟩).contDiffAt (Ioo_mem_nhds h0 h1)

theorem R41_massInverse_contDiffAt (N : ℕ) (hN : 0 < N) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    ContDiffAt ℝ ⊤ (fun η => (terminalTiltMoment N 0 η)⁻¹) θ := by
  let d := R41_terminalD (N:ℝ)
  have hD : ContDiffAt ℝ ⊤ d θ := by unfold d R41_terminalD; fun_prop
  have hp : 0 < d θ := by
    have : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    unfold d R41_terminalD
    positivity
  have hR : ContDiffAt ℝ ⊤ (fun η => (N:ℝ)*η) θ := by fun_prop
  have hP : ContDiffAt ℝ ⊤ (fun η => η*(1-η)) θ := by fun_prop
  have H : ContDiffAt ℝ ⊤ (fun η => η*(1-η)*((N:ℝ)*η*(d η)⁻¹)) θ :=
    hP.mul (hR.mul (hD.inv hp.ne'))
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h0 h1] with η hη
  rw [R41_terminalMass_inverse_eq N hN hη.1 hη.2]
  rfl

theorem R41_actualMillsCorrection_contDiffAt (N : ℕ) (a θ : ℝ) (n : ℕ)
    (hN : 0 < N) (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hn : 0 < n)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ)) (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    ContDiffAt ℝ 3 (R41_actualMillsCorrection N a n) θ := by
  let J := R41_terminalNumeratorMoment N a n 0 0
  let I := fun η => ((terminalTiltMoment N 0 η)⁻¹:ℝ)
  have hi : ContDiffAt ℝ ⊤ I θ := R41_massInverse_contDiffAt N hN θ h0 (by linarith)
  have hi' : ContDiffAt ℝ 3 (fun η => (I η:ℂ)) θ :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp θ hi).of_le le_top
  have hJ : ContDiffAt ℝ 3 J θ :=
    R41_terminalNumeratorMoment_contDiffAt N a θ n ha h0 h1 hn hCut hSkew hErr
  have hD : ContDiffAt ℝ 3 (R41_finiteTerminalDelta N a n) θ := hi'.mul hJ
  apply (Complex.reCLM.contDiff.contDiffAt.comp θ hD).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h0 h1] with η hη
  change _ = (R41_finiteTerminalDelta N a n η).re
  rw [R41_finiteTerminalDelta_physical N a η n hN ha hη.1 hη.2 hn hCut hSkew hErr,Complex.ofReal_re]

#print axioms R41_actualMillsCorrection_contDiffAt
end StrongMaximalEndpoint
