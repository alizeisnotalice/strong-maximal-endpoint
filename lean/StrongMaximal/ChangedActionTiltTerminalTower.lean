import StrongMaximal.ChangedActionTiltTerminalActual

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

noncomputable def R41_momentTower (J : ℕ→ℕ→ℝ→ℂ) (p : ℕ) : ℕ→ℝ→ℂ
  | 0 => J p 0
  | 1 => fun θ => J (p+1) 0 θ + J p 1 θ
  | 2 => fun θ => J (p+2) 0 θ + 2*J (p+1) 1 θ + J p 2 θ
  | 3 => fun θ => J (p+3) 0 θ + 3*J (p+2) 1 θ + 3*J (p+1) 2 θ + J p 3 θ
  | _+4 => 0

theorem R41_momentTower_step {J : ℕ→ℕ→ℝ→ℂ} {θ : ℝ}
    (h : ∀ p j, j < 3 → HasDerivAt (J p j) (J (p+1) j θ+J p (j+1) θ) θ)
    (p j : ℕ) (hj : j < 3) :
    HasDerivAt (R41_momentTower J p j) (R41_momentTower J p (j+1) θ) θ := by
  interval_cases j
  · exact h p 0 (by decide)
  · convert (h (p+1) 0 (by decide)).add (h p 1 (by decide)) using 1
    · rfl
    · simp only [R41_momentTower]; ring
  · convert ((h (p+2) 0 (by decide)).add ((h (p+1) 1 (by decide)).const_mul (2:ℂ))).add
      (h p 2 (by decide)) using 1
    · rfl
    · simp only [R41_momentTower]; ring

theorem R41_momentTower_iterated {J : ℕ→ℕ→ℝ→ℂ} {S : Set ℝ} (hS : IsOpen S)
    (h : ∀ θ ∈ S, ∀ p j, j < 3 → HasDerivAt (J p j) (J (p+1) j θ+J p (j+1) θ) θ)
    (p j : ℕ) (hj : j ≤ 3) {θ : ℝ} (hθ : θ ∈ S) :
    iteratedDeriv j (J p 0) θ = R41_momentTower J p j θ := by
  induction j generalizing θ with
  | zero => rfl
  | succ j ih =>
    have e : iteratedDeriv j (J p 0) =ᶠ[𝓝 θ] R41_momentTower J p j :=
      (show ∀ᶠ y in 𝓝 θ, y ∈ S from hS.mem_nhds hθ).mono (fun y hy => ih (by omega) hy)
    rw [iteratedDeriv_succ,e.deriv_eq]
    exact (R41_momentTower_step (h θ hθ) p j (by omega)).deriv

noncomputable def R41_terminalNumeratorMoment (N : ℕ) (a : ℝ) (n p j : ℕ) (θ : ℝ) : ℂ :=
  ∫ u : ℝ, R41_wJet N p j (R41_actualCorrectionJet a n) θ u

theorem R41_terminalNumerator_iterated (N : ℕ) (a θ : ℝ) (n j : ℕ)
    (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hn : 0 < n) (hj : j ≤ 3)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    iteratedDeriv j (R41_terminalNumeratorMoment N a n 0 0) θ =
      R41_momentTower (R41_terminalNumeratorMoment N a n) 0 j θ := by
  refine R41_momentTower_iterated (S:=Ioo 0 (1/12)) isOpen_Ioo ?_ 0 j hj ⟨h0,h1⟩
  intro η hη p i hi
  exact R41_actual_terminal_weighted_integral_step N p n a η ha hη.1 hη.2 hn hCut hSkew hErr i hi

theorem R41_wJet_integral_budget {N p j : ℕ} {F : ℕ→ℝ→ℝ→ℂ} {θ A : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1)
    (hm : AEStronglyMeasurable (F j θ) volume) (hA : ∀ u, ‖F j θ u‖ ≤ A*(|u|+u^2)) :
    ‖∫ u : ℝ, R41_wJet N p j F θ u‖ ≤
      A*(terminalTiltMoment N (p+1) θ+terminalTiltMoment N (p+2) θ) := by
  have hI := R41_wJet_integrable (N:=N) (p:=p) h0 h1 hm hA
  have hP := (R41_terminal_moment_polynomial_integrable N p h0 h1).const_mul A
  have he (u : ℝ) : A*(|u|^p*(|u|+u^2)*R41_terminalW N θ u) =
      A*(|u|^(p+1)*R41_terminalW N θ u+|u|^(p+2)*R41_terminalW N θ u) := by
    simp only [pow_add,pow_one,sq_abs]; ring
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hI.norm hP
    (fun u => R41_wJet_bound (hA u))).trans_eq ?_)
  simp_rw [he]
  unfold R41_terminalW
  rw [integral_const_mul,integral_add (terminalTiltMoment_integrable N (p+1) h0 h1)
    (terminalTiltMoment_integrable N (p+2) h0 h1)]
  rfl

#print axioms R41_terminalNumerator_iterated
#print axioms R41_wJet_integral_budget
end StrongMaximalEndpoint
