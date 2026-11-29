import StrongMaximal.ChangedActionTiltTerminalBounds
import StrongMaximal.ChangedActionTiltMassRelative

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

noncomputable def R41_productTower (I J : ℕ→ℝ→ℂ) : ℕ→ℝ→ℂ
  | 0 => I 0 * J 0
  | 1 => fun θ => I 1 θ*J 0 θ+I 0 θ*J 1 θ
  | 2 => fun θ => I 2 θ*J 0 θ+2*(I 1 θ*J 1 θ)+I 0 θ*J 2 θ
  | 3 => fun θ => I 3 θ*J 0 θ+3*(I 2 θ*J 1 θ)+3*(I 1 θ*J 2 θ)+I 0 θ*J 3 θ
  | _+4 => 0

theorem R41_productTower_step {I J : ℕ→ℝ→ℂ} {θ : ℝ}
    (hI : ∀ j < 3, HasDerivAt (I j) (I (j+1) θ) θ)
    (hJ : ∀ j < 3, HasDerivAt (J j) (J (j+1) θ) θ)
    (j : ℕ) (hj : j < 3) :
    HasDerivAt (R41_productTower I J j) (R41_productTower I J (j+1) θ) θ := by
  have h (i k : ℕ) (hi : i < 3) (hk : k < 3) :=
    (hI i hi).mul (hJ k hk)
  interval_cases j
  · exact h 0 0 (by decide) (by decide)
  · convert (h 1 0 (by decide) (by decide)).add (h 0 1 (by decide) (by decide)) using 1
    · rfl
    · simp only [R41_productTower]; ring
  · convert ((h 2 0 (by decide) (by decide)).add
      ((h 1 1 (by decide) (by decide)).const_mul (2:ℂ))).add (h 0 2 (by decide) (by decide)) using 1
    · rfl
    · simp only [R41_productTower]; ring

theorem R41_productTower_iterated {I J : ℕ→ℝ→ℂ} {S : Set ℝ} (hS : IsOpen S)
    (hI : ∀ θ ∈ S, ∀ j < 3, HasDerivAt (I j) (I (j+1) θ) θ)
    (hJ : ∀ θ ∈ S, ∀ j < 3, HasDerivAt (J j) (J (j+1) θ) θ)
    (j : ℕ) (hj : j ≤ 3) {θ : ℝ} (hθ : θ ∈ S) :
    iteratedDeriv j (I 0*J 0) θ = R41_productTower I J j θ := by
  induction j generalizing θ with
  | zero => rfl
  | succ j ih =>
    have H : ∀ᶠ η in 𝓝 θ, η ∈ S := hS.mem_nhds hθ
    have e := H.mono (fun y hy => ih (by omega) hy)
    change iteratedDeriv j (I 0*J 0) =ᶠ[𝓝 θ] R41_productTower I J j at e
    rw [iteratedDeriv_succ,e.deriv_eq]
    exact (R41_productTower_step (hI θ hθ) (hJ θ hθ) j (by omega)).deriv

noncomputable def R41_massInverseJet (N : ℕ) : ℕ→ℝ→ℝ
  | 0 => fun θ => (terminalTiltMoment N 0 θ)⁻¹
  | 1 => R41_terminalInverse1 N
  | 2 => R41_terminalInverse2 N
  | 3 => R41_terminalInverse3 N
  | _+4 => 0

theorem R41_massInverseJet_step (N : ℕ) (hN : 0 < N) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (j : ℕ) (hj : j < 3) :
    HasDerivAt (fun η => (R41_massInverseJet N j η:ℂ)) (R41_massInverseJet N (j+1) θ:ℂ) θ := by
  have hd : R41_terminalD (N:ℝ) θ ≠ 0 := by
    have : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    unfold R41_terminalD
    positivity
  have h : HasDerivAt (R41_massInverseJet N j) (R41_massInverseJet N (j+1) θ) θ := by
    interval_cases j
    · exact R41_terminalMass_inverse_hasDerivAt N hN h0 h1
    · exact R41_terminalInverse1_hasDerivAt N θ hd
    · exact R41_terminalInverse2_hasDerivAt N θ hd
  convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ h using 1 <;> rfl

theorem R41_massInverseJet_bound (N : ℕ) (hN : 0 < N) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ 1/2) (j : ℕ) (hj : j ≤ 3) :
    θ^j*‖(R41_massInverseJet N j θ:ℂ)‖ ≤ 24*(terminalTiltMoment N 0 θ)⁻¹ := by
  obtain ⟨hP,hA,hB,hC⟩ := R41_terminal_inverse_relative N hN h0 h1
  rw [Complex.norm_real,Real.norm_eq_abs]
  interval_cases j
  · simp only [pow_zero,one_mul,R41_massInverseJet,abs_of_pos hP]; linarith
  · simp only [pow_one,R41_massInverseJet]; linarith only [hA,hP]
  · simp only [R41_massInverseJet]; linarith only [hB,hP]
  · exact hC

noncomputable def R41_finiteTerminalDelta (N : ℕ) (a : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  (R41_massInverseJet N 0 θ:ℂ)*R41_terminalNumeratorMoment N a n 0 0 θ

theorem R41_finiteTerminalDelta_iterated (N : ℕ) (a θ : ℝ) (n j : ℕ)
    (hN : 0 < N) (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hn : 0 < n) (hj : j ≤ 3)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ)) (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    iteratedDeriv j (R41_finiteTerminalDelta N a n) θ =
      R41_productTower (fun i η => (R41_massInverseJet N i η:ℂ))
        (R41_momentTower (R41_terminalNumeratorMoment N a n) 0) j θ := by
  let I := fun i η => (R41_massInverseJet N i η:ℂ)
  let J := R41_momentTower (R41_terminalNumeratorMoment N a n) 0
  change iteratedDeriv j (I 0 * J 0) θ = R41_productTower I J j θ
  refine R41_productTower_iterated (I:=I) (J:=J) (S:=Ioo 0 (1/12)) isOpen_Ioo ?_ ?_ j hj ⟨h0,h1⟩
  · intro η hη k hk
    exact R41_massInverseJet_step N hN hη.1 (hη.2.trans (by norm_num)) k hk
  · intro η hη k hk
    refine R41_momentTower_step ?_ 0 k hk
    intro p i hi
    exact R41_actual_terminal_weighted_integral_step N p n a η ha hη.1 hη.2 hn hCut hSkew hErr i hi

#print axioms R41_finiteTerminalDelta_iterated
#print axioms R41_massInverseJet_bound
end StrongMaximalEndpoint
