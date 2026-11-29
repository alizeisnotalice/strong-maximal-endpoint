import StrongMaximal.ChangedActionTiltTerminalKernel

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

noncomputable def R41_wJet (N p j : ℕ) (F : ℕ→ℝ→ℝ→ℂ) (η u : ℝ) : ℂ :=
  ((u^p*R41_terminalW N η u:ℝ):ℂ)*F j η u

theorem R41_wJet_bound {N p j : ℕ} {F : ℕ→ℝ→ℝ→ℂ} {η u A : ℝ}
    (hF : ‖F j η u‖ ≤ A*(|u|+u^2)) :
    ‖R41_wJet N p j F η u‖ ≤ A*(|u|^p*(|u|+u^2)*R41_terminalW N η u) := by
  unfold R41_wJet
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,
    abs_of_nonneg (R41_terminalW_nonneg N η u)]
  exact (mul_le_mul_of_nonneg_left hF (by positivity [R41_terminalW_nonneg N η u])).trans_eq (by ring)

theorem R41_wJet_measurable {N p j : ℕ} {F : ℕ→ℝ→ℝ→ℂ} {η : ℝ}
    (hF : AEStronglyMeasurable (F j η) volume) :
    AEStronglyMeasurable (R41_wJet N p j F η) volume := by
  have hw : Measurable (R41_terminalW N η) := (measurable_terminalTiltWeight N η).ennreal_toReal
  exact (Complex.continuous_ofReal.measurable.comp ((measurable_id.pow_const p).mul hw)).aestronglyMeasurable.mul hF

theorem R41_wJet_integrable {N p j : ℕ} {F : ℕ→ℝ→ℝ→ℂ} {η A : ℝ}
    (h0 : 0 < η) (h1 : η < 1)
    (hm : AEStronglyMeasurable (F j η) volume) (hA : ∀ u, ‖F j η u‖ ≤ A*(|u|+u^2)) :
    Integrable (R41_wJet N p j F η) := by
  exact ((R41_terminal_moment_polynomial_integrable N p h0 h1).const_mul A).mono'
    (R41_wJet_measurable hm) (Eventually.of_forall fun u => R41_wJet_bound (hA u))

set_option maxHeartbeats 500000 in
/-- Differentiation of the actual finite-terminal weighted correction moments. -/
theorem R41_wJet_integral_hasDerivAt (N p j : ℕ) (F : ℕ→ℝ→ℝ→ℂ) (θ A : ℝ)
    (h0 : 0 < θ) (h1 : θ < 1/12) (hj : j < 3) (hA : 0 ≤ A)
    (hm : ∀ η ∈ Ioo (0:ℝ) (1/12), ∀ i ≤ 3, AEStronglyMeasurable (F i η) volume)
    (hB : ∀ η ∈ Ioo (0:ℝ) (1/12), ∀ i ≤ 3, ∀ u, ‖F i η u‖ ≤ A*(|u|+u^2))
    (hD : ∀ η ∈ Ioo (0:ℝ) (1/12), ∀ u, HasDerivAt (fun b => F j b u) (F (j+1) η u) η) :
    HasDerivAt (fun η => ∫ u : ℝ, R41_wJet N p j F η u)
      ((∫ u : ℝ, R41_wJet N (p+1) j F θ u) + ∫ u : ℝ, R41_wJet N p (j+1) F θ u) θ := by
  let l := θ/2
  let r := (θ+1/12)/2
  let S := Ioo l r
  have hl0 : 0 < l := by unfold l; positivity
  have hlθ : l < θ := by unfold l; linarith
  have hθr : θ < r := by unfold r; linarith
  have hr1 : r < (1/12:ℝ) := by unfold r; linarith
  have hS : S ∈ 𝓝 θ := Ioo_mem_nhds hlθ hθr
  have hS' (η : ℝ) (hη : η ∈ S) : η ∈ Ioo (0:ℝ) (1/12) :=
    ⟨hl0.trans hη.1,hη.2.trans hr1⟩
  let B (p : ℕ) (v : ℝ) (u : ℝ) := A*(|u|^p*(|u|+u^2)*R41_terminalW N v u)
  let G (u : ℝ) := B (p+1) l u+B (p+1) r u+(B p l u+B p r u)
  have hBI (k : ℕ) (v : ℝ) (hv : 0 < v) (hv' : v < 1) : Integrable (B k v) :=
    (R41_terminal_moment_polynomial_integrable N k hv hv').const_mul A
  have hG : Integrable G :=
    ((hBI (p+1) l hl0 (by linarith)).add (hBI (p+1) r (h0.trans hθr) (by linarith))).add
      ((hBI p l hl0 (by linarith)).add (hBI p r (h0.trans hθr) (by linarith)))
  have bd (η : ℝ) (hη : η ∈ S) (k i : ℕ) (hi : i≤3) (u : ℝ) :
      ‖R41_wJet N k i F η u‖ ≤ B k l u+B k r u := by
    refine (R41_wJet_bound (hB η (hS' η hη) i hi u)).trans ?_
    have h := mul_le_mul_of_nonneg_left (R41_terminalW_endpoints N hη.1.le hη.2.le u)
      (show 0 ≤ A*(|u|^k*(|u|+u^2)) by positivity)
    have he : A*(|u|^k*(|u|+u^2))*(R41_terminalW N l u+R41_terminalW N r u) = B k l u+B k r u := by dsimp [B]; ring
    simpa only [mul_assoc] using h.trans_eq he
  have a (η : ℝ) (hη : η ∈ Ioo (0:ℝ) (1/12)) (k i : ℕ) (hi : i ≤ 3) :
      AEStronglyMeasurable (R41_wJet N k i F η) volume := R41_wJet_measurable (hm η hη i hi)
  have d (η : ℝ) (hη : η ∈ S) (u : ℝ) :
      HasDerivAt (fun v => R41_wJet N p j F v u)
        (R41_wJet N (p+1) j F η u+R41_wJet N p (j+1) F η u) η := by
    convert (R41_terminalW_hasDerivAt N p η u).mul (hD η (hS' η hη) u) using 1
    · rfl
    · unfold R41_wJet; ring
  have hx : θ ∈ Ioo (0:ℝ) (1/12) := ⟨h0,h1⟩
  have hI (k i : ℕ) (hi : i≤3) : Integrable (R41_wJet N k i F θ) :=
    R41_wJet_integrable h0 (by linarith) (hm θ hx i hi) (hB θ hx i hi)
  have hs : ∀ᶠ η in 𝓝 θ, η ∈ S := hS
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume:Measure ℝ)) (F := R41_wJet N p j F)
    (F' := fun η u => R41_wJet N (p+1) j F η u + R41_wJet N p (j+1) F η u)
    (bound := G) hS
    (hs.mono (fun η hη => a η (hS' η hη) p j hj.le))
    (hI p j hj.le) ((a θ hx (p+1) j hj.le).add (a θ hx p (j+1) (by omega)))
    (Eventually.of_forall fun u η hη =>
      (norm_add_le _ _).trans (add_le_add (bd η hη (p+1) j hj.le u)
        (bd η hη p (j+1) (by omega) u))) hG
    (Eventually.of_forall fun u η hη => d η hη u)).2
  rwa [integral_add (hI (p+1) j hj.le) (hI p (j+1) (by omega))] at H

#print axioms R41_wJet_integral_hasDerivAt
end StrongMaximalEndpoint
