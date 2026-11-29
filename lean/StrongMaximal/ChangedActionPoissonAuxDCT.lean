import StrongMaximal.ChangedActionPoissonAuxJet

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R41_auxSpectralJet_continuous_freq (a b d : ℝ) (t j : ℕ) (η : ℝ) (hη : η < 1) :
    Continuous (R41_auxSpectralJet a b d t j η) :=
  R41_eta_jet_continuous_freq (R41_auxSpectralKernel_joint_smooth b d t) a η hη j

theorem R41_auxSpectralJet_integrable (a b d : ℝ) (t j : ℕ) (η : ℝ)
    (ht : 13 ≤ t) (ha : |a| ≤ 3) (h0 : 0 ≤ η) (h1 : η ≤ 1/12) (hd : |d| ≤ 2) (hj : j ≤ 3) :
    Integrable (R41_auxSpectralJet a b d t j η) := by
  obtain ⟨G,hG,hB⟩ := R41_auxSpectralJet_majorant t ht
  exact hG.mono' (R41_auxSpectralJet_continuous_freq a b d t j η (by linarith)).aestronglyMeasurable
    (Eventually.of_forall fun u => hB a η u b d j ha h0 h1 hd hj)

noncomputable def R41_auxSpectralIntegral (a b d : ℝ) (t j : ℕ) (η : ℝ) : ℂ :=
  ((2*Real.pi)⁻¹:ℝ) • ∫ u : ℝ, R41_auxSpectralJet a b d t j η u

theorem R41_auxSpectralIntegral_step (a b d : ℝ) (t j : ℕ) (θ : ℝ)
    (ht : 13 ≤ t) (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hd : |d| ≤ 2) (hj : j < 3) :
    HasDerivAt (R41_auxSpectralIntegral a b d t j) (R41_auxSpectralIntegral a b d t (j+1) θ) θ := by
  obtain ⟨G,hG,hB⟩ := R41_auxSpectralJet_majorant t ht
  let S := Ioo (0:ℝ) (1/12)
  have hS : ∀ᶠ η in 𝓝 θ, η∈S := Ioo_mem_nhds h0 h1
  have h (η : ℝ) (hη : η∈S) (j : ℕ) : AEStronglyMeasurable (R41_auxSpectralJet a b d t j η) volume :=
    (R41_auxSpectralJet_continuous_freq a b d t j η (hη.2.trans (by norm_num))).aestronglyMeasurable
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=(volume:Measure ℝ)) (F:=R41_auxSpectralJet a b d t j) (F':=R41_auxSpectralJet a b d t (j+1))
    (bound:=G) hS (hS.mono (fun η hη => h η hη j))
    (R41_auxSpectralJet_integrable a b d t j θ ht ha h0.le h1.le hd hj.le)
    (h θ ⟨h0,h1⟩ (j+1))
    (Eventually.of_forall fun u η hη => hB a η u b d (j+1) ha hη.1.le hη.2.le hd (by omega))
    hG (Eventually.of_forall fun u η hη =>
      R41_auxSpectralJet_hasDerivAt a b d t j η u (hη.2.trans (by norm_num)))).2
  exact H.const_smul ((2*Real.pi)⁻¹:ℝ)

theorem R41_auxSpectralIntegral_iterated (a b d : ℝ) (t j : ℕ) (θ : ℝ)
    (ht : 13 ≤ t) (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hd : |d| ≤ 2) (hj : j ≤ 3) :
    iteratedDeriv j (R41_auxSpectralIntegral a b d t 0) θ =
      R41_auxSpectralIntegral a b d t j θ := by
  induction j generalizing θ with
  | zero => rfl
  | succ j ih =>
    have H : ∀ᶠ η in 𝓝 θ, η∈Ioo (0:ℝ) (1/12) := Ioo_mem_nhds h0 h1
    have e : iteratedDeriv j (R41_auxSpectralIntegral a b d t 0) =ᶠ[𝓝 θ]
        R41_auxSpectralIntegral a b d t j := H.mono (fun η hη => ih η hη.1 hη.2 (by omega))
    rw [iteratedDeriv_succ,e.deriv_eq]
    exact (R41_auxSpectralIntegral_step a b d t j θ ht ha h0 h1 hd (by omega)).deriv

theorem R41_auxSpectralIntegral_continuousAt (a b d : ℝ) (t j : ℕ) (θ : ℝ)
    (ht : 13 ≤ t) (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hd : |d| ≤ 2) (hj : j ≤ 3) :
    ContinuousAt (R41_auxSpectralIntegral a b d t j) θ := by
  obtain ⟨G,hG,hB⟩ := R41_auxSpectralJet_majorant t ht
  have H : ∀ᶠ η in 𝓝 θ, η∈Ioo (0:ℝ) (1/12) := Ioo_mem_nhds h0 h1
  unfold R41_auxSpectralIntegral
  refine ContinuousAt.const_smul (g:=fun η => ∫ u : ℝ, R41_auxSpectralJet a b d t j η u) ?_ ((2*Real.pi)⁻¹:ℝ)
  refine continuousAt_of_dominated (bound:=G) (μ:=(volume:Measure ℝ))
    (H.mono (fun η hη => (R41_auxSpectralJet_continuous_freq a b d t j η
      (hη.2.trans (by norm_num))).aestronglyMeasurable))
    (H.mono (fun η hη => Eventually.of_forall fun u => hB a η u b d j ha hη.1.le hη.2.le hd hj)) hG ?_
  exact Eventually.of_forall fun u => (R41_auxSpectralJet_hasDerivAt a b d t j θ u (by linarith)).continuousAt

theorem R41_auxSpectralIntegral_contDiffOn (a b d : ℝ) (t j r : ℕ)
    (ht : 13 ≤ t) (ha : |a| ≤ 3) (hd : |d| ≤ 2) (hjr : j+r ≤ 3) :
    ContDiffOn ℝ r (R41_auxSpectralIntegral a b d t j) (Ioo 0 (1/12)) := by
  induction r generalizing j with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun θ hθ => (R41_auxSpectralIntegral_continuousAt a b d t j θ ht ha hθ.1 hθ.2 hd
      (by omega)).continuousWithinAt
  | succ r ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun θ hθ => ?_,by simp,?_⟩
    · exact (R41_auxSpectralIntegral_step a b d t j θ ht ha hθ.1 hθ.2 hd
        (by omega)).differentiableAt.differentiableWithinAt
    · apply (ih (j+1) (by omega)).congr
      intro θ hθ
      exact (R41_auxSpectralIntegral_step a b d t j θ ht ha hθ.1 hθ.2 hd (by omega)).deriv

#print axioms R41_auxSpectralIntegral_iterated
#print axioms R41_auxSpectralIntegral_contDiffOn
end StrongMaximalEndpoint
