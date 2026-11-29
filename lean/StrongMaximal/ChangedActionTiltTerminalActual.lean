import StrongMaximal.ChangedActionTiltTerminalDCT

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

noncomputable def R41_actualCorrectionJet (a : ℝ) (n j : ℕ) (θ u : ℝ) : ℂ :=
  iteratedDeriv j (R41_densityCorrectionAt a n (-u)) θ

theorem R41_actualCorrectionJet_hasDerivAt
    (a : ℝ) (n j : ℕ) (θ u : ℝ)
    (ha : |a| ≤ 3) (h0 : 0 < θ) (h1 : θ < 1/12) (hn : 0 < n) (hj : j < 3)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    HasDerivAt (fun η => R41_actualCorrectionJet a n j η u)
      (R41_actualCorrectionJet a n (j+1) θ u) θ := by
  let S := Ioo (0:ℝ) (1/12)
  let H := R41_densityCorrectionAt a n (-u)
  have hS : IsOpen S := isOpen_Ioo
  have hh : ContDiffOn ℝ (3:ℕ) H S := by
    intro η hη
    exact (R41_densityCorrectionAt_contDiffAt a n (-u) η ha hη.1 hη.2 hn hCut hSkew hErr).contDiffWithinAt
  have hd := ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hS.uniqueDiffOn).mp hh).2 j hj
  have he := iteratedDerivWithin_of_isOpen (f:=H) (n:=j) hS
  have hd' := (hd.congr he.symm θ ⟨h0,h1⟩).differentiableAt (hS.mem_nhds ⟨h0,h1⟩)
  change HasDerivAt (iteratedDeriv j H) (iteratedDeriv (j+1) H θ) θ
  rw [iteratedDeriv_succ]
  exact hd'.hasDerivAt

theorem R41_actual_terminal_weighted_integral_step :
    ∀ (N p n : ℕ) (a θ : ℝ),
      |a| ≤ 3 → 0 < θ → θ < 1/12 → 0 < n →
      (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ) →
      ∀ j < 3,
      HasDerivAt (fun η => ∫ u : ℝ, R41_wJet N p j (R41_actualCorrectionJet a n) η u)
        ((∫ u : ℝ, R41_wJet N (p+1) j (R41_actualCorrectionJet a n) θ u) +
          ∫ u : ℝ, R41_wJet N p (j+1) (R41_actualCorrectionJet a n) θ u) θ := by
  obtain ⟨C,hC,hB⟩ := R41_actual_density_normalized_eta_bound
  intro N p n a θ ha h0 h1 hn hCut hSkew hErr j hj
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  apply R41_wJet_integral_hasDerivAt N p j _ θ (C/n) h0 h1 hj (div_nonneg hC hnr.le)
  · intro η hη i hi
    exact ((R41_densityCorrectionAt_jet_continuous a n i η ha hη.1 hη.2 hn hi hCut hSkew hErr).comp
      continuous_neg).aestronglyMeasurable
  · intro η hη i hi u
    unfold R41_actualCorrectionJet R41_densityCorrectionAt
    have h := hB a η n i (-u) ha hη.1 hη.2 hn hi hCut hSkew hErr
    simpa only [R41_densityCorrectionAt,abs_neg,neg_sq,div_mul_eq_mul_div] using h
  · intro η hη u
    exact R41_actualCorrectionJet_hasDerivAt a n j η u ha hη.1 hη.2 hn hj hCut hSkew hErr

#print axioms R41_actualCorrectionJet_hasDerivAt
#print axioms R41_actual_terminal_weighted_integral_step
end StrongMaximalEndpoint
