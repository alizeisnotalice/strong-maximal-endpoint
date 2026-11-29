import StrongMaximal.ChangedActionPoissonAuxDCT

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R41_powerJetSize_integrable (a θ : ℝ) (t k j : ℕ)
    (ht : k+12 ≤ t) (ha : |a| ≤ 3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/12) (hj : j ≤ 3) :
    Integrable (fun u : ℝ => |u|^k * R41_powerJetSize a θ u t j) := by
  refine (R41_fourierJet_integrable a t k j 0 θ ht hj ha h0 h1).norm.congr
    (Eventually.of_forall fun u => ?_)
  exact R41_fourierJet_norm a t k j 0 θ u

theorem R41_auxSpectralIntegral_abs_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b d θ : ℝ) (n j : ℕ),
      |a| ≤ 3 → |d| ≤ 2 → 0 ≤ θ → θ ≤ 1/12 → 0 < n → j ≤ 3 →
      ‖R41_auxSpectralIntegral a b d (n+14) j θ‖ ≤ C/Real.sqrt (n:ℝ) := by
  obtain ⟨B,hB,hBnd⟩ := R41_auxSpectralJet_weighted
  obtain ⟨A₀,hA₀,hC₀⟩ := R41_actual_power_abs_integral 0 (by decide)
  obtain ⟨A₁,hA₁,hC₁⟩ := R41_actual_power_abs_integral 1 (by decide)
  let Z := (2*Real.pi)⁻¹
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine ⟨Z*(B*(4*(A₀+A₁))),by positivity,?_⟩
  intro a b d θ n j ha hd h0 h1 hn hj
  let J := R41_auxSpectralJet a b d (n+14) j θ
  let U (p : ℕ) (u : ℝ) := (1+|u|)*R41_powerJetSize a θ u (n+14) p
  have hJ := R41_auxSpectralJet_integrable a b d (n+14) j θ (by omega) ha h0 h1 hd hj
  have hE (p : ℕ) (u : ℝ) : U p u =
      (|u|^0 + |u|^1)*R41_powerJetSize a θ u (n+14) p := by simp [U]
  have hI (p : ℕ) (hp : p ∈ Finset.range 4) : Integrable (U p) := by
    have hl : p ≤ 3 := by have H := Finset.mem_range.mp hp; omega
    refine ((R41_powerJetSize_integrable a θ (n+14) 0 p (by omega) ha h0 h1 hl).add
      (R41_powerJetSize_integrable a θ (n+14) 1 p (by omega) ha h0 h1 hl)).congr
      (Eventually.of_forall fun u => ?_)
    exact ((hE p u).trans (add_mul _ _ _)).symm
  have hU (p : ℕ) (hp : p ∈ Finset.range 4) : (∫ u, U p u) ≤ (A₀+A₁)/Real.sqrt (n:ℝ) := by
    have hl : p ≤ 3 := by have H := Finset.mem_range.mp hp; omega
    simp_rw [hE,add_mul]
    rw [integral_add (R41_powerJetSize_integrable a θ (n+14) 0 p (by omega) ha h0 h1 hl)
      (R41_powerJetSize_integrable a θ (n+14) 1 p (by omega) ha h0 h1 hl),add_div]
    exact add_le_add (hC₀ a θ n p ha h0 h1 hn hl) (hC₁ a θ n p ha h0 h1 hn hl)
  have hSum : Integrable (fun u => ∑ p ∈ Finset.range 4, U p u) :=
    integrable_finsetSum _ hI
  have H : ‖∫ u : ℝ, J u‖ ≤ B*(4*((A₀+A₁)/Real.sqrt (n:ℝ))) := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hJ.norm (hSum.const_mul B)
      (fun u => hBnd a θ u b d (n+14) j ha h0 h1 hd hj)).trans ?_)
    rw [integral_const_mul,integral_finsetSum _ hI]
    have H := Finset.sum_le_sum hU
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] at H
    exact mul_le_mul_of_nonneg_left H hB
  unfold R41_auxSpectralIntegral
  rw [norm_smul,Real.norm_of_nonneg hZ]
  exact (mul_le_mul_of_nonneg_left H hZ).trans_eq (by ring)

theorem R41_auxPhysicalDensity_center_value (a θ b : ℝ) (k t : ℕ)
    (ht : 12 ≤ k+1) (ha : |a| ≤ 3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/12) :
    (R41_auxPhysicalDensity a θ (k+2) (k+1) t b 0:ℂ) =
      R41_auxSpectralIntegral a b ((t:ℝ)-((k+1:ℕ):ℝ)) (k+1) 0 θ := by
  rw [R41_auxPhysicalDensity_invert_center a θ b k t ht ha h0 h1]
  unfold R41_auxSpectralIntegral
  simp_rw [R41_auxSpectralKernel_eq,R41_auxSpectralJet,iteratedDeriv_zero]

theorem R41_auxPhysicalDensity_center_jets :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ b : ℝ) (n t j : ℕ),
      |a| ≤ 3 → 0 < θ → θ < 1/12 → 0 < n → j ≤ 3 →
      |(t:ℝ)-((n+14:ℕ):ℝ)| ≤ 2 →
      ContDiffAt ℝ 3 (fun η => (R41_auxPhysicalDensity a η (n+15) (n+14) t b 0:ℂ)) θ ∧
      ‖iteratedDeriv j (fun η => (R41_auxPhysicalDensity a η (n+15) (n+14) t b 0:ℂ)) θ‖ ≤
        C/Real.sqrt (n:ℝ) := by
  obtain ⟨C,hC,hB⟩ := R41_auxSpectralIntegral_abs_bound
  refine ⟨C,hC,?_⟩
  intro a θ b n t j ha h0 h1 hn hj hd
  let d := (t:ℝ)-((n+14:ℕ):ℝ)
  let f := fun η => (R41_auxPhysicalDensity a η (n+15) (n+14) t b 0:ℂ)
  let g := R41_auxSpectralIntegral a b d (n+14)
  have H : ∀ᶠ η in 𝓝 θ, η∈Ioo (0:ℝ) (1/12) := Ioo_mem_nhds h0 h1
  have e : f =ᶠ[𝓝 θ] g 0 := by
    filter_upwards [H] with η hη
    simpa only [f,g,d,show n+13+2=n+15 by omega,show n+13+1=n+14 by omega]
      using R41_auxPhysicalDensity_center_value a η b (n+13) t (by omega) ha hη.1.le hη.2.le
  have hc := R41_auxSpectralIntegral_contDiffOn a b d (n+14) 0 3 (by omega) ha hd (by decide)
  refine ⟨((hc θ ⟨h0,h1⟩).contDiffAt H).congr_of_eventuallyEq e,?_⟩
  change ‖iteratedDeriv j f θ‖ ≤ _
  rw [e.iteratedDeriv_eq,R41_auxSpectralIntegral_iterated a b d (n+14) j θ (by omega) ha h0 h1 hd hj]
  exact hB a b d θ n j ha hd h0.le h1.le hn hj

#print axioms R41_auxPhysicalDensity_center_jets
end StrongMaximalEndpoint
