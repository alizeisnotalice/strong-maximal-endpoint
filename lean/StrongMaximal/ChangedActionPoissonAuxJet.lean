import StrongMaximal.ChangedActionPoissonAuxIntegral

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

noncomputable def R41_auxSpectralJet (a b d : ℝ) (t j : ℕ) (η u : ℝ) : ℂ :=
  iteratedDeriv j (fun v => R41_auxSpectralKernel a b d t v u) η

theorem R41_auxSpectralJet_hasDerivAt (a b d : ℝ) (t j : ℕ) (η u : ℝ) (hη : η < 1) :
    HasDerivAt (fun v => R41_auxSpectralJet a b d t j v u)
      (R41_auxSpectralJet a b d t (j+1) η u) η := by
  have hs := R41_iteratedDeriv_smooth_on_open isOpen_Iio
    (R41_eta_slice_smooth (R41_auxSpectralKernel_joint_smooth b d t) a u) j
  have H := ((hs η hη).contDiffAt (isOpen_Iio.mem_nhds hη)).differentiableAt (by simp)
  unfold R41_auxSpectralJet
  rw [iteratedDeriv_succ]
  exact H.hasDerivAt

noncomputable def R41_powerJetSize (a η u : ℝ) (t p : ℕ) : ℝ :=
  ‖iteratedDeriv p (fun v => (R41_trueCenteredFactor a v u)^t) η‖

theorem R41_auxSpectralJet_weighted :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a η u b d : ℝ) (t j : ℕ),
      |a| ≤ 3 → 0 ≤ η → η ≤ 1/12 → |d| ≤ 2 → j ≤ 3 →
      ‖R41_auxSpectralJet a b d t j η u‖ ≤ C *
        ∑ p ∈ Finset.range 4, ((1+|u|)*R41_powerJetSize a η u t p) := by
  obtain ⟨D,hD,hA⟩ := R41_auxAmplitude_global_jet
  refine ⟨8*D,by positivity,?_⟩
  intro a η u b d t j ha h0 h1 hd hj
  let f := fun v => (R41_trueCenteredFactor a v u)^t
  let g := R41_auxAmplitude a u b d
  let B := ∑ p ∈ Finset.range 4, ((1+|u|)*R41_powerJetSize a η u t p)
  have hh : η < 1 := by linarith
  have hf := R41_eta_slice_smooth (R41_trueCenteredFactor_joint_smooth.pow t) a u
  have hf' : ContDiffAt ℝ j f η :=
    ((hf η hh).contDiffAt (isOpen_Iio.mem_nhds hh)).of_le le_top
  have hg : ContDiffAt ℝ j g η := (R41_auxAmplitude_contDiffAt a u b d η hh).of_le le_top
  change ‖iteratedDeriv j (f*g) η‖ ≤ 8*D*B
  rw [iteratedDeriv_mul hf' hg]
  refine (norm_sum_le _ _).trans ?_
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => by unfold R41_powerJetSize; positivity)
  calc
    _ ≤ ∑ p ∈ Finset.range (j+1), (j.choose p:ℝ)*(D*B) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' : p ≤ 3 := by have h := Finset.mem_range.mp hp; omega
      have he : (1+|u|)*‖iteratedDeriv p f η‖ ≤ B :=
        Finset.single_le_sum (f:=fun i => (1+|u|)*R41_powerJetSize a η u t i)
          (fun _ _ => by unfold R41_powerJetSize; positivity)
          (Finset.mem_range.mpr (by omega : p<4))
      have hg' := hA a η u b d (j-p) ha h0 h1 hd ((Nat.sub_le _ _).trans hj)
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      calc
        _ ≤ (j.choose p:ℝ)*‖iteratedDeriv p f η‖*(D*(1+|u|)) :=
          mul_le_mul_of_nonneg_left hg' (by positivity)
        _ = (j.choose p:ℝ)*(D*((1+|u|)*‖iteratedDeriv p f η‖)) := by ring
        _ ≤ _ := by gcongr
    _ = (2:ℝ)^j*(D*B) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
    _ ≤ _ := by
      have H : (2:ℝ)^j ≤ 8 := by interval_cases j <;> norm_num
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right H (mul_nonneg hD hB)

theorem R41_auxSpectralJet_majorant (t : ℕ) (ht : 13 ≤ t) :
    ∃ G : ℝ→ℝ, Integrable G ∧ ∀ (a η u b d : ℝ) (j : ℕ),
      |a| ≤ 3 → 0 ≤ η → η ≤ 1/12 → |d| ≤ 2 → j ≤ 3 →
      ‖R41_auxSpectralJet a b d t j η u‖ ≤ G u := by
  obtain ⟨C,hC,hB⟩ := R41_auxSpectralJet_weighted
  obtain ⟨G0,hG0,hB0⟩ := R41_fourier_parameter_majorant t 0 (by omega)
  obtain ⟨G1,hG1,hB1⟩ := R41_fourier_parameter_majorant t 1 (by omega)
  refine ⟨fun u => (4*C)*(G0 u+G1 u), (hG0.add hG1).const_mul _,?_⟩
  intro a η u b d j ha h0 h1 hd hj
  refine (hB a η u b d t j ha h0 h1 hd hj).trans ?_
  have H (p : ℕ) (hp : p ∈ Finset.range 4) :
      (1+|u|)*R41_powerJetSize a η u t p ≤ G0 u+G1 u := by
    have hk : p ≤ 3 := by have h := Finset.mem_range.mp hp; omega
    have H0 := hB0 a η u p ha h0 h1 hk
    have H1 := hB1 a η u p ha h0 h1 hk
    simp only [pow_zero,pow_one,one_mul] at H0 H1
    unfold R41_powerJetSize
    linarith only [H0,H1]
  have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum H) hC
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith only [h]

#print axioms R41_auxSpectralJet_weighted
#print axioms R41_auxSpectralJet_majorant
end StrongMaximalEndpoint
