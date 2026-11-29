import StrongMaximal.ChangedActionTiltWholeMajorant

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped ContDiff Topology

noncomputable def R41_fourierCoefficient (k : ℕ) (x u : ℝ) : ℂ :=
  Complex.exp (-(x:ℂ)*(u:ℂ)*Complex.I)*(-(u:ℂ)*Complex.I)^k

theorem R41_fourierCoefficient_norm (k : ℕ) (x u : ℝ) :
    ‖R41_fourierCoefficient k x u‖=|u|^k := by
  unfold R41_fourierCoefficient
  rw [norm_mul,norm_pow,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  have h : ‖Complex.exp (-(x:ℂ)*(u:ℂ)*Complex.I)‖=1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [h,one_mul]

noncomputable def R41_fourierJetKernel (a : ℝ) (t k j : ℕ) (x θ u : ℝ) : ℂ :=
  R41_fourierCoefficient k x u *
    iteratedDeriv j (fun η => (R41_trueCenteredFactor a η u)^t) θ

theorem R41_fourierJet_continuous_freq (a : ℝ) (t k j : ℕ) (x θ : ℝ) (hθ : θ<1) :
    Continuous (R41_fourierJetKernel a t k j x θ) := by
  have h := R41_eta_jet_continuous_freq (R41_trueCenteredFactor_joint_smooth.pow t) a θ hθ j
  have hC : Continuous (R41_fourierCoefficient k x) := by unfold R41_fourierCoefficient; fun_prop
  exact hC.mul h

theorem R41_iteratedDeriv_smooth_on_open {F : ℝ→ℂ} {S : Set ℝ}
    (hS : IsOpen S) (h : ContDiffOn ℝ ⊤ F S) (j : ℕ) :
    ContDiffOn ℝ ⊤ (iteratedDeriv j F) S := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen hS le_top

theorem R41_fourierKernel_eta_hasDerivAt (a : ℝ) (t k j : ℕ) (x θ u : ℝ) (hθ : θ<1) :
    HasDerivAt (fun η => R41_fourierJetKernel a t k j x η u)
      (R41_fourierJetKernel a t k (j+1) x θ u) θ := by
  let f := fun η => (R41_trueCenteredFactor a η u)^t
  have hf : ContDiffOn ℝ ⊤ f (Iio 1) :=
    R41_eta_slice_smooth (R41_trueCenteredFactor_joint_smooth.pow t) a u
  have hj := R41_iteratedDeriv_smooth_on_open isOpen_Iio hf j
  have ht : θ∈Iio (1:ℝ) := hθ
  have h := (((hj θ ht).contDiffAt (isOpen_Iio.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  unfold R41_fourierJetKernel
  rw [iteratedDeriv_succ]
  exact h.const_mul (R41_fourierCoefficient k x u)

theorem R41_fourierJet_norm (a : ℝ) (t k j : ℕ) (x θ u : ℝ) :
    ‖R41_fourierJetKernel a t k j x θ u‖=
      |u|^k*‖iteratedDeriv j (fun η => (R41_trueCenteredFactor a η u)^t) θ‖ := by
  unfold R41_fourierJetKernel
  rw [norm_mul,R41_fourierCoefficient_norm]

/-- The actual centered characteristic integral admits the indicated tilt
derivative on the full frequency line, not just on a finite interval. -/
theorem R41_fourier_integral_eta_step (a : ℝ) (t k j : ℕ) (x θ : ℝ)
    (ht : k+12≤t) (hj : j<3) (ha : |a|≤3) (hθ : 0<θ) (hθ' : θ<1/12) :
    HasDerivAt (fun η => ∫ u : ℝ, R41_fourierJetKernel a t k j x η u)
      (∫ u : ℝ, R41_fourierJetKernel a t k (j+1) x θ u) θ := by
  obtain ⟨G,hG,hB⟩ := R41_fourier_parameter_majorant t k ht
  let S := Ioo (0:ℝ) (1/12)
  have hs : S∈𝓝 θ := Ioo_mem_nhds hθ hθ'
  have H (η : ℝ) (hη : η∈S) : η<1 := hη.2.trans (by norm_num)
  have cb (η u : ℝ) (hη : η∈S) (r : ℕ) (hr : r≤3) :
      ‖R41_fourierJetKernel a t k r x η u‖≤G u := by
    rw [R41_fourierJet_norm]
    exact hB a η u r ha hη.1.le hη.2.le hr
  have hn : θ∈S := ⟨hθ,hθ'⟩
  have hF : AEStronglyMeasurable (R41_fourierJetKernel a t k j x θ) :=
    (R41_fourierJet_continuous_freq a t k j x θ (H θ hn)).aestronglyMeasurable
  have hI := hG.mono' hF (Eventually.of_forall fun u => cb θ u hn j hj.le)
  have HH : ∀ᶠ η in 𝓝 θ, η∈S := hs
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (HH.mono (fun η hη => (R41_fourierJet_continuous_freq a t k j x η (H η hη)).aestronglyMeasurable))
    hI ((R41_fourierJet_continuous_freq a t k (j+1) x θ (H θ hn)).aestronglyMeasurable)
    (Eventually.of_forall fun u η hη => cb η u hη (j+1) (by omega)) hG
    (Eventually.of_forall fun u η hη => R41_fourierKernel_eta_hasDerivAt a t k j x η u (H η hη))).2

theorem R41_fourier_integral_eta_iterated (a : ℝ) (t k j : ℕ) (x θ : ℝ)
    (ht : k+12≤t) (hj : j≤3) (ha : |a|≤3) (hθ : 0<θ) (hθ' : θ<1/12) :
    iteratedDeriv j (fun η => ∫ u : ℝ, R41_fourierJetKernel a t k 0 x η u) θ =
      ∫ u : ℝ, R41_fourierJetKernel a t k j x θ u := by
  induction j generalizing θ with
  | zero => rfl
  | succ j ih =>
    have HH : ∀ᶠ η in 𝓝 θ, η∈Ioo (0:ℝ) (1/12) := Ioo_mem_nhds hθ hθ'
    have h : iteratedDeriv j (fun η => ∫ u : ℝ, R41_fourierJetKernel a t k 0 x η u) =ᶠ[𝓝 θ]
        (fun η => ∫ u : ℝ, R41_fourierJetKernel a t k j x η u) :=
      HH.mono (fun η hη => ih η (by omega) hη.1 hη.2)
    rw [iteratedDeriv_succ,h.deriv_eq]
    exact (R41_fourier_integral_eta_step a t k j x θ ht (by omega) ha hθ hθ').deriv

#print axioms R41_fourier_integral_eta_step
#print axioms R41_fourier_integral_eta_iterated
end StrongMaximalEndpoint
