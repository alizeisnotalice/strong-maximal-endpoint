import StrongMaximal.ChangedActionR36AuxSecond
import StrongMaximal.ChangedActionR43CubicFreq

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter Complex
open scoped ContDiff

set_option maxHeartbeats 2800000 in
/-- Third spatial derivative of the Fourier integral, with the same
fixed multiplier as for the first two derivatives. -/
theorem R43_spatial_integral_third (K : ℝ→ℂ) (hK : Integrable K)
    (h₁ : Integrable (fun u : ℝ => |u| * ‖K u‖))
    (h₂ : Integrable (fun u : ℝ => |u|^2*‖K u‖))
    (h₃ : Integrable (fun u : ℝ => |u|^3*‖K u‖)) (x : ℝ) :
    HasDerivAt (deriv (deriv (fun y => ∫ u : ℝ,K u*R36_spatialOsc y u)))
      (∫ u : ℝ,K u*((-(u:ℂ))*Complex.I)^3*R36_spatialOsc x u) x := by
  let M := fun u : ℝ => (-(u:ℂ))*Complex.I
  let F := fun y => ∫ u : ℝ,K u*R36_spatialOsc y u
  let L := fun u => K u*(M u)^2
  have hM : Continuous M := by unfold M; fun_prop
  have hMn (u : ℝ) : ‖M u‖=|u| := by
    unfold M
    rw [norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hLn (u : ℝ) : ‖L u‖=|u|^2*‖K u‖ := by unfold L; rw [norm_mul,norm_pow,hMn,mul_comm]
  have hL : Integrable L :=
    h₂.mono' (hK.aestronglyMeasurable.mul (hM.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun u => (hLn u).le)
  have hL' : Integrable (fun u : ℝ => |u| * ‖L u‖) := by
    refine h₃.congr (Eventually.of_forall fun u => ?_)
    change |u|^3*‖K u‖ = |u| * ‖L u‖
    rw [hLn]
    ring
  have e : deriv (deriv F)=fun y => ∫ u : ℝ,L u*R36_spatialOsc y u := by
    funext y
    exact (R36_spatial_integral_second K hK h₁ h₂ y).deriv
  change HasDerivAt (deriv (deriv F)) _ x
  rw [e]
  convert (R36_spatial_integral_hasDerivAt L hL hL' x) using 1
  apply integral_congr_ae
  filter_upwards with u
  change K u*(M u)^3*R36_spatialOsc x u=L u*(M u*R36_spatialOsc x u)
  unfold L
  ring

theorem R43_contDiff_three_of_successive (f : ℝ→ℝ)
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (deriv f))
    (h₃ : Differentiable ℝ (deriv (deriv f)))
    (hC : Continuous (deriv (deriv (deriv f)))) : ContDiff ℝ 3 f := by
  have hc₁ : ContDiff ℝ 1 (deriv (deriv f)) := contDiff_one_iff_deriv.mpr ⟨h₃,hC⟩
  have hc₂ : ContDiff ℝ 2 (deriv f) := by
    rw [show (2:ℕ∞ω)=1+1 by norm_num,contDiff_succ_iff_deriv]
    exact ⟨h₂,by simp,hc₁⟩
  rw [show (3:ℕ∞ω)=2+1 by norm_num,contDiff_succ_iff_deriv]
  exact ⟨h₁,by simp,hc₂⟩

set_option maxHeartbeats 3800000 in
/-- The actual third derivative for all translations in a common nonnegative
tilt, with the sharp t^{-2} spectral rate. -/
theorem R43_aux_spatial_third_full :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ b : ℝ) (n t : ℕ),
      |a|≤3 → 0≤θ → θ≤1/12 → 0<n →
      let f := R41_auxPhysicalDensity a θ (n+15) (n+14) t b
      ContDiff ℝ 3 f ∧ ∀ x, ∃ d, HasDerivAt (deriv (deriv f)) d x ∧ |d| ≤ C/(Real.sqrt (n:ℝ))^4 := by
  obtain ⟨C,hC,hBound⟩ := R43_spatial_freq_norm_cubic 3 (by decide)
  refine ⟨(2*Real.pi)⁻¹*C,by positivity [Real.pi_pos],?_⟩
  intro a θ b n t ha h0 h1 hn f
  let k := n+13
  let K := R41_auxFourierKernel a θ b k t
  let I := fun x => ∫ u : ℝ,K u*R36_spatialOsc x u
  let A := ((2*Real.pi)⁻¹:ℝ)
  have hk : k+1=n+14 := by unfold k; omega
  have hθ : θ<1 := by linarith
  have hK : Integrable K := R41_auxFourier_integrable a θ b k t (by omega) ha h0 h1
  have hD (j : ℕ) (hj : j≤3) : Integrable (fun u : ℝ => |u|^j*‖(R41_trueCenteredFactor a θ u)^(k+1)‖) := by
    refine (R41_fourierJet_integrable a (k+1) j 0 0 θ (by omega) (by decide) ha h0 h1).norm.congr ?_
    filter_upwards with u
    rw [R41_fourierJet_norm,iteratedDeriv_zero]
  have hB (j : ℕ) (hj : j≤3) : Integrable (fun u : ℝ => |u|^j*‖K u‖) :=
    (hD j hj).mono' (((continuous_abs.pow j).aestronglyMeasurable).mul hK.norm.aestronglyMeasurable)
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (R36_aux_kernel_norm_le a θ b u k t hθ) (by positivity))
  have hB₁ : Integrable (fun u : ℝ => |u| * ‖K u‖) := by simpa only [pow_one] using hB 1 (by decide)
  have hB₂ := hB 2 (by decide)
  have hB₃ := hB 3 le_rfl
  have eZ : (fun y => (f y:ℂ)) = fun y => A • I y := by
    funext y
    exact R36_aux_spatial_inversion a θ b k t (by omega) ha h0 h1 y
  have hI (y : ℝ) : HasDerivAt I (deriv I y) y :=
    (R36_spatial_integral_hasDerivAt K hK hB₁ y).differentiableAt.hasDerivAt
  have hConj (y : ℝ) : HasDerivAt (fun y => (f y:ℂ)) (A • deriv I y) y := by
    rw [eZ]
    exact (hI y).const_smul A
  have eD : deriv f=fun y => (A • deriv I y).re := by
    funext y
    have hp : HasFDerivAt Complex.reCLM Complex.reCLM ((f y:ℝ):ℂ) := Complex.reCLM.hasFDerivAt
    have H := HasFDerivAt.comp_hasDerivAt y hp (hConj y)
    exact H.deriv
  have eD₂ : deriv (deriv f)=fun y => (A • deriv (deriv I) y).re := by
    funext y
    have hi : HasDerivAt (deriv I) (deriv (deriv I) y) y :=
      (R36_spatial_integral_second K hK hB₁ hB₂ y).differentiableAt.hasDerivAt
    have H := HasFDerivAt.comp_hasDerivAt y Complex.reCLM.hasFDerivAt (hi.const_smul A)
    rw [eD]
    exact H.deriv
  let S := fun x => ∫ u : ℝ,K u*((-(u:ℂ))*Complex.I)^3*R36_spatialOsc x u
  have h₃ (x : ℝ) : HasDerivAt (fun y => A • deriv (deriv I) y) (A • S x) x :=
    (R43_spatial_integral_third K hK hB₁ hB₂ hB₃ x).const_smul A
  have h3 (x : ℝ) : HasDerivAt (deriv (deriv f)) (A • S x).re x := by
    rw [eD₂]
    exact HasFDerivAt.comp_hasDerivAt x Complex.reCLM.hasFDerivAt (h₃ x)
  have hSc : Continuous S := by
    apply continuous_of_dominated (bound:=fun u => |u|^3*‖K u‖)
    · intro x
      exact hK.aestronglyMeasurable.mul
        ((by fun_prop : Continuous fun u : ℝ => ((-(u:ℂ))*Complex.I)^3).aestronglyMeasurable)
        |>.mul ((by unfold R36_spatialOsc; fun_prop : Continuous (R36_spatialOsc x)).aestronglyMeasurable)
    · intro x
      filter_upwards with u
      simp only [norm_mul,norm_pow,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,R36_spatialOsc_norm]
      rw [mul_comm]
    · exact hB₃
    · filter_upwards with u
      unfold R36_spatialOsc
      fun_prop
  have hDc : Continuous (deriv (deriv (deriv f))) := by
    rw [show deriv (deriv (deriv f))=fun x => (A • S x).re from funext fun x => (h3 x).deriv]
    exact continuous_re.comp (hSc.const_smul A)
  refine ⟨R43_contDiff_three_of_successive f ?_ ?_ (fun x => (h3 x).differentiableAt) hDc,?_⟩
  · intro y
    exact (HasFDerivAt.comp_hasDerivAt y Complex.reCLM.hasFDerivAt (hConj y)).differentiableAt
  · intro y
    rw [eD]
    exact (HasFDerivAt.comp_hasDerivAt y Complex.reCLM.hasFDerivAt
      ((R36_spatial_integral_second K hK hB₁ hB₂ y).const_smul A)).differentiableAt
  intro x
  refine ⟨(A • S x).re,h3 x,?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by unfold A; positivity [Real.pi_pos]),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity [Real.pi_pos])
  unfold S
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,R36_spatialOsc_norm]
  simp_rw [mul_comm ‖K _‖]
  have hle := integral_mono hB₃ (hD 3 le_rfl) (fun u => mul_le_mul_of_nonneg_left
      (R36_aux_kernel_norm_le a θ b u k t hθ) (by positivity))
  rw [hk] at hle
  have H := hBound a θ n 0 ha h0 h1 hn (by decide)
  simp only [iteratedDeriv_zero,show (3:ℕ)+1=4 by decide] at H
  exact hle.trans H

theorem R43_aux_spatial_third_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ b x : ℝ) (n t : ℕ),
      |a|≤3 → 0≤θ → θ≤1/12 → 0<n →
      let f := R41_auxPhysicalDensity a θ (n+15) (n+14) t b
      ∃ d, HasDerivAt (deriv (deriv f)) d x ∧ |d| ≤ C/(Real.sqrt (n:ℝ))^4 := by
  obtain ⟨C,hC,H⟩ := R43_aux_spatial_third_full
  exact ⟨C,hC,fun a θ b x n t ha h₀ h₁ hn => (H a θ b n t ha h₀ h₁ hn).2 x⟩

#print axioms R43_aux_spatial_third_full
#print axioms R43_aux_spatial_third_le
#print axioms R43_spatial_integral_third
end StrongMaximalEndpoint
