import StrongMaximal.ChangedActionR36AuxSpatialDerivative

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter Complex

set_option maxHeartbeats 2500000 in
/-- Two spatial derivatives under the true auxiliary Fourier integral. -/
theorem R36_spatial_integral_second (K : ℝ→ℂ) (hK : Integrable K)
    (h₁ : Integrable (fun u : ℝ => |u| * ‖K u‖))
    (h₂ : Integrable (fun u : ℝ => |u|^2*‖K u‖)) (x : ℝ) :
    HasDerivAt (deriv (fun y => ∫ u : ℝ,K u*R36_spatialOsc y u))
      (∫ u : ℝ,K u*((-(u:ℂ))*Complex.I)^2*R36_spatialOsc x u) x := by
  let M := fun u : ℝ => (-(u:ℂ))*Complex.I
  let F := fun y => ∫ u : ℝ,K u*R36_spatialOsc y u
  let L := fun u => K u*M u
  have hM : Continuous M := by unfold M; fun_prop
  have hMn (u : ℝ) : ‖M u‖=|u| := by
    unfold M
    rw [norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hLn (u : ℝ) : ‖L u‖=|u| * ‖K u‖ := by unfold L; rw [norm_mul,hMn,mul_comm]
  have hL : Integrable L :=
    h₁.mono' (hK.aestronglyMeasurable.mul hM.aestronglyMeasurable)
      (Eventually.of_forall fun u => (hLn u).le)
  have hL₂ : Integrable (fun u : ℝ => |u| * ‖L u‖) := by
    refine h₂.congr (Eventually.of_forall fun u => ?_)
    change |u|^2*‖K u‖ = |u| * ‖L u‖
    rw [hLn]
    ring
  have e : deriv F=fun y => ∫ u : ℝ,L u*R36_spatialOsc y u := by
    funext y
    have H := (R36_spatial_integral_hasDerivAt K hK h₁ y).deriv
    change deriv F y = _ at H
    rw [H]
    apply integral_congr_ae
    filter_upwards with u
    change K u*(M u*R36_spatialOsc y u)=L u*R36_spatialOsc y u
    rw [← mul_assoc]
  change HasDerivAt (deriv F) _ x
  rw [e]
  convert (R36_spatial_integral_hasDerivAt L hL hL₂ x) using 1
  apply integral_congr_ae
  filter_upwards with u
  change K u*(M u)^2*R36_spatialOsc x u=L u*(M u*R36_spatialOsc x u)
  unfold L
  ring

set_option maxHeartbeats 1900000 in
/-- The actual second derivative for all translations in a common nonnegative
tilt, with the sharp t^{-3/2} spectral rate. -/
theorem R36_aux_spatial_second_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ b x : ℝ) (n t : ℕ),
      |a|≤3 → 0≤θ → θ≤1/12 → 0<n →
      let f := R41_auxPhysicalDensity a θ (n+15) (n+14) t b
      ∃ d, HasDerivAt (deriv f) d x ∧ |d| ≤ C/(Real.sqrt (n:ℝ))^3 := by
  obtain ⟨C,hC,hBound⟩ := R36_spatial_freq_norm 2 (by decide)
  refine ⟨(2*Real.pi)⁻¹*C,by positivity [Real.pi_pos],?_⟩
  intro a θ b x n t ha h0 h1 hn f
  let k := n+13
  let K := R41_auxFourierKernel a θ b k t
  let I := fun x => ∫ u : ℝ,K u*R36_spatialOsc x u
  let A := ((2*Real.pi)⁻¹:ℝ)
  have hk : k+1=n+14 := by unfold k; omega
  have hθ : θ<1 := by linarith
  have hK : Integrable K := R41_auxFourier_integrable a θ b k t (by omega) ha h0 h1
  have hD (j : ℕ) (hj : j≤2) : Integrable (fun u : ℝ => |u|^j*‖(R41_trueCenteredFactor a θ u)^(k+1)‖) := by
    refine (R41_fourierJet_integrable a (k+1) j 0 0 θ (by omega) (by decide) ha h0 h1).norm.congr ?_
    filter_upwards with u
    rw [R41_fourierJet_norm,iteratedDeriv_zero]
  have hB (j : ℕ) (hj : j≤2) : Integrable (fun u : ℝ => |u|^j*‖K u‖) :=
    (hD j hj).mono' (((continuous_abs.pow j).aestronglyMeasurable).mul hK.norm.aestronglyMeasurable)
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (R36_aux_kernel_norm_le a θ b u k t hθ) (by positivity))
  have hB₁ : Integrable (fun u : ℝ => |u| * ‖K u‖) := by simpa only [pow_one] using hB 1 (by decide)
  have hB₂ := hB 2 le_rfl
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
  let S := ∫ u : ℝ,K u*((-(u:ℂ))*Complex.I)^2*R36_spatialOsc x u
  have h₂ : HasDerivAt (fun y => A • deriv I y) (A • S) x :=
    (R36_spatial_integral_second K hK hB₁ hB₂ x).const_smul A
  have hp : HasFDerivAt Complex.reCLM Complex.reCLM (A • deriv I x) := Complex.reCLM.hasFDerivAt
  have H := HasFDerivAt.comp_hasDerivAt x hp h₂
  refine ⟨(A • S).re, ?_,?_⟩
  · rw [eD]; exact H
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by unfold A; positivity [Real.pi_pos]),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity [Real.pi_pos])
  unfold S
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,R36_spatialOsc_norm]
  simp_rw [mul_comm ‖K _‖]
  have hle := integral_mono hB₂ (hD 2 le_rfl) (fun u => mul_le_mul_of_nonneg_left
      (R36_aux_kernel_norm_le a θ b u k t hθ) (by positivity))
  rw [hk] at hle
  have H := hBound a θ n 0 ha h0 h1 hn (by decide)
  simp only [iteratedDeriv_zero,show (2:ℕ)+1=3 by decide] at H
  exact hle.trans H

#print axioms R36_spatial_integral_second
#print axioms R36_aux_spatial_second_le
end StrongMaximalEndpoint
