import StrongMaximal.ChangedActionR36SignedAuxiliary
import StrongMaximal.ChangedActionR36AuxCommonShift

namespace StrongMaximalEndpoint
open MeasureTheory Filter

theorem R36_aux_spatial_value_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ b x : ℝ) (n t : ℕ),
      |a|≤3 → 0≤θ → θ≤1/12 → 0<n →
      |R41_auxPhysicalDensity a θ (n+15) (n+14) t b x| ≤ C/Real.sqrt (n:ℝ) := by
  obtain ⟨C,hC,hBound⟩ := R36_spatial_freq_norm 0 (by decide)
  refine ⟨(2*Real.pi)⁻¹*C,by positivity [Real.pi_pos],?_⟩
  intro a θ b x n t ha h0 h1 hn
  let k := n+13
  let K := R41_auxFourierKernel a θ b k t
  have hθ : θ<1 := by linarith
  have hk : k+1=n+14 := by unfold k; omega
  have hK : Integrable K := R41_auxFourier_integrable a θ b k t (by omega) ha h0 h1
  have hD : Integrable (fun u : ℝ => ‖(R41_trueCenteredFactor a θ u)^(k+1)‖) := by
    refine (R41_fourierJet_integrable a (k+1) 0 0 0 θ (by omega) (by decide) ha h0 h1).norm.congr ?_
    filter_upwards with u
    rw [R41_fourierJet_norm,iteratedDeriv_zero,pow_zero,one_mul]
  have hL (u : ℝ) : ‖K u*R36_spatialOsc x u‖ = ‖K u‖ := by
    rw [norm_mul,R36_spatialOsc_norm,mul_one]
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  have H := R36_aux_spatial_inversion a θ b k t (by omega) ha h0 h1 x
  change ((R41_auxPhysicalDensity a θ (n+15) (n+14) t b x:ℝ):ℂ) =
    ((2*Real.pi)⁻¹:ℝ) • ∫ u : ℝ,K u*R36_spatialOsc x u at H
  rw [H,norm_smul,Real.norm_of_nonneg (by positivity [Real.pi_pos]),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity [Real.pi_pos])
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [hL]
  have hle := integral_mono hK.norm hD (fun u => R36_aux_kernel_norm_le a θ b u k t hθ)
  rw [hk] at hle
  have hb := hBound a θ n 0 ha h0 h1 hn (by decide)
  simpa only [iteratedDeriv_zero,pow_zero,one_mul,zero_add,pow_one] using hle.trans
    (show (∫ u : ℝ, ‖(R41_trueCenteredFactor a θ u)^(n+14)‖) ≤ C/Real.sqrt (n:ℝ) by simpa using hb)

theorem R36_aux_signed_value_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ b x : ℝ) (n t : ℕ),
      |(1-θ)*a|≤3 → θ<1 → 0<n →
      |R41_auxPhysicalDensity a θ (n+15) (n+14) t b x| ≤ (1-θ)*C/Real.sqrt (n:ℝ) := by
  obtain ⟨C,hC,hB⟩ := R36_aux_spatial_value_le
  refine ⟨C,hC,?_⟩
  intro a θ b x n t ha hθ hn
  rw [R36_aux_signed_rate_one a θ b x _ _ _ hθ,abs_mul,abs_of_pos (sub_pos.mpr hθ),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hB ((1-θ)*a) 0 ((1-θ)*b) ((1-θ)*x) n t ha le_rfl (by norm_num) hn)
    (sub_nonneg.mpr hθ.le)

#print axioms R36_aux_spatial_value_le
#print axioms R36_aux_signed_value_le
end StrongMaximalEndpoint
