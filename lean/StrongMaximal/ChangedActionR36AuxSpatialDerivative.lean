import StrongMaximal.ChangedActionPoissonAuxInversion
import StrongMaximal.ChangedActionR36SpatialFreq

namespace StrongMaximalEndpoint
open MeasureTheory Set Filter Complex
open scoped Topology

noncomputable def R36_spatialOsc (x u : ℝ) : ℂ := Complex.exp ((-(u:ℂ))*Complex.I*(x:ℂ))

theorem R36_spatialOsc_norm (x u : ℝ) : ‖R36_spatialOsc x u‖=1 := by
  simp [R36_spatialOsc,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem R36_spatialOsc_hasDerivAt (x u : ℝ) :
    HasDerivAt (fun y => R36_spatialOsc y u)
      ((-(u:ℂ))*Complex.I*R36_spatialOsc x u) x := by
  have h := (hasDerivAt_id x).ofReal_comp
  change HasDerivAt (fun q : ℝ => (q:ℂ)) 1 x at h
  have H := (h.const_mul ((-(u:ℂ))*Complex.I)).cexp
  simpa only [R36_spatialOsc,mul_one,mul_comm] using H

theorem R36_spatial_integral_hasDerivAt (K : ℝ → ℂ) (hK : Integrable K)
    (hB : Integrable (fun u : ℝ => |u| * ‖K u‖)) (x : ℝ) :
    HasDerivAt (fun x => ∫ u : ℝ,K u*R36_spatialOsc x u)
      (∫ u : ℝ,K u*((-(u:ℂ))*Complex.I*R36_spatialOsc x u)) x := by
  let F := fun x u => K u*R36_spatialOsc x u
  let G := fun x u => K u*((-(u:ℂ))*Complex.I*R36_spatialOsc x u)
  have hm (x : ℝ) : AEStronglyMeasurable (F x) volume :=
    hK.aestronglyMeasurable.mul ((show Continuous (R36_spatialOsc x) by unfold R36_spatialOsc; fun_prop).aestronglyMeasurable)
  have hm' (x : ℝ) : AEStronglyMeasurable (G x) volume :=
    hK.aestronglyMeasurable.mul ((show Continuous (fun u : ℝ => (-(u:ℂ))*Complex.I*R36_spatialOsc x u)
    by unfold R36_spatialOsc; fun_prop).aestronglyMeasurable)
  have hi (x : ℝ) : Integrable (F x) := hK.norm.mono' (hm x) (Eventually.of_forall fun u => by
    unfold F
    rw [norm_mul,R36_spatialOsc_norm,mul_one])
  have hb (x u : ℝ) : ‖G x u‖=|u| * ‖K u‖ := by
    unfold G
    rw [norm_mul,norm_mul,R36_spatialOsc_norm,mul_one,norm_mul,norm_neg,Complex.norm_real,
      Complex.norm_I,mul_one,Real.norm_eq_abs,mul_comm]
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=(volume:Measure ℝ)) (F:=F) (F':=G) (bound:=fun u => |u| * ‖K u‖)
    (Eventually.of_forall (fun y : ℝ => show y∈univ from trivial))
    (Eventually.of_forall hm) (hi x) (hm' x)
    (Eventually.of_forall fun u y _ => (hb y u).le) hB
    (Eventually.of_forall fun u y _ => (R36_spatialOsc_hasDerivAt y u).const_mul (K u))).2
  exact H

set_option maxHeartbeats 1900000 in
theorem R36_aux_spatial_inversion (a θ b : ℝ) (k t : ℕ)
    (ht : 12 ≤ k+1) (ha : |a|≤3) (h0 : 0≤θ) (h1 : θ≤1/12) (x : ℝ) :
    (R41_auxPhysicalDensity a θ (k+2) (k+1) t b x:ℂ) =
      ((2*Real.pi)⁻¹:ℝ) • ∫ u : ℝ, R41_auxFourierKernel a θ b k t u*R36_spatialOsc x u := by
  have e : R41_auxPhysicalDensity a θ (k+2) (k+1) t b x =
      R41_auxPhysicalDensity a θ (k+2) (k+1) t (b-x) 0 := by
    unfold R41_auxPhysicalDensity
    congr 2
    ring
  rw [e,R41_auxPhysicalDensity_invert_center a θ (b-x) k t ht ha h0 h1]
  apply congrArg (fun v : ℂ => ((2*Real.pi)⁻¹:ℝ) • v)
  apply integral_congr_ae
  filter_upwards with u
  let P := (R41_trueCenteredFactor a θ u)^(k+1)*(R41_expPole u θ)^2
  simp only [R41_auxFourierKernel]
  rw [R36_spatialOsc,mul_assoc P,← Complex.exp_add]
  apply congrArg (fun z : ℂ => P*Complex.exp z)
  push_cast
  ring

theorem R36_aux_kernel_norm_le (a θ b u : ℝ) (k t : ℕ) (hθ : θ<1) :
    ‖R41_auxFourierKernel a θ b k t u‖ ≤ ‖(R41_trueCenteredFactor a θ u)^(k+1)‖ := by
  unfold R41_auxFourierKernel
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  have hE : ‖Complex.exp ((u:ℂ)*((b+((k+1:ℕ):ℝ)*saddleMean a θ-(t:ℝ)*saddleMean a θ):ℂ)*Complex.I)‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [hE,mul_one]
  exact mul_le_of_le_one_right (by positivity)
    (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (R41_expPole_norm_le_one θ u hθ) 2)

set_option maxHeartbeats 1000000 in
theorem R36_aux_spatial_deriv_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ b x : ℝ) (n t : ℕ),
      |a|≤3 → 0≤θ → θ≤1/12 → 0<n →
      let f := R41_auxPhysicalDensity a θ (n+15) (n+14) t b
      DifferentiableAt ℝ f x ∧ |deriv f x| ≤ C/(n:ℝ) := by
  obtain ⟨C,hC,hBound⟩ := R36_spatial_freq_norm 1 (by decide)
  refine ⟨(2*Real.pi)⁻¹*C,by positivity [Real.pi_pos],?_⟩
  intro a θ b x n t ha h0 h1 hn f
  let k := n+13
  let K := R41_auxFourierKernel a θ b k t
  have hk : k+1=n+14 := by unfold k; omega
  have hθ : θ<1 := by linarith
  have hK : Integrable K := R41_auxFourier_integrable a θ b k t (by omega) ha h0 h1
  have hD : Integrable (fun u : ℝ => |u| * ‖(R41_trueCenteredFactor a θ u)^(k+1)‖) := by
    refine (R41_fourierJet_integrable a (k+1) 1 0 0 θ (by omega) (by decide) ha h0 h1).norm.congr ?_
    filter_upwards with u
    rw [R41_fourierJet_norm,iteratedDeriv_zero,pow_one]
  have hm : AEStronglyMeasurable (fun u : ℝ => |u| * ‖K u‖) volume :=
    continuous_abs.aestronglyMeasurable.mul hK.norm.aestronglyMeasurable
  have hB : Integrable (fun u : ℝ => |u| * ‖K u‖) :=
    hD.mono' hm (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (R36_aux_kernel_norm_le a θ b u k t hθ) (abs_nonneg _))
  have eZ : (fun y => (f y:ℂ)) =
      fun y => ((2*Real.pi)⁻¹:ℝ) • ∫ u : ℝ,K u*R36_spatialOsc y u := by
    funext y
    exact R36_aux_spatial_inversion a θ b k t (by omega) ha h0 h1 y
  have hd := (R36_spatial_integral_hasDerivAt K hK hB x).const_smul ((2*Real.pi)⁻¹:ℝ)
  change HasDerivAt (fun y => ((2*Real.pi)⁻¹:ℝ) • ∫ u : ℝ,K u*R36_spatialOsc y u) _ x at hd
  rw [← eZ] at hd
  have hp : HasFDerivAt Complex.reCLM Complex.reCLM ((f x:ℝ):ℂ) := Complex.reCLM.hasFDerivAt
  have hd' := HasFDerivAt.comp_hasDerivAt x hp hd
  change HasDerivAt f (((2*Real.pi)⁻¹:ℝ) • ∫ u : ℝ,K u*((-(u:ℂ))*Complex.I*R36_spatialOsc x u)).re x at hd'
  refine ⟨hd'.differentiableAt,?_⟩
  rw [hd'.deriv]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity [Real.pi_pos])]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity [Real.pi_pos])
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,norm_neg,Complex.norm_real,Complex.norm_I,R36_spatialOsc_norm,Real.norm_eq_abs,mul_one]
  simp_rw [mul_comm ‖K _‖]
  have H := hBound a θ n 0 ha h0 h1 hn (by decide)
  simp only [iteratedDeriv_zero,pow_one,show (1:ℕ)+1=2 by decide,Real.sq_sqrt (Nat.cast_nonneg n)] at H
  have hle := integral_mono hB hD (fun u => mul_le_mul_of_nonneg_left
      (R36_aux_kernel_norm_le a θ b u k t hθ) (abs_nonneg _))
  rw [hk] at hle
  exact hle.trans H

#print axioms R36_aux_spatial_deriv_le
end StrongMaximalEndpoint
