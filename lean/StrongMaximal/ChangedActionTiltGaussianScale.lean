import StrongMaximal.ChangedActionTiltPowerDirect

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter
open scoped MeasureTheory ContDiff

noncomputable def R41_gaussianProfile (M : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  |x|^k*(1+5*M*x^2)^3*Real.exp (-x^2/4)

theorem R41_gaussianProfile_integrable (M : ℝ) (k : ℕ) :
    Integrable (R41_gaussianProfile M k) := by
  let G := fun (j : ℕ) (x : ℝ) => |x|^j*Real.exp (-(1/4:ℝ)*x^2)
  have hG (j : ℕ) : Integrable (G j) := integrable_abs_pow_gaussian_at j (by norm_num)
  have h : Integrable (fun x => G k x+(15*M)*G (k+2) x+(75*M^2)*G (k+4) x+
      (125*M^3)*G (k+6) x) :=
    ((((hG k).add ((hG (k+2)).const_mul _)).add ((hG (k+4)).const_mul _)).add
      ((hG (k+6)).const_mul _))
  convert h using 1
  funext x
  unfold R41_gaussianProfile G
  rw [show -(1/4:ℝ)*x^2 = -x^2/4 by ring,← sq_abs x]
  simp only [pow_add]
  ring

noncomputable def R41_n_gaussianWeight (M : ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  |x|^k*(1+((n:ℝ)+4)*(M*|x|^2))^3*Real.exp (-(n:ℝ)*x^2/4)

theorem R41_n_gaussianWeight_scaled {M : ℝ} (hM : 0≤M) {n : ℕ} (hn : 0<n)
    (k : ℕ) (x : ℝ) :
    R41_n_gaussianWeight M n k x ≤
      (Real.sqrt (n:ℝ))⁻¹^k*R41_gaussianProfile M k (Real.sqrt (n:ℝ)*x) := by
  let s := Real.sqrt (n:ℝ)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : 0<s := Real.sqrt_pos.mpr hn'
  have hs2 : s^2=(n:ℝ) := Real.sq_sqrt hn'.le
  have hc : (n:ℝ)+4≤5*(n:ℝ) := by
    have : 1≤(n:ℝ) := by exact_mod_cast hn
    linarith
  have hL : ((n:ℝ)+4)*(M*|x|^2)≤5*M*(s*x)^2 := by
    rw [sq_abs,mul_pow,hs2]
    have h := mul_le_mul_of_nonneg_right hc (mul_nonneg hM (sq_nonneg x))
    linarith only [h]
  have he : -(n:ℝ)*x^2/4 = -(s*x)^2/4  := by rw [mul_pow,hs2]; ring
  have habs : s⁻¹^k*|s*x|^k=|x|^k := by
    rw [abs_mul, abs_of_pos hs, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hs.ne',one_mul]
  unfold R41_n_gaussianWeight R41_gaussianProfile
  change |x|^k*(1+((n:ℝ)+4)*(M*|x|^2))^3*Real.exp (-(n:ℝ)*x^2/4) ≤
      s⁻¹^k*(|s*x|^k*(1+5*M*(s*x)^2)^3*Real.exp (-(s*x)^2/4))
  rw [he]
  rw [show s⁻¹^k*(|s*x|^k*(1+5*M*(s*x)^2)^3*Real.exp (-(s*x)^2/4)) =
    (s⁻¹^k*|s*x|^k)*(1+5*M*(s*x)^2)^3*Real.exp (-(s*x)^2/4) by ring,habs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hL]) 3) (by positivity)) (by positivity)

/-- Integrable whole-line majorant and correct frequency scaling,
with polynomial dependence only on the scaled variable. -/
theorem R41_n_gaussianWeight_integral {M : ℝ} (hM : 0≤M) {n : ℕ} (hn : 0<n) (k : ℕ) :
    Integrable (R41_n_gaussianWeight M n k) ∧
      (∫ x, R41_n_gaussianWeight M n k x) ≤
        (∫ x, R41_gaussianProfile M k x)/(Real.sqrt (n:ℝ))^(k+1) := by
  let s := Real.sqrt (n:ℝ)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : 0<s := Real.sqrt_pos.mpr hn'
  let A := R41_n_gaussianWeight M n k
  let G := R41_gaussianProfile M k
  let W := fun x => s⁻¹^k*G (s*x)
  have hW : Integrable W :=
    ((integrable_comp_mul_left_iff G hs.ne').2 (R41_gaussianProfile_integrable M k)).const_mul _
  have hpt (x : ℝ) : A x≤W x := R41_n_gaussianWeight_scaled hM hn k x
  have ha (x : ℝ) : 0≤A x := by unfold A R41_n_gaussianWeight; positivity
  have hAI : Integrable A := by
    apply hW.mono'
    · have hC : Continuous A := by unfold A R41_n_gaussianWeight; fun_prop
      exact hC.aestronglyMeasurable
    · exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (ha x)]; exact hpt x
  refine ⟨hAI,(integral_mono hAI hW hpt).trans_eq ?_⟩
  unfold W
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr hs)]
  change s⁻¹^k*(s⁻¹*∫ x, G x)= (∫ x, G x)/s^(k+1)
  rw [div_eq_mul_inv,← inv_pow,pow_succ]
  ring

theorem R41_eta_jet_continuous_freq {F : R41_SpectralPoint→ℂ}
    (hF : ContDiffOn ℝ ⊤ F R41_jointDomain) (a θ : ℝ) (hθ : θ<1) (j : ℕ) :
    Continuous (fun u : ℝ => iteratedDeriv j (fun η => F (a,(η,u))) θ) := by
  let L := fun u : ℝ => (a,(θ,u))
  let G := (R41_dir R41_etaDir)^[j] F
  have hG := R41_dir_iterate_smooth R41_jointDomain_open hF R41_etaDir j
  have hL : Continuous L := by unfold L; fun_prop
  have he : (fun u : ℝ => iteratedDeriv j (fun η => F (a,(η,u))) θ) = (fun u => G (L u)) := by
    funext u
    exact R41_eta_dir_slice hF a θ u hθ j
  rw [he]
  exact hG.continuousOn.comp_continuous hL (fun _ => hθ)

theorem R41_lowFreq_integral_majorization {F : ℝ→ℝ} (hF : Continuous F)
    {M C : ℝ} (hM : 0≤M) (hC : 0≤C) {n : ℕ} (hn : 0<n) (k : ℕ)
    (_hF0 : ∀ x, 0≤F x)
    (hB : ∀ x∈Icc (-1:ℝ) 1, F x≤C*R41_n_gaussianWeight M n k x) :
    (∫ x in Icc (-1:ℝ) 1, F x) ≤
      C*(∫ x, R41_gaussianProfile M k x)/(Real.sqrt (n:ℝ))^(k+1) := by
  obtain ⟨hI,hA⟩ := R41_n_gaussianWeight_integral hM hn k
  let S := Icc (-1:ℝ) 1
  calc
    _ ≤ ∫ x in S, C*R41_n_gaussianWeight M n k x := by
      apply setIntegral_mono_on hF.integrableOn_Icc (hI.const_mul C).integrableOn measurableSet_Icc
      exact hB
    _ ≤ ∫ x, C*R41_n_gaussianWeight M n k x := by
      apply setIntegral_le_integral (hI.const_mul C)
      exact Eventually.of_forall fun x => by unfold R41_n_gaussianWeight; positivity
    _ ≤ _ := by
      rw [integral_const_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hA hC

/-- Genuine local Fourier contribution to the spatial derivative of order k,
uniform for tilt differentiation through order three, before inversion. -/
theorem R41_actual_power_lowFreq_integral (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a θ : ℝ) (n j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → 0<n → j≤3 →
      (∫ u in Icc (-1:ℝ) 1, |u|^k*
        ‖iteratedDeriv j (fun η => (R41_trueCenteredFactor a η u)^(n+4)) θ‖) ≤
           C/(Real.sqrt (n:ℝ))^(k+1) := by
  obtain ⟨M,hM,hB⟩ := R41_actual_power_direct_all
  have hM0 : 0≤M := by linarith
  refine ⟨5*(∫ x, R41_gaussianProfile M k x),?_,?_⟩
  · exact mul_nonneg (by norm_num) (integral_nonneg fun x => by unfold R41_gaussianProfile; positivity)
  intro a θ n j ha hθ0 hθ1 hn hj
  have hθ : θ<1 := hθ1.trans_lt (by norm_num)
  have hs := R41_eta_jet_continuous_freq (R41_trueCenteredFactor_joint_smooth.pow (n+4)) a θ hθ j
  let F := fun u : ℝ => |u|^k*‖iteratedDeriv j
    (fun η => (R41_trueCenteredFactor a η u)^(n+4)) θ‖
  have hC : Continuous F := (continuous_abs.pow k).mul hs.norm
  have hP : ∀ x, 0≤F x := by unfold F; intro x; positivity
  have h := R41_lowFreq_integral_majorization hC hM0 (by norm_num : 0≤(5:ℝ)) hn k hP
  apply h
  intro u hu
  have hh := mul_le_mul_of_nonneg_left (hB a θ u n j ha hθ0 hθ1 (abs_le.mpr hu) hj)
    (pow_nonneg (abs_nonneg u) k)
  unfold F R41_n_gaussianWeight
  convert hh using 1
  ring

/-- The low frequencies in the actual centered-slope differentiation
have the stronger power n^{-3/2} after subtracting the Gaussian. -/
theorem R41_actual_power_lowFreq_slope_integral :
    ∃ C : ℝ, 0≤C ∧ ∀ (a θ : ℝ) (n j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → 0<n → j≤3 →
      (∫ u in Icc (-1:ℝ) 1, |u| *
        ‖iteratedDeriv j (fun η =>
          (R41_trueCenteredFactor a η u)^(n+4)-(R41_gaussianFactor a η u)^(n+4)) θ‖) ≤
          C/(Real.sqrt (n:ℝ))^3 := by
  obtain ⟨M,hM,hB⟩ := R41_actual_power_difference_all
  have hM0 : 0≤M := by linarith
  let J := ∫ x, R41_gaussianProfile M 4 x
  have hJ : 0≤J := integral_nonneg (fun x => by unfold R41_gaussianProfile; positivity)
  refine ⟨75*M*J,by positivity,?_⟩
  intro a θ n j ha hθ0 hθ1 hn hj
  have hθ : θ<1 := hθ1.trans_lt (by norm_num)
  have hs := R41_eta_jet_continuous_freq ((R41_trueCenteredFactor_joint_smooth.pow (n+4)).sub
    (R41_gaussianFactor_joint_smooth.pow (n+4))) a θ hθ j
  let F := fun u : ℝ => |u| *‖iteratedDeriv j (fun η =>
    (R41_trueCenteredFactor a η u)^(n+4)-(R41_gaussianFactor a η u)^(n+4)) θ‖
  have hC : Continuous F := continuous_abs.mul hs.norm
  have hP : ∀ x, 0≤F x := by unfold F; intro x; positivity
  have hL0 : 0≤15*((n:ℝ)+4)*M := by positivity
  have h := R41_lowFreq_integral_majorization hC hM0 hL0 hn 4 hP
  have h' : (∫ u in Icc (-1:ℝ) 1, F u) ≤
      15*((n:ℝ)+4)*M*J/(Real.sqrt (n:ℝ))^5 := by
    apply h
    intro u hu
    have hh := mul_le_mul_of_nonneg_left (hB a θ u n j ha hθ0 hθ1 (abs_le.mpr hu) hj) (abs_nonneg u)
    unfold F R41_n_gaussianWeight
    convert hh using 1
    ring
  refine h'.trans ?_
  let s := Real.sqrt (n:ℝ)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : 0<s := Real.sqrt_pos.mpr hn'
  have hs2 : s^2=(n:ℝ) := Real.sq_sqrt hn'.le
  have hT : (n:ℝ)+4≤5*(n:ℝ) := by
    have : 1≤(n:ℝ) := by exact_mod_cast hn
    linarith
  change 15*((n:ℝ)+4)*M*J/s^5≤75*M*J/s^3
  rw [← hs2] at hT ⊢
  have hh := mul_le_mul_of_nonneg_right hT (show 0≤15*M*J by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ s ^ 3 by positivity)
  nlinarith only [hh']

#print axioms R41_actual_power_lowFreq_integral
#print axioms R41_actual_power_lowFreq_slope_integral
#print axioms R41_n_gaussianWeight_integral
end StrongMaximalEndpoint
