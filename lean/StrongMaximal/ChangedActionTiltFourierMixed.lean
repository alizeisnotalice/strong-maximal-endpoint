import StrongMaximal.ChangedActionTiltFourierDensity

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

theorem R41_fourierCoefficient_space_hasDerivAt (k : ℕ) (x u : ℝ) :
    HasDerivAt (fun y => R41_fourierCoefficient k y u)
      (R41_fourierCoefficient (k+1) x u) x := by
  let c := (-(u:ℂ))*Complex.I
  have h := ((((hasDerivAt_id x).ofReal_comp).const_mul c).cexp).mul_const (c^k)
  convert h using 1
  · funext y
    unfold R41_fourierCoefficient c
    congr 2 <;> simp only [id_eq] <;> ring
  · unfold R41_fourierCoefficient c
    simp only [Complex.ofReal_one,id_eq,pow_succ]
    rw [show (-(u:ℂ)*Complex.I)*(x:ℂ) = -(x:ℂ)*(u:ℂ)*Complex.I by ring]
    ring

theorem R41_fourierKernel_space_hasDerivAt (a : ℝ) (t k j : ℕ) (x θ u : ℝ) :
    HasDerivAt (fun y => R41_fourierJetKernel a t k j y θ u)
      (R41_fourierJetKernel a t (k+1) j x θ u) x :=
  (R41_fourierCoefficient_space_hasDerivAt k x u).mul_const _

theorem R41_fourier_integral_space_step (a : ℝ) (t k j : ℕ) (x θ : ℝ)
    (ht : k+1+12≤t) (hj : j≤3) (ha : |a|≤3) (h0 : 0≤θ) (h1 : θ≤1/12) :
    HasDerivAt (fun y => ∫ u : ℝ, R41_fourierJetKernel a t k j y θ u)
      (∫ u : ℝ, R41_fourierJetKernel a t (k+1) j x θ u) x := by
  have hθ : θ<1 := h1.trans_lt (by norm_num)
  obtain ⟨G,hG,hB⟩ := R41_fourier_parameter_majorant t (k+1) ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (univ_mem : (univ:Set ℝ)∈𝓝 x)
    (Eventually.of_forall fun y => (R41_fourierJet_continuous_freq a t k j y θ hθ).aestronglyMeasurable)
    (R41_fourierJet_integrable a t k j x θ (by omega) hj ha h0 h1)
    (R41_fourierJet_continuous_freq a t (k+1) j x θ hθ).aestronglyMeasurable
    (Eventually.of_forall fun u y _ => by
      rw [R41_fourierJet_norm]
      exact hB a θ u j ha h0 h1 hj) hG
    (Eventually.of_forall fun u y _ => R41_fourierKernel_space_hasDerivAt a t k j y θ u)).2

theorem R41_fourier_integral_space_iterated (a : ℝ) (t k j : ℕ) (x θ : ℝ)
    (ht : k+12≤t) (hj : j≤3) (ha : |a|≤3) (h0 : 0≤θ) (h1 : θ≤1/12) :
    iteratedDeriv k (fun y => ∫ u : ℝ, R41_fourierJetKernel a t 0 j y θ u) x =
      ∫ u : ℝ, R41_fourierJetKernel a t k j x θ u := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,funext fun y => ih y (by omega)]
    exact (R41_fourier_integral_space_step a t k j x θ ht hj ha h0 h1).deriv

theorem R41_actualCenteredDensity_fourier_space (a θ : ℝ) {m : ℕ} (k : ℕ)
    (ht : k+12≤ m+1) (ha : |a|≤3) (h0 : 0≤θ) (h1 : θ≤1/12) (x : ℝ) :
    iteratedDeriv k (fun y => (actualCenteredTiltedDensity a θ m y:ℂ)) x =
      R41_centeredFourierJet a (m+1) k 0 x θ := by
  have he : (fun y => (actualCenteredTiltedDensity a θ m y:ℂ)) =
      fun y => R41_centeredFourierJet a (m+1) 0 0 y θ := by
    funext y
    exact R41_actualCenteredDensity_fourier_value a θ (by omega) ha h0 h1 y
  rw [he]
  unfold R41_centeredFourierJet
  simp only [Complex.real_smul]
  rw [iteratedDeriv_const_mul_field, R41_fourier_integral_space_iterated a (m+1) k 0 x θ ht
    (by omega) ha h0 h1]

/-- Exact mixed tilt-and-state derivatives of the original physical centered
density, for tilt order at most three and all allowed space orders. -/
theorem R41_actualCenteredDensity_fourier_mixed (a θ : ℝ) {m : ℕ} (k j : ℕ)
    (ht : k+12≤ m+1) (hj : j≤3) (ha : |a|≤3) (h0 : 0<θ) (h1 : θ<1/12) (x : ℝ) :
    iteratedDeriv j (fun η => iteratedDeriv k
      (fun y => (actualCenteredTiltedDensity a η m y:ℂ)) x) θ =
        R41_centeredFourierJet a (m+1) k j x θ := by
  have he : (fun η => iteratedDeriv k
      (fun y => (actualCenteredTiltedDensity a η m y:ℂ)) x) =ᶠ[𝓝 θ]
        (fun η => R41_centeredFourierJet a (m+1) k 0 x η) := by
    have hI : ∀ᶠ η in 𝓝 θ, η ∈ Ioo (0:ℝ) (1/12) := Ioo_mem_nhds h0 h1
    exact hI.mono (fun η hη => R41_actualCenteredDensity_fourier_space a η k ht ha hη.1.le hη.2.le x)
  rw [he.iteratedDeriv_eq j]
  unfold R41_centeredFourierJet
  simp only [Complex.real_smul]
  rw [iteratedDeriv_const_mul_field, R41_fourier_integral_eta_iterated a (m+1) k j x θ ht hj ha h0 h1]

#print axioms R41_actualCenteredDensity_fourier_mixed
end StrongMaximalEndpoint
