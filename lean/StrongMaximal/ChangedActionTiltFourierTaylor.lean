import StrongMaximal.ChangedActionTiltFourierRates

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

theorem R41_centeredFourierJet_space_hasDerivAt (a : ℝ) (t k j : ℕ) (x θ : ℝ)
    (ht : k+1+12 ≤ t) (hj : j ≤ 3) (ha : |a| ≤ 3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/12) :
    HasDerivAt (fun y => R41_centeredFourierJet a t k j y θ)
      (R41_centeredFourierJet a t (k+1) j x θ) x := by
  unfold R41_centeredFourierJet
  exact (R41_fourier_integral_space_step a t k j x θ ht hj ha h0 h1).const_smul ((2*Real.pi)⁻¹:ℝ)

theorem R41_two_level_center_growth {f f₁ f₂ : ℝ→ℂ} {A B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ x, HasDerivAt f (f₁ x) x) (h2 : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hA : ‖f₁ 0‖ ≤ A) (hU : ∀ x, ‖f₂ x‖ ≤ B) (x : ℝ) :
    ‖f x-f 0‖ ≤ A*|x| + B*|x|^2 := by
  let r := |x|
  let S := Icc (-r) r
  have hr : 0 ≤ r := abs_nonneg _
  have hx : x∈S := abs_le.mp le_rfl
  have h0 : (0:ℝ)∈S := ⟨by linarith,hr⟩
  have hB' (y : ℝ) (hy : y∈S) : ‖f₁ y‖ ≤ A+B*r := by
    have H := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _=> (h2 u).hasDerivWithinAt) (fun u _=>hU u) h0 hy
    simp only [sub_zero,Real.norm_eq_abs] at H
    have hY : |y| ≤ r := abs_le.mpr hy
    have H' := mul_le_mul_of_nonneg_left hY hB
    have h := norm_add_le (f₁ y-f₁ 0) (f₁ 0)
    rw [sub_add_cancel] at h
    linarith only [H,H',h,hA]
  have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _=> (h1 u).hasDerivWithinAt) hB' h0 hx
  simp only [sub_zero,Real.norm_eq_abs] at h
  exact h.trans_eq (by unfold r; ring)

theorem R41_centeredFourierJet_eta_hasDerivAt (a : ℝ) (t k j : ℕ) (x θ : ℝ)
    (ht : k+12 ≤ t) (hj : j<3) (ha : |a| ≤ 3) (h0 : 0<θ) (h1 : θ<1/12) :
    HasDerivAt (R41_centeredFourierJet a t k j x)
      (R41_centeredFourierJet a t k (j+1) x θ) θ := by
  unfold R41_centeredFourierJet
  exact (R41_fourier_integral_eta_step a t k j x θ ht hj ha h0 h1).const_smul
    ((2*Real.pi)⁻¹:ℝ)

theorem R41_fourierJet_eta_difference_iterated (a : ℝ) (t k j : ℕ) (x y θ : ℝ)
    (ht : k+12 ≤ t) (hj : j≤3) (ha : |a| ≤ 3) (h0 : 0<θ) (h1 : θ<1/12) :
    iteratedDeriv j (fun η => R41_centeredFourierJet a t k 0 x η-
      R41_centeredFourierJet a t k 0 y η) θ =
        R41_centeredFourierJet a t k j x θ-R41_centeredFourierJet a t k j y θ := by
  induction j generalizing θ with
  | zero => rfl
  | succ j ih =>
    have H : ∀ᶠ η in 𝓝 θ, η∈Ioo (0:ℝ) (1/12) := Ioo_mem_nhds h0 h1
    have e : iteratedDeriv j (fun η => R41_centeredFourierJet a t k 0 x η-
      R41_centeredFourierJet a t k 0 y η) =ᶠ[𝓝 θ]
          (fun η => R41_centeredFourierJet a t k j x η-R41_centeredFourierJet a t k j y η) :=
      H.mono (fun η hη => ih η (by omega) hη.1 hη.2)
    rw [iteratedDeriv_succ,e.deriv_eq]
    exact ((R41_centeredFourierJet_eta_hasDerivAt a t k j x θ ht (by omega) ha h0 h1).sub
      (R41_centeredFourierJet_eta_hasDerivAt a t k j y θ ht (by omega) ha h0 h1)).deriv

/-- The true unnormalized density jet has the center-subtracted
(absolute distance + squared distance) bound required by Mills. -/
theorem R41_actual_density_eta_difference_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ : ℝ) (n j : ℕ) (x : ℝ),
      |a| ≤ 3 → 0 < θ → θ < 1/12 → 0 < n → j ≤ 3 →
      ‖iteratedDeriv j (fun η => (actualCenteredTiltedDensity a η (n+13) x:ℂ) -
        (actualCenteredTiltedDensity a η (n+13) 0:ℂ)) θ‖ ≤
        C*(|x|+x^2)/(Real.sqrt (n:ℝ))^3 := by
  obtain ⟨A,hA,hSlope⟩ := R41_whole_centeredFourierJet_slope
  obtain ⟨B,hB,hWide⟩ := R41_whole_centeredFourierJet_direct 2 (by decide)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro a θ n j x ha h0 h1 hn hj
  let t := n+14
  let F := fun (k : ℕ) (y : ℝ) => R41_centeredFourierJet a t k j y θ
  let S := (Real.sqrt (n:ℝ))^3
  have hS : 0 < S := by
    unfold S
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    positivity
  have h (k : ℕ) (hk : k≤1) (y : ℝ) : HasDerivAt (F k) (F (k+1) y) y :=
    R41_centeredFourierJet_space_hasDerivAt a t k j y θ (by unfold t; omega) hj ha h0.le h1.le
  have h1a : ‖F 1 0‖ ≤ A/S := hSlope a θ n j ha h0.le h1.le hn hj
  have h2b (y : ℝ) : ‖F 2 y‖ ≤ B/S := hWide a θ n j y ha h0.le h1.le hn hj
  have hc := R41_two_level_center_growth (div_nonneg hB hS.le) (h 0 (by decide))
    (h 1 (by decide)) h1a h2b x
  have H : ∀ᶠ η in 𝓝 θ, η∈Ioo (0:ℝ) (1/12) := Ioo_mem_nhds h0 h1
  have e : (fun η => (actualCenteredTiltedDensity a η (n+13) x:ℂ)-
      (actualCenteredTiltedDensity a η (n+13) 0:ℂ)) =ᶠ[𝓝 θ]
        (fun η => R41_centeredFourierJet a t 0 0 x η-R41_centeredFourierJet a t 0 0 0 η) := by
    filter_upwards [H] with η hη
    rw [R41_actualCenteredDensity_fourier_value a η (by omega) ha hη.1.le hη.2.le x,
      R41_actualCenteredDensity_fourier_value a η (by omega) ha hη.1.le hη.2.le 0]
  rw [e.iteratedDeriv_eq j,R41_fourierJet_eta_difference_iterated a t 0 j x 0 θ
    (by unfold t; omega) hj ha h0 h1]
  refine hc.trans ?_
  change A/S*|x| + B/S*|x|^2 ≤ (A+B)*(|x|+x^2)/S
  rw [sq_abs]
  apply (le_div_iff₀ hS).2
  have ea : A/S*|x| *S = A*|x| := by field_simp [hS.ne']
  have eb : B/S*x^2*S = B*x^2 := by field_simp [hS.ne']
  rw [add_mul,ea,eb]
  nlinarith only [mul_nonneg hA (sq_nonneg x),mul_nonneg hB (abs_nonneg x)]

#print axioms R41_actual_density_eta_difference_bound
#print axioms R41_two_level_center_growth
end StrongMaximalEndpoint
