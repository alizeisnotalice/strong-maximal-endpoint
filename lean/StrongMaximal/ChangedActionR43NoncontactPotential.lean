import StrongMaximal.ChangedActionR43NoncontactBuffers
import StrongMaximal.ChangedActionR43ActualPhaseRates

namespace StrongMaximalEndpoint

set_option maxHeartbeats 6500000 in
/-- Absolute jets of the actual relative potential on the early band.
Unlike the contact estimate it makes no positivity or size assumption on B. -/
theorem R43_actual_potential_absolute_jets :
    ∃ C : ℝ, 0≤ C ∧ ∀ (a q ℓ α D : ℝ) (n : ℕ) (s : ℕ→ℝ),
      0< n → 0≤ a → 0< q → q≤1/12 → |(1+q)*a|≤3 →
      (16:ℝ)^6≤((n+16:ℕ):ℝ) → (43:ℝ)^2≤((n+16:ℕ):ℝ) →
      R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let τ := Real.sqrt (n:ℝ)
      let r := T*saddleMean a (-q)
      let P := α*(actionP a/8)
      let B := fun z => R41_poissonPotential a ℓ α s t (r+z)/R41_referenceDensity a t (r+z)
      0≤ P → 0≤ D → |saddleMean a (-q)-ℓ|≤ D*q →
      |deriv B 0|≤2*P*D*q+P*C*Real.log T/τ ∧
      |iteratedDeriv 2 B 0/q|≤2*P/(T*q)+P*C*Real.log T/(τ^2*q) ∧
      |iteratedDeriv 3 B 0/q^2|≤ P*C*Real.log T/(τ^3*q^2) := by
  obtain ⟨C,hC,HC⟩ := R43_actual_auxiliary_ratio_rates
  refine ⟨C,hC,?_⟩
  intro a q ℓ α D n s hn ha hq hq' hscaled hCut hSkew hErr t T τ r P B hP hD hMean
  let L := P*(R36_harmonic t-1)
  let R := fun x => R36_actualPairFullDensity a (n+13) (r+x)/R41_referenceDensity a t (r+x)
  have hτ : 0<τ := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hT : 0< T := by unfold T t; positivity
  obtain ⟨hl,hl'⟩ := R41_R36_harmonic_bounds t (by unfold t; omega)
  have hL : 0≤ L := mul_nonneg hP hl
  have hL' : L≤ P*Real.log T := mul_le_mul_of_nonneg_left hl' hP
  have hPL : 0≤ P*Real.log T := hL.trans hL'
  have hR (j : ℕ) (hj : j≤3) : |iteratedDeriv j R 0|≤ C/τ^j := by
    have H : |τ^j*iteratedDeriv j R 0|≤ C := HC a q n hn hq hq' hscaled hCut hSkew hErr j hj
    rw [abs_mul,abs_of_pos (pow_pos hτ _),mul_comm] at H
    exact (le_div_iff₀ (pow_pos hτ _)).2 H
  have hLR (j : ℕ) (hj : j≤3) : |L*iteratedDeriv j R 0|≤ P*C*Real.log T/τ^j := by
    rw [abs_mul,abs_of_nonneg hL]
    exact (mul_le_mul hL' (hR j hj) (abs_nonneg _) hPL).trans_eq (by ring)
  obtain ⟨_,h₁,h₂,h₃⟩ := R43_potential_ratio_spatial_jets a q ℓ α n s hn ha hq hq' hscaled hCut hSkew hErr
  change deriv B 0=2*P*(r-T*ℓ)/T+L*deriv R 0 at h₁
  change iteratedDeriv 2 B 0=2*P/T+L*iteratedDeriv 2 R 0 at h₂
  change iteratedDeriv 3 B 0=L*iteratedDeriv 3 R 0 at h₃
  have he : 2*P*(r-T*ℓ)/T=2*P*(saddleMean a (-q)-ℓ) := by
    unfold r
    field_simp [hT.ne'] <;> ring
  refine ⟨?_,?_,?_⟩
  · rw [h₁,he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*P)]
      exact (mul_le_mul_of_nonneg_left hMean (by positivity)).trans_eq (by ring)
    · simpa only [iteratedDeriv_one,pow_one] using hLR 1 (by decide)
  · rw [h₂,abs_div,abs_of_pos hq]
    refine (div_le_div_of_nonneg_right (abs_add_le _ _) hq.le).trans ?_
    rw [abs_of_nonneg (by positivity : 0≤2*P/T)]
    refine (div_le_div_of_nonneg_right (add_le_add le_rfl (hLR 2 (by decide))) hq.le).trans_eq ?_
    rw [add_div,div_div,div_div]
  · rw [h₃,abs_div,abs_of_pos (sq_pos_of_pos hq)]
    exact (div_le_div_of_nonneg_right (hLR 3 (by decide)) (sq_nonneg q)).trans_eq (by rw [div_div])

#print axioms R43_actual_potential_absolute_jets
end StrongMaximalEndpoint
