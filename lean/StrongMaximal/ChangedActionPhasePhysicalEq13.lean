import StrongMaximal.ChangedActionPhasePhysicalTransfer

namespace StrongMaximalEndpoint
open Set Filter
open scoped Topology ContDiff

/-- Pointwise form of R41 (13) for the actual physical phase, not an
assumption about an auxiliary test function. -/
theorem R41_actualPhase_equation13_at_saddle (α S K : ℝ) (hα : 0 ≤ α) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    ∃ G : ℝ, 0≤G ∧ ∃ C : ℝ, 0≤C ∧ ∀ (a ℓ θ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → |a|≤3 → 0<θ → θ<1/12 → 0<n → |s (n+16)|≤S →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      |saddleMean a 0-ℓ|≤K*θ →
      1+Real.log ((n+16:ℕ):ℝ)≤((n+16:ℕ):ℝ)*θ^2 →
      G≤((n+16:ℕ):ℝ)*θ^2 →
      let t := n+16
      let T := (t:ℝ)
      let r := T*saddleMean a θ
      let w := R41_actualPhase a ℓ α s N t
      ContDiffAt ℝ 3 w r ∧ |deriv w r|≤C*θ^2 ∧
        |iteratedDeriv 2 w r|≤C*θ/T ∧ |iteratedDeriv 3 w r|≤C/T^2 := by
  obtain ⟨G,hG,C,hC,hB⟩ := R41_phase_tilt_weighted α S K hα hS hK
  obtain ⟨A,hA,hB'⟩ := R41_saddleMean_real_bound
  let M := 1+3*(1+A)*A^2+A
  have hM : 0≤M := by unfold M; positivity
  have hM1 : 1≤M := by unfold M; nlinarith only [hA,mul_nonneg (show 0≤3*(1+A) by positivity) (sq_nonneg A)]
  have hMA : 1+A≤M := by unfold M; nlinarith only [mul_nonneg (show 0≤3*(1+A) by positivity) (sq_nonneg A)]
  refine ⟨G,hG,C*M,by positivity,?_⟩
  intro a ℓ θ s N n hN ha0 ha h0 h1 hn hs hCut hSkew hErr hMatch hWidth hGate t T r w
  let R := fun η => T*saddleMean a η
  have W (j : ℕ) (hj : j≤3) : ContDiffAt ℝ 3 (w ∘ R) θ ∧
      θ^j*|iteratedDeriv j (w ∘ R) θ|≤C*T*θ^3 :=
    hB a ℓ θ s N n j hN ha0 ha h0 h1 hn hj hs hCut hSkew hErr hMatch hWidth hGate
  have hT : 0<T := by dsimp [T,t]; positivity
  have hlim : θ<1 := by linarith
  have hR : ContDiffAt ℝ 3 R θ :=
    (contDiffAt_const (c:=T)).mul ((hB' a θ 0 ha h0.le h1.le (by decide)).1.of_le le_top)
  have hDer : deriv R θ = T*tiltedVariance a θ :=
    ((R41_saddleMean_hasDerivAt_variance a θ hlim).const_mul T).deriv
  have hD1 : T ≤ deriv R θ := by
    rw [hDer]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (tiltedVariance_one_le a θ h0.le hlim) hT.le
  have hD (j : ℕ) (hj : j≤3) : |iteratedDeriv j R θ|≤T*A := by
    unfold R
    rw [iteratedDeriv_const_mul_field,abs_mul,abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left (hB' a θ j ha h0.le h1.le hj).2 hT.le
  have hD1u : deriv R θ ≤ T*A := by
    have h := hD 1 (by decide)
    rw [iteratedDeriv_one] at h
    exact (le_abs_self _).trans h
  have hW1 : |deriv (w ∘ R) θ|≤C*T*θ^2 := by
    have h := (W 1 (by decide)).2
    rw [iteratedDeriv_one,pow_one] at h
    exact (mul_le_mul_iff_of_pos_left h0).mp (h.trans_eq (by ring))
  have hW2 : |iteratedDeriv 2 (w ∘ R) θ|≤C*T*θ := by
    have h := (W 2 (by decide)).2
    exact (mul_le_mul_iff_of_pos_left (pow_pos h0 2)).mp (h.trans_eq (by ring))
  have hW3 : |iteratedDeriv 3 (w ∘ R) θ|≤C*T := by
    have h := (W 3 (by decide)).2
    exact (mul_le_mul_iff_of_pos_left (pow_pos h0 3)).mp (h.trans_eq (by ring))
  obtain ⟨h,p₁,p₂,p₃⟩ := R41_physical_transfer_three hR (W 0 (by decide)).1 h0 hlim.le hT
    hA hC hD1 hD1u (hD 2 (by decide)) (hD 3 (by decide)) hW1 hW2 hW3
  refine ⟨h,p₁.trans ?_,p₂.trans ?_,p₃⟩
  · have h := mul_le_mul_of_nonneg_left hM1 hC
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg θ)
    simpa only [mul_one] using h'
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMA hC) h0.le) hT.le

#print axioms R41_actualPhase_equation13_at_saddle
end StrongMaximalEndpoint
