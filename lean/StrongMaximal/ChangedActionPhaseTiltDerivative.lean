import StrongMaximal.ChangedActionPhaseBracket

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

theorem R41_millsFactor_true_saddle (N n : ℕ) (a η : ℝ)
    (hN : 0<N) (ha : |a|≤3) (h0 : 0<η) (h1 : η<1/12) (hn : 0<n)
    (hCut : (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ)) (hSkew : (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ)) :
    let r := ((n+14:ℕ):ℝ)*saddleMean a η
    R41_referenceDensity a (n+14) r/(referencePayoff a N (n+14) r).toReal =
      R41_millsFactor N a n η := by
  intro r
  let g := actualCenteredTiltedDensity a η (n+13) 0
  let V := (centeredWeightedPayoff a η N (n+14) 0).toReal
  let H := terminalTiltMoment N 0 η
  have hη : η<1 := by linarith
  have hH : 0 < H := R41_terminalMass_pos hN h0 hη
  have hG : 0 < g := (show 0<halfNormalFloor/28/Real.sqrt (n:ℝ) by
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    positivity [halfNormalFloor_pos]).trans_le (R41_actual_center_floor a η n ha h0.le h1.le hn hCut hSkew hErr)
  have k := R41_true_saddle_ratio a η N hη (k:=n+13) (by omega) (r:=r) (by rfl)
  change R41_referenceDensity a (n+14) r/(referencePayoff a N (n+14) r).toReal = _
  change R41_physicalDensity a 0 (n+13) r/(referencePayoff a N (n+14) r).toReal = _
  rw [k]
  unfold R41_millsFactor R41_actualMillsCorrection
  change g/V = H⁻¹*(1+(V/(H*g)-1))⁻¹
  rw [show 1+(V/(H*g)-1)=V/(H*g) by ring,inv_div]
  by_cases he : V=0
  · simp [he]
  · field_simp

/-- R41's genuine phase expressed in the tilt coordinate.  This is the
intermediate fixed-time estimate before physical inverse differentiation. -/
theorem R41_phase_tilt_weighted (α S K : ℝ) (hα : 0≤α) (hS : 0≤S) (hK : 0≤K) :
    ∃ G : ℝ, 0≤G ∧ ∃ C : ℝ, 0≤C ∧ ∀ (a ℓ θ : ℝ) (s : ℕ→ℝ) (N n j : ℕ),
      0<N → 0≤a → |a|≤3 → 0<θ → θ<1/12 → 0<n → j≤3 → |s (n+16)|≤S →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      |saddleMean a 0-ℓ|≤K*θ →
      1+Real.log ((n+16:ℕ):ℝ)≤((n+16:ℕ):ℝ)*θ^2 →
      G≤((n+16:ℕ):ℝ)*θ^2 →
      let w := fun η => R41_actualPhase a ℓ α s N (n+16) (((n+16:ℕ):ℝ)*saddleMean a η)
      ContDiffAt ℝ 3 w θ ∧ θ^j*|iteratedDeriv j w θ|≤C*((n+16:ℕ):ℝ)*θ^3 := by
  obtain ⟨G,hG,U,hU,hM⟩ := R41_millsFactor_weighted
  obtain ⟨B,hB,hB'⟩ := R41_saddleBracket_weighted α S K hα hS hK
  refine ⟨G,hG,8*U*B,by positivity,?_⟩
  intro a ℓ θ s N n j hN ha0 ha h0 h1 hn hj hs hCut hSkew hErr hMatch hWidth hGate w
  let T := ((n+16:ℕ):ℝ)
  let F := R41_millsFactor N a (n+2)
  let Bk := R41_saddleBracket a ℓ α s n
  have hT : 0<T := by unfold T; positivity
  have eT : n+2+14=n+16 := by omega
  have hF (k : ℕ) (hk : k≤3) : ContDiffAt ℝ 3 F θ ∧ θ^k*|iteratedDeriv k F θ|≤U*θ :=
    hM N (n+2) k a θ hN ha h0 h1 (by omega) hk
      (by simpa only [eT] using hCut) (by simpa only [eT] using hSkew)
      (by simpa only [eT] using hErr) (by simpa only [eT] using hGate)
  have hJ (k : ℕ) (hk : k≤3) : ContDiffAt ℝ 3 Bk θ ∧ θ^k*|iteratedDeriv k Bk θ|≤B*T*θ^2 :=
    hB' a ℓ θ s n k ha0 ha h0 h1 hn hk hs hCut hSkew hErr hMatch hWidth
  have he : w =ᶠ[𝓝 θ] F*Bk := by
    filter_upwards [Ioo_mem_nhds h0 h1] with η hη
    have hf := R41_millsFactor_true_saddle N (n+2) a η hN ha hη.1 hη.2 (by omega)
      (by simpa only [eT] using hCut) (by simpa only [eT] using hSkew) (by simpa only [eT] using hErr)
    simp only [eT] at hf
    change R41_actualPhase a ℓ α s N (n+16) (T*saddleMean a η) = F η*Bk η
    rw [R41_actualPhase_at_saddle a ℓ α η s N n ha0 (hη.2.trans (by norm_num))]
    unfold F Bk R41_saddleBracket
    rw [hf]
  have hFc := (hF 0 (by decide)).1
  have hJc := (hJ 0 (by decide)).1
  have hjc : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  refine ⟨(hFc.mul hJc).congr_of_eventuallyEq he,?_⟩
  rw [he.iteratedDeriv_eq]
  have h := R41_weighted_jet_mul_budget j (hFc.of_le hjc) (hJc.of_le hjc) h0.le
    (show 0≤U*θ by positivity) (show 0≤B*T*θ^2 by positivity)
    (fun k hk => (hF k (hk.trans hj)).2) (fun k hk => (hJ k (hk.trans hj)).2)
  have h8 : (2:ℝ)^j≤8 := by interval_cases j <;> norm_num
  exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (show 0≤U*θ by positivity))
    (show 0≤B*T*θ^2 by positivity)).trans_eq (by ring))

#print axioms R41_millsFactor_true_saddle
#print axioms R41_phase_tilt_weighted
end StrongMaximalEndpoint
