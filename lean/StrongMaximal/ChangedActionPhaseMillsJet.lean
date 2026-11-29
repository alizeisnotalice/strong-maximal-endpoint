import StrongMaximal.ChangedActionPhaseWeightedInverse

namespace StrongMaximalEndpoint
open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ENNReal

theorem R41_massInverseJet_step_real (N : ℕ) (hN : 0<N) {θ : ℝ}
    (h0 : 0<θ) (h1 : θ<1) (j : ℕ) (hj : j<3) :
    HasDerivAt (R41_massInverseJet N j) (R41_massInverseJet N (j+1) θ) θ := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (R41_massInverseJet_step N hN h0 h1 j hj)
  convert h using 1 <;> first | rfl | simp [Function.comp_apply]

theorem R41_massInverseJet_real_iterated (N : ℕ) (hN : 0<N) {θ : ℝ}
    (h0 : 0<θ) (h1 : θ<1) (j : ℕ) (hj : j≤3) :
    iteratedDeriv j (fun η => (terminalTiltMoment N 0 η)⁻¹) θ = R41_massInverseJet N j θ := by
  induction j generalizing θ with
  | zero => rfl
  | succ j ih =>
    have H : ∀ᶠ η in 𝓝 θ, η∈Ioo (0:ℝ) 1 := Ioo_mem_nhds h0 h1
    have e : iteratedDeriv j (fun η => (terminalTiltMoment N 0 η)⁻¹) =ᶠ[𝓝 θ] R41_massInverseJet N j :=
      H.mono (fun η hη => ih hη.1 hη.2 (by omega))
    rw [iteratedDeriv_succ,e.deriv_eq]
    exact (R41_massInverseJet_step_real N hN h0 h1 j (by omega)).deriv

theorem R41_massInverse_weighted (N : ℕ) (hN : 0<N) {θ : ℝ}
    (h0 : 0<θ) (h1 : θ≤1/2) (j : ℕ) (hj : j≤3) :
    θ^j*|iteratedDeriv j (fun η => (terminalTiltMoment N 0 η)⁻¹) θ| ≤ 24*θ := by
  have hz : θ<1 := by linarith
  rw [R41_massInverseJet_real_iterated N hN h0 hz j hj]
  have H := R41_massInverseJet_bound N hN h0 h1 j hj
  rw [Complex.norm_real,Real.norm_eq_abs] at H
  have ha := (R41_terminalMass_inverse_jet_bounds N hN h0 hz).1
  exact H.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ha) (by norm_num))

noncomputable def R41_millsFactor (N : ℕ) (a : ℝ) (n : ℕ) (η : ℝ) : ℝ :=
  (terminalTiltMoment N 0 η)⁻¹*(1+R41_actualMillsCorrection N a n η)⁻¹

theorem R41_millsFactor_weighted :
    ∃ K : ℝ, 0≤K ∧ ∃ C : ℝ, 0≤C ∧ ∀ (N n j : ℕ) (a θ : ℝ),
      0<N → |a|≤3 → 0<θ → θ<1/12 → 0<n → j≤3 →
      (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ) →
      K≤((n+14:ℕ):ℝ)*θ^2 →
      ContDiffAt ℝ 3 (R41_millsFactor N a n) θ ∧
      θ^j*|iteratedDeriv j (R41_millsFactor N a n) θ| ≤ C*θ := by
  obtain ⟨D,hD,hD'⟩ := R41_actualMillsCorrection_eta_bound
  let U : ℝ := (32:ℝ)^3/(1/2)
  refine ⟨2*D,by positivity,192*U,by unfold U; positivity,?_⟩
  intro N n j a θ hN ha h0 h1 hn hj hCut hSkew hErr hgate
  let T := ((n+14:ℕ):ℝ)
  let Δ := R41_actualMillsCorrection N a n
  let Q := fun η => 1+Δ η
  let I := fun η => (Q η)⁻¹
  let M := fun η => (terminalTiltMoment N 0 η)⁻¹
  have hT : 0<T := by unfold T; positivity
  have hθ1 := show θ<1 by linarith
  have hΔ : ContDiffAt ℝ 3 Δ θ :=
    R41_actualMillsCorrection_contDiffAt N a θ n hN ha h0 h1 hn hCut hSkew hErr
  have hQ : ContDiffAt ℝ 3 Q θ := contDiffAt_const.add hΔ
  have hδ (k : ℕ) (hk : k≤3) : θ^k*|iteratedDeriv k Δ θ| ≤ 1/2 := by
    have H := hD' N n k a θ hN ha h0 h1 hn hk hCut hSkew hErr
    change |iteratedDeriv k Δ θ| ≤ D/(T*θ^(k+2)) at H
    have H' := mul_le_mul_of_nonneg_left H (pow_nonneg h0.le k)
    refine H'.trans ?_
    rw [show θ^k*(D/(T*θ^(k+2)))=D/(T*θ^2) by rw [pow_add]; field_simp]
    apply (div_le_iff₀ (by positivity : 0<T*θ^2)).2
    linarith only [hgate]
  have hδ0 := hδ 0 (by decide)
  simp only [pow_zero,one_mul,iteratedDeriv_zero] at hδ0
  have hlow : (1:ℝ)/2 ≤ |Q θ| := by
    unfold Q
    have H := (abs_le.mp hδ0).1
    exact (show 1/2 ≤ 1+Δ θ by linarith).trans (le_abs_self _)
  have hzero : Q θ ≠ 0 := abs_pos.mp ((by norm_num : 0 < (1:ℝ)/2).trans_le hlow)
  have hQJ (k : ℕ) (hk : k≤3) : θ^k*|iteratedDeriv k Q θ| ≤ 2 := by
    by_cases h : k=0
    · subst k
      simp only [iteratedDeriv_zero,pow_zero,one_mul,Q]
      exact (abs_add_le (1:ℝ) (Δ θ)).trans (by norm_num; linarith)
    · have hc : (k:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
      have hOne : iteratedDeriv k (fun _ : ℝ => (1:ℝ)) θ=0 := by
        interval_cases k <;> simp_all [iteratedDeriv_succ]
      change θ^k*|iteratedDeriv k ((fun _ : ℝ => (1:ℝ))+Δ) θ| ≤ _
      rw [iteratedDeriv_add contDiffAt_const (hΔ.of_le hc),hOne,zero_add]
      exact (hδ k hk).trans (by norm_num)
  have hI : ContDiffAt ℝ 3 I θ := hQ.inv hzero
  have hIJ (k : ℕ) (hk : k≤3) : θ^k*|iteratedDeriv k I θ| ≤ U := by
    have H := R41_weighted_inverse_jet_budget hQ h0.le (by norm_num) hlow (by norm_num) hQJ k hk
    norm_num at H
    apply H.trans
    unfold U
    exact (div_le_div_iff_of_pos_right (by norm_num)).mpr
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) hk)
  have hM : ContDiffAt ℝ 3 M θ := (R41_massInverse_contDiffAt N hN θ h0 hθ1).of_le le_top
  have hjc : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have H := R41_weighted_jet_mul_budget j (hM.of_le hjc) (hI.of_le hjc) h0.le
    (show 0≤24*θ by positivity) (show 0≤U by unfold U; positivity)
    (fun i hi => R41_massInverse_weighted N hN h0 (by linarith) i (hi.trans hj))
    (fun i hi => hIJ i (hi.trans hj))
  refine ⟨hM.mul hI,H.trans ?_⟩
  have h8 : (2:ℝ)^j ≤ 8 := by interval_cases j <;> norm_num
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (show 0≤24*θ by positivity))
    (show 0≤U by unfold U; positivity)).trans_eq (by ring)

#print axioms R41_millsFactor_weighted
end StrongMaximalEndpoint
