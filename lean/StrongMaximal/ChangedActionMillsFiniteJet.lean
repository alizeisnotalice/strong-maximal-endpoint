import StrongMaximal.ChangedActionMillsActual

namespace StrongMaximalEndpoint
open scoped BigOperators
open Set Filter

def R41_terminalD (N θ : ℝ) : ℝ := 1+(N-1)*θ
noncomputable def R41_terminalRatio (N θ : ℝ) : ℝ := N*θ/(R41_terminalD N θ)
noncomputable def R41_terminalRatio1 (N θ : ℝ) : ℝ := N/(R41_terminalD N θ)^2
noncomputable def R41_terminalRatio2 (N θ : ℝ) : ℝ := (-2*N*(N-1))/(R41_terminalD N θ)^3
noncomputable def R41_terminalRatio3 (N θ : ℝ) : ℝ := (6*N*(N-1)^2)/(R41_terminalD N θ)^4

theorem R41_terminalD_hasDerivAt (N θ : ℝ) :
    HasDerivAt (R41_terminalD N) (N-1) θ := by
  unfold R41_terminalD
  simpa using (((hasDerivAt_id θ).const_mul (N-1)).const_add 1)

theorem R41_terminalRatio_hasDerivAt (N θ : ℝ) (hd : R41_terminalD N θ ≠ 0) :
    HasDerivAt (R41_terminalRatio N) (R41_terminalRatio1 N θ) θ := by
  have h := ((hasDerivAt_id θ).const_mul N).div (R41_terminalD_hasDerivAt N θ) hd
  convert h using 1
  · rfl
  · unfold R41_terminalRatio1
    change N/(R41_terminalD N θ)^2 =
      (N*1*R41_terminalD N θ - N*θ*(N-1))/(R41_terminalD N θ)^2
    congr 1
    unfold R41_terminalD
    ring

theorem R41_terminalRatio1_hasDerivAt (N θ : ℝ) (hd : R41_terminalD N θ ≠ 0) :
    HasDerivAt (R41_terminalRatio1 N) (R41_terminalRatio2 N θ) θ := by
  have hD := R41_terminalD_hasDerivAt N θ
  have h := ((hD.pow 2).inv (pow_ne_zero 2 hd)).const_mul N
  convert h using 1
  · funext x
    unfold R41_terminalRatio1
    simp only [Pi.inv_apply, Pi.pow_apply, div_eq_mul_inv]
  · unfold R41_terminalRatio2
    simp only [Pi.pow_apply]
    field_simp [hd]
    <;> ring

theorem R41_terminalRatio2_hasDerivAt (N θ : ℝ) (hd : R41_terminalD N θ ≠ 0) :
    HasDerivAt (R41_terminalRatio2 N) (R41_terminalRatio3 N θ) θ := by
  have hD := R41_terminalD_hasDerivAt N θ
  have h := ((hD.pow 3).inv (pow_ne_zero 3 hd)).const_mul (-2*N*(N-1))
  convert h using 1
  · funext x
    unfold R41_terminalRatio2
    simp only [Pi.inv_apply, Pi.pow_apply, div_eq_mul_inv]
  · unfold R41_terminalRatio3
    simp only [Pi.pow_apply]
    field_simp [hd]
    <;> ring

theorem R41_terminalMass_inverse_eq (N : ℕ) (hN : 0<N) {θ : ℝ}
    (hθ : 0<θ) (h1 : θ<1) :
    (terminalTiltMoment N 0 θ)⁻¹ = θ*(1-θ)*R41_terminalRatio (N:ℝ) θ := by
  rw [terminalTiltMass_exact N hθ h1]
  have hR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd : 0<R41_terminalD (N:ℝ) θ := by
    unfold R41_terminalD
    have : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    positivity
  unfold R41_terminalRatio
  apply (inv_eq_iff_eq_inv).2
  apply (eq_inv_of_mul_eq_one_right ?_)
  have hh : (1/(θ*(1-θ))+1/((N:ℝ)*θ^2))*
      (θ*(1-θ)*((N:ℝ)*θ/R41_terminalD (N:ℝ) θ)) = 1 := by
    field_simp [hθ.ne', (sub_pos.mpr h1).ne',hR.ne', hd.ne']
    unfold R41_terminalD
    ring
  simpa [mul_comm] using hh

theorem R41_terminalRatio_bounds {N θ : ℝ} (hN : 1≤N) (hθ : 0<θ) (h1 : θ≤1) :
    |R41_terminalRatio N θ| ≤ 1 ∧
    θ*|R41_terminalRatio1 N θ| ≤ 1 ∧
    θ^2*|R41_terminalRatio2 N θ| ≤ 2 ∧
    θ^3*|R41_terminalRatio3 N θ| ≤ 6 := by
  let d := R41_terminalD N θ
  let u := N*θ/d
  let v := (N-1)*θ/d
  have hD0 : 1≤d := by
    unfold d R41_terminalD
    linarith [mul_nonneg (sub_nonneg.mpr hN) hθ.le]
  have hd : 0<d := by linarith
  have hu0 : 0≤u := by unfold u; positivity
  have hv0 : 0≤v := by unfold v; positivity
  have hu : u≤1 := by
    unfold u
    apply (div_le_one hd).2
    unfold d R41_terminalD
    linarith
  have hv : v≤1 := by
    unfold v
    apply (div_le_one hd).2
    unfold d R41_terminalD
    linarith
  have hi0 : 0≤d⁻¹ := inv_nonneg.mpr hd.le
  have hi : d⁻¹≤1 := inv_le_one_of_one_le₀ hD0
  have hA : θ*|R41_terminalRatio1 N θ| = u*d⁻¹ := by
    unfold R41_terminalRatio1
    change θ*|N/d^2| = _
    rw [abs_of_nonneg (by positivity)]
    unfold u
    field_simp [hd.ne']
    <;> ring
  have hB : θ^2*|R41_terminalRatio2 N θ| = 2*(u*v*d⁻¹) := by
    unfold R41_terminalRatio2
    change θ^2*|(-2*N*(N-1))/d^3| = _
    have hn : (-2*N*(N-1))/d^3 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have hk : 0≤N*(N-1) := by positivity
      nlinarith only [hk]
    rw [abs_of_nonpos hn]
    unfold u v
    field_simp [hd.ne']
    <;> ring
  have hC : θ^3*|R41_terminalRatio3 N θ| = 6*(u*v^2*d⁻¹) := by
    unfold R41_terminalRatio3
    change θ^3*|(6*N*(N-1)^2)/d^4| = _
    rw [abs_of_nonneg (by positivity)]
    unfold u v
    field_simp [hd.ne']
    <;> ring
  refine ⟨by change |u|≤1; rwa [abs_of_nonneg hu0], ?_, ?_, ?_⟩
  · rw [hA]
    exact (mul_le_mul hu hi hi0 zero_le_one).trans_eq (by norm_num)
  · rw [hB]
    have h := mul_le_mul (mul_le_mul hu hv hv0 zero_le_one) hi hi0 (by norm_num : 0≤(1:ℝ)*1)
    nlinarith only [h]
  · rw [hC]
    have hv2 : v^2 ≤ 1 := by nlinarith only [sq_nonneg (v-1), mul_nonpos_of_nonneg_of_nonpos hv0 (sub_nonpos.mpr hv), hv]
    have h := mul_le_mul (mul_le_mul hu hv2 (sq_nonneg _) zero_le_one) hi hi0 (by norm_num : 0≤(1:ℝ)*1)
    nlinarith only [h]

noncomputable def R41_terminalInverse1 (N θ : ℝ) : ℝ :=
  (1-2*θ)*R41_terminalRatio N θ + θ*(1-θ)*R41_terminalRatio1 N θ

noncomputable def R41_terminalInverse2 (N θ : ℝ) : ℝ :=
  -2*R41_terminalRatio N θ + 2*(1-2*θ)*R41_terminalRatio1 N θ +
    θ*(1-θ)*R41_terminalRatio2 N θ

noncomputable def R41_terminalInverse3 (N θ : ℝ) : ℝ :=
  -6*R41_terminalRatio1 N θ + 3*(1-2*θ)*R41_terminalRatio2 N θ +
    θ*(1-θ)*R41_terminalRatio3 N θ

theorem R41_terminalQuadratic_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun x : ℝ => x*(1-x)) (1-2*θ) θ := by
  have h := (hasDerivAt_id θ).mul ((hasDerivAt_id θ).const_sub 1)
  convert h using 1
  · rfl
  · simp only [id_eq]
    ring

theorem R41_terminalSlope_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun x : ℝ => 1-2*x) (-2) θ := by
  simpa using ((hasDerivAt_id θ).const_mul 2).const_sub 1

theorem R41_terminalMass_inverse_hasDerivAt (N : ℕ) (hN : 0<N) {θ : ℝ}
    (hθ : 0<θ) (h1 : θ<1) :
    HasDerivAt (fun x => (terminalTiltMoment N 0 x)⁻¹) (R41_terminalInverse1 N θ) θ := by
  have hd : R41_terminalD (N:ℝ) θ ≠ 0 := by
    have : 1≤(N:ℝ) := by exact_mod_cast hN
    unfold R41_terminalD
    positivity
  have h := (R41_terminalQuadratic_hasDerivAt θ).mul (R41_terminalRatio_hasDerivAt N θ hd)
  apply (show HasDerivAt (fun x : ℝ => x*(1-x)*R41_terminalRatio N x)
      (R41_terminalInverse1 N θ) θ from by
      convert h using 1
      unfold R41_terminalInverse1
      ring).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hθ, gt_mem_nhds h1] with x hx h₁
  exact R41_terminalMass_inverse_eq N hN hx h₁

theorem R41_terminalInverse1_hasDerivAt (N θ : ℝ) (hd : R41_terminalD N θ ≠ 0) :
    HasDerivAt (R41_terminalInverse1 N) (R41_terminalInverse2 N θ) θ := by
  have h1 := (R41_terminalSlope_hasDerivAt θ).mul (R41_terminalRatio_hasDerivAt N θ hd)
  have h2 := (R41_terminalQuadratic_hasDerivAt θ).mul (R41_terminalRatio1_hasDerivAt N θ hd)
  convert h1.add h2 using 1
  · rfl
  · unfold R41_terminalInverse2; ring

theorem R41_terminalInverse2_hasDerivAt (N θ : ℝ) (hd : R41_terminalD N θ ≠ 0) :
    HasDerivAt (R41_terminalInverse2 N) (R41_terminalInverse3 N θ) θ := by
  have h1 := (R41_terminalRatio_hasDerivAt N θ hd).const_mul (-2)
  have h2 := ((R41_terminalSlope_hasDerivAt θ).mul
    (R41_terminalRatio1_hasDerivAt N θ hd)).const_mul 2
  have h3 := (R41_terminalQuadratic_hasDerivAt θ).mul (R41_terminalRatio2_hasDerivAt N θ hd)
  convert (h1.add h2).add h3 using 1
  · funext x; unfold R41_terminalInverse2; simp only [Pi.add_apply, Pi.mul_apply]; ring
  · unfold R41_terminalInverse3; ring

/-- Uniform finite-terminal derivatives through third order, at the
correct powers of the positive saddle parameter; no N→∞ replacement. -/
theorem R41_terminalMass_inverse_jet_bounds (N : ℕ) (hN : 0<N) {θ : ℝ}
    (hθ : 0<θ) (h1 : θ<1) :
    |(terminalTiltMoment N 0 θ)⁻¹| ≤ θ ∧
    |R41_terminalInverse1 N θ| ≤ 2 ∧
    θ*|R41_terminalInverse2 N θ| ≤ 6 ∧
    θ^2*|R41_terminalInverse3 N θ| ≤ 18 := by
  let P := θ*(1-θ)
  let Q := 1-2*θ
  let r₀ := R41_terminalRatio (N:ℝ) θ
  let r₁ := R41_terminalRatio1 (N:ℝ) θ
  let r₂ := R41_terminalRatio2 (N:ℝ) θ
  let r₃ := R41_terminalRatio3 (N:ℝ) θ
  have hP : 0≤P := by unfold P; positivity
  have hP' : P≤θ := by unfold P; nlinarith [sq_nonneg θ]
  have hQ : |Q|≤1 := abs_le.mpr (by unfold Q; constructor <;> linarith)
  have hN' : 1≤(N:ℝ) := by exact_mod_cast hN
  obtain ⟨h0,hA,hB,hC⟩ := R41_terminalRatio_bounds hN' hθ h1.le
  change |r₀|≤1 at h0
  change θ*|r₁|≤1 at hA
  change θ^2*|r₂|≤2 at hB
  change θ^3*|r₃|≤6 at hC
  have h01 : P*|r₁| ≤ 1 := (mul_le_mul_of_nonneg_right hP' (abs_nonneg _)).trans hA
  have h21 : θ*P*|r₂| ≤ 2 := by
    calc
      _ ≤ θ*θ*|r₂| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP' hθ.le) (abs_nonneg _)
      _ ≤ _ := by simpa only [pow_two] using hB
  have h31 : θ^2*P*|r₃| ≤ 6 := by
    calc
      _ ≤ θ^2*θ*|r₃| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP' (sq_nonneg _)) (abs_nonneg _)
      _ ≤ _ := by simpa only [pow_succ] using hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [R41_terminalMass_inverse_eq N hN hθ h1]
    change |P*r₀| ≤ θ
    rw [abs_mul,abs_of_nonneg hP]
    exact (mul_le_mul_of_nonneg_left h0 hP).trans (by simpa using hP')
  · change |Q*r₀+P*r₁| ≤ 2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hP]
    have hx := mul_le_mul hQ h0 (abs_nonneg _) zero_le_one
    linarith [h01]
  · change θ*|-2*r₀+2*Q*r₁+P*r₂| ≤ 6
    have hb : θ*|2*Q*r₁| ≤ 2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      have hx := mul_le_mul hQ hA (by positivity : 0≤θ*|r₁|) zero_le_one
      nlinarith only [hx]
    have ha : θ*|-2*r₀| ≤ 2 := by
      rw [abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ)≤0)]
      have hx := mul_le_mul h1.le h0 (abs_nonneg _) zero_le_one
      nlinarith only [hx]
    have hc : θ*|P*r₂| ≤ 2 := by
      rw [abs_mul,abs_of_nonneg hP,← mul_assoc]
      exact h21
    have htri := (abs_add_le (-2*r₀+2*Q*r₁) (P*r₂)).trans
      (add_le_add_left (abs_add_le (-2*r₀) (2*Q*r₁)) _)
    have hx := mul_le_mul_of_nonneg_left htri hθ.le
    linarith only [hx,ha,hb,hc]
  · change θ^2*|-6*r₁+3*Q*r₂+P*r₃| ≤ 18
    have ha : θ^2*|-6*r₁| ≤ 6 := by
      rw [abs_mul,abs_of_nonpos (by norm_num : (-6:ℝ)≤0)]
      have hx := mul_le_mul h1.le hA (by positivity : 0≤θ*|r₁|) zero_le_one
      nlinarith only [hx]
    have hb : θ^2*|3*Q*r₂| ≤ 6 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(3:ℝ))]
      have hx := mul_le_mul hQ hB (by positivity : 0≤θ^2*|r₂|) zero_le_one
      nlinarith only [hx]
    have hc : θ^2*|P*r₃| ≤ 6 := by
      rw [abs_mul,abs_of_nonneg hP,← mul_assoc]
      exact h31
    have htri := (abs_add_le (-6*r₁+3*Q*r₂) (P*r₃)).trans
      (add_le_add_left (abs_add_le (-6*r₁) (3*Q*r₂)) _)
    have hx := mul_le_mul_of_nonneg_left htri (sq_nonneg θ)
    linarith only [hx,ha,hb,hc]

#print axioms R41_terminalMass_inverse_jet_bounds
#print axioms R41_terminalMass_inverse_hasDerivAt
#print axioms R41_terminalInverse1_hasDerivAt
#print axioms R41_terminalInverse2_hasDerivAt
#print axioms R41_terminalRatio_bounds
#print axioms R41_terminalRatio_hasDerivAt
#print axioms R41_terminalRatio1_hasDerivAt
#print axioms R41_terminalRatio2_hasDerivAt
#print axioms R41_terminalMass_inverse_eq
end StrongMaximalEndpoint
