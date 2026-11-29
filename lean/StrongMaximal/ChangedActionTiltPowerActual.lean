import StrongMaximal.ChangedActionTiltPowerBudget

namespace StrongMaximalEndpoint
open Set
open scoped ContDiff

theorem R41_eta_slice_smooth {F : R41_SpectralPoint→ℂ}
    (h : ContDiffOn ℝ ⊤ F R41_jointDomain) (a u : ℝ) :
    ContDiffOn ℝ ⊤ (fun t : ℝ => F (a,(t,u))) (Iio 1) := by
  intro x hx
  let L := fun t : ℝ => (a,(t,u))
  have hL : ContDiffAt ℝ ⊤ L x := by unfold L; fun_prop
  have hy : L x∈R41_jointDomain := hx
  exact (((h (L x) hy).contDiffAt (R41_jointDomain_open.mem_nhds hy)).comp x hL).contDiffWithinAt

theorem R41_actual_spectral_uniform_constant :
    ∃ M : ℝ, 1≤M ∧ ∀ (a θ u : ℝ), |a|≤3 → 0≤θ → θ≤1/12 → |u|≤1 →
      (∀ j≤3, ‖iteratedDeriv j (fun η => R41_trueCenteredFactor a η u-R41_gaussianFactor a η u) θ‖
        ≤ M*|u|^3) ∧
      (∀ j : ℕ, 0 < j → j≤3 →
        ‖iteratedDeriv j (fun η => R41_trueCenteredFactor a η u) θ‖ ≤ M*|u|^2 ∧
        ‖iteratedDeriv j (fun η => R41_gaussianFactor a η u) θ‖ ≤ M*|u|^2) := by
  classical
  choose c hc using R41_factorDifference_cubic
  have hp (j : ℕ) := R41_trueCenteredFactor_positive_eta_quadratic (j:=j+1) (by omega)
  have hq (j : ℕ) := R41_gaussianFactor_positive_eta_quadratic (j:=j+1) (by omega)
  choose p hp using hp
  choose q hq using hq
  let M := 1+(∑ j ∈ Finset.range 4,c j)+(∑ j ∈ Finset.range 3,(p j+q j))
  have hc0 : 0 ≤ ∑ j ∈ Finset.range 4,c j := Finset.sum_nonneg (fun j _ => (hc j).1)
  have hq0 : 0 ≤ ∑ j ∈ Finset.range 3,(p j+q j) :=
    Finset.sum_nonneg (fun j _ => add_nonneg (hp j).1 (hq j).1)
  refine ⟨M,by unfold M; linarith,?_⟩
  intro a θ u ha hθ0 hθ1 hu
  constructor
  · intro j hj
    have h := Finset.single_le_sum (f:=c) (s:=Finset.range 4)
      (fun j _ => (hc j).1) (a:=j) (Finset.mem_range.mpr (by omega))
    exact ((hc j).2 a θ u ha hθ0 hθ1 hu).trans
      (mul_le_mul_of_nonneg_right (by unfold M; linarith) (by positivity))
  · intro j hj h3
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have h := Finset.single_le_sum (f:=fun j=>p j+q j) (s:=Finset.range 3)
      (fun j _ => add_nonneg (hp j).1 (hq j).1) (a:=l) (Finset.mem_range.mpr (by omega))
    exact ⟨((hp l).2 a θ u ha hθ0 hθ1 hu).trans
      (mul_le_mul_of_nonneg_right (by unfold M; linarith [(hq l).1]) (by positivity)),
      ((hq l).2 a θ u ha hθ0 hθ1 hu).trans
      (mul_le_mul_of_nonneg_right (by unfold M; linarith [(hp l).1]) (by positivity))⟩

/-- Third tilt derivative of the true integer-time centered characteristic
function minus its Gaussian comparison: uniform low-frequency cubic and
retained time-exponential damping. -/
theorem R41_actual_power_difference_third :
    ∃ M : ℝ, 1≤M ∧ ∀ (a θ u : ℝ) (n : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → |u|≤1 →
      ‖iteratedDeriv 3 (fun η =>
        (R41_trueCenteredFactor a η u)^(n+4)-(R41_gaussianFactor a η u)^(n+4)) θ‖ ≤
        15*((n:ℝ)+4)*(M*|u|^3)*(1+((n:ℝ)+4)*(M*|u|^2))^3*
          Real.exp (-(n:ℝ)*u^2/4) := by
  obtain ⟨M,hM,hU⟩ := R41_actual_spectral_uniform_constant
  refine ⟨M,hM,?_⟩
  intro a θ u n ha hθ0 hθ1 hu
  let P := fun x => R41_trueCenteredFactor a x u
  let Q := fun x => R41_gaussianFactor a x u
  let ρ := Real.exp (-u^2/4)
  let D := M*|u|^3
  let U := M*|u|^2
  have hθ : θ<1 := hθ1.trans_lt (by norm_num)
  have hp := R41_eta_slice_smooth R41_trueCenteredFactor_joint_smooth a u
  have hq := R41_eta_slice_smooth R41_gaussianFactor_joint_smooth a u
  change ContDiffOn ℝ ⊤ P (Iio 1) at hp
  change ContDiffOn ℝ ⊤ Q (Iio 1) at hq
  have hx : θ∈Iio (1:ℝ) := hθ
  have hp' := (hp θ hx).contDiffAt (isOpen_Iio.mem_nhds hx)
  have hq' := (hq θ hx).contDiffAt (isOpen_Iio.mem_nhds hx)
  have hρ : 0≤ρ := Real.exp_nonneg _
  have hρ1 : ρ≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have h0p : ‖P θ‖≤ρ := R41_trueCenteredFactor_gaussian_damping a θ u hθ0 hθ hu
  have h0q : ‖Q θ‖≤ρ := R41_gaussianFactor_damping a θ u hθ0 hθ
  obtain ⟨hΔ,hj⟩ := hU a θ u ha hθ0 hθ1 hu
  have h0 : ‖P θ-Q θ‖≤D := by simpa only [iteratedDeriv_zero] using hΔ 0 (by decide)
  have hDif (j : ℕ) (hj : j≤3) : ‖iteratedDeriv j P θ-iteratedDeriv j Q θ‖≤D := by
    change ‖iteratedDeriv j (fun η => P η) θ-iteratedDeriv j (fun η => Q η) θ‖≤D
    rw [← iteratedDeriv_sub (hp'.of_le le_top) (hq'.of_le le_top)]
    exact hΔ j hj
  obtain ⟨hp₁,hq₁⟩ := hj 1 (by decide) (by decide)
  obtain ⟨hp₂,hq₂⟩ := hj 2 (by decide) (by decide)
  obtain ⟨hp₃,hq₃⟩ := hj 3 (by decide) (by decide)
  simp only [iteratedDeriv_one] at hp₁ hq₁
  have e1 := hDif 1 (by decide)
  simp only [iteratedDeriv_one] at e1
  have hmain := R41_powD3_difference_common_budget hρ hρ1 h0p h0q h0
    hp₁ hq₁ e1 hp₂ hq₂ (hDif 2 (by decide)) hp₃ (hDif 3 (by decide))
    (D:=D) le_rfl le_rfl n
  let S := fun x => P x^(n+4)
  let T := fun x => Q x^(n+4)
  have hs : ContDiffAt ℝ 3 S θ := (hp'.pow _).of_le le_top
  have ht : ContDiffAt ℝ 3 T θ := (hq'.pow _).of_le le_top
  have es : iteratedDeriv 3 S θ=R41_powD3 (n+1) (P θ) (deriv P θ)
      (iteratedDeriv 2 P θ) (iteratedDeriv 3 P θ) :=
    (R41_iteratedDeriv_power_jets isOpen_Iio hp hx (n+1)).2.2
  have et : iteratedDeriv 3 T θ=R41_powD3 (n+1) (Q θ) (deriv Q θ)
      (iteratedDeriv 2 Q θ) (iteratedDeriv 3 Q θ) :=
    (R41_iteratedDeriv_power_jets isOpen_Iio hq hx (n+1)).2.2
  change ‖iteratedDeriv 3 (S-T) θ‖ ≤ _
  rw [iteratedDeriv_sub hs ht,es,et]
  unfold ρ at hmain
  rw [← Real.exp_nat_mul,show (n:ℝ)*(-u^2/4)=-(n:ℝ)*u^2/4 by ring] at hmain
  exact hmain

/-- All tilt derivatives through order three of the true integer-time
characteristic function minus its Gaussian comparison. -/
theorem R41_actual_power_difference_all :
    ∃ M : ℝ, 1≤M ∧ ∀ (a θ u : ℝ) (n j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → |u|≤1 → j≤3 →
      ‖iteratedDeriv j (fun η =>
        (R41_trueCenteredFactor a η u)^(n+4)-(R41_gaussianFactor a η u)^(n+4)) θ‖ ≤
        15*((n:ℝ)+4)*(M*|u|^3)*(1+((n:ℝ)+4)*(M*|u|^2))^3*
          Real.exp (-(n:ℝ)*u^2/4) := by
  obtain ⟨M,hM,hU⟩ := R41_actual_spectral_uniform_constant
  refine ⟨M,hM,?_⟩
  intro a θ u n k ha hθ0 hθ1 hu hk
  let P := fun x => R41_trueCenteredFactor a x u
  let Q := fun x => R41_gaussianFactor a x u
  let ρ := Real.exp (-u^2/4)
  let D := M*|u|^3
  let U := M*|u|^2
  have hθ : θ<1 := hθ1.trans_lt (by norm_num)
  have hp := R41_eta_slice_smooth R41_trueCenteredFactor_joint_smooth a u
  have hq := R41_eta_slice_smooth R41_gaussianFactor_joint_smooth a u
  change ContDiffOn ℝ ⊤ P (Iio 1) at hp
  change ContDiffOn ℝ ⊤ Q (Iio 1) at hq
  have hx : θ∈Iio (1:ℝ) := hθ
  have hp' := (hp θ hx).contDiffAt (isOpen_Iio.mem_nhds hx)
  have hq' := (hq θ hx).contDiffAt (isOpen_Iio.mem_nhds hx)
  have hρ : 0≤ρ := Real.exp_nonneg _
  have hρ1 : ρ≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have h0p : ‖P θ‖≤ρ := R41_trueCenteredFactor_gaussian_damping a θ u hθ0 hθ hu
  have h0q : ‖Q θ‖≤ρ := R41_gaussianFactor_damping a θ u hθ0 hθ
  obtain ⟨hΔ,hj⟩ := hU a θ u ha hθ0 hθ1 hu
  have h0 : ‖P θ-Q θ‖≤D := by simpa only [iteratedDeriv_zero] using hΔ 0 (by decide)
  have hDif (j : ℕ) (hj : j≤3) : ‖iteratedDeriv j P θ-iteratedDeriv j Q θ‖≤D := by
    change ‖iteratedDeriv j (fun η => P η) θ-iteratedDeriv j (fun η => Q η) θ‖≤D
    rw [← iteratedDeriv_sub (hp'.of_le le_top) (hq'.of_le le_top)]
    exact hΔ j hj
  obtain ⟨hp₁,hq₁⟩ := hj 1 (by decide) (by decide)
  obtain ⟨hp₂,hq₂⟩ := hj 2 (by decide) (by decide)
  obtain ⟨hp₃,hq₃⟩ := hj 3 (by decide) (by decide)
  simp only [iteratedDeriv_one] at hp₁ hq₁
  have e1 := hDif 1 (by decide)
  simp only [iteratedDeriv_one] at e1
  have hmain := R41_powD3_difference_common_budget hρ hρ1 h0p h0q h0
    hp₁ hq₁ e1 hp₂ hq₂ (hDif 2 (by decide)) hp₃ (hDif 3 (by decide))
    (D:=D) le_rfl le_rfl n
  let S := fun x => P x^(n+4)
  let T := fun x => Q x^(n+4)
  have hs : ContDiffAt ℝ 3 S θ := (hp'.pow _).of_le le_top
  have ht : ContDiffAt ℝ 3 T θ := (hq'.pow _).of_le le_top
  have es : iteratedDeriv 3 S θ=R41_powD3 (n+1) (P θ) (deriv P θ)
      (iteratedDeriv 2 P θ) (iteratedDeriv 3 P θ) :=
    (R41_iteratedDeriv_power_jets isOpen_Iio hp hx (n+1)).2.2
  have et : iteratedDeriv 3 T θ=R41_powD3 (n+1) (Q θ) (deriv Q θ)
      (iteratedDeriv 2 Q θ) (iteratedDeriv 3 Q θ) :=
    (R41_iteratedDeriv_power_jets isOpen_Iio hq hx (n+1)).2.2
  let L := (n:ℝ)+4
  let R := L*D*(1+L*U)^3*ρ^n
  have hL : 0≤L := by unfold L; positivity
  have hD : 0≤D := (norm_nonneg _).trans h0
  have hU' : 0≤U := (norm_nonneg _).trans hp₁
  have hR : 0≤R := by unfold R; positivity
  have hb : 1≤(1+L*U)^3 := one_le_pow₀ (by nlinarith only [mul_nonneg hL hU'])
  have hexp : ρ^n=Real.exp (-(n:ℝ)*u^2/4) := by
    unfold ρ
    rw [← Real.exp_nat_mul,show (n:ℝ)*(-u^2/4)=-(n:ℝ)*u^2/4 by ring]
  have hgoal : ‖iteratedDeriv k (S-T) θ‖ ≤ 15*R := by
    interval_cases k
    · rw [iteratedDeriv_zero]
      change ‖P θ^(n+4)-Q θ^(n+4)‖≤_
      have h := R41_tilt_power_difference_le hρ h0p h0q h0 (n+4)
      have hρ' : ρ^(n+4-1)≤ρ^n := pow_le_pow_of_le_one hρ hρ1 (by omega)
      have hc : ((n+4:ℕ):ℝ)=L := by unfold L; push_cast; ring
      rw [hc] at h
      refine h.trans ?_
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ' hL) hD
      have h2 : L*D*ρ^n ≤ R := by
        unfold R
        nlinarith only [mul_le_mul_of_nonneg_right hb (show 0≤L*D*ρ^n by positivity)]
      linarith only [h1,h2,hR]
    · rw [iteratedDeriv_one]
      have hP' := (hp'.differentiableAt (by simp)).hasDerivAt
      have hQ' := (hq'.differentiableAt (by simp)).hasDerivAt
      have h := R41_powerDifference_first_bound hP' hQ' hρ h0p h0q h0 hp₁ e1 (n+2)
      change ‖deriv (S-T) θ‖≤_ at h
      refine h.trans ?_
      have hρ' : ρ^(n+2)≤ρ^n := pow_le_pow_of_le_one hρ hρ1 (by omega)
      have hc : ((n+2:ℕ):ℝ)+2=L := by unfold L; push_cast; ring
      have hc' : ((n+2:ℕ):ℝ)+1≤L := by unfold L; push_cast; linarith
      rw [hc]
      have hA : (((n+2:ℕ):ℝ)+1)*D*U+ρ*D ≤ D*(1+L*U) := by
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hD) hU'
        have hh' := mul_le_mul_of_nonneg_right hρ1 hD
        nlinarith only [hh,hh']
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hρ' hL) hA
        (by positivity) (by positivity)
      have hpw : 1+L*U≤(1+L*U)^3 := by
        simpa only [pow_one] using pow_le_pow_right₀ (by nlinarith [mul_nonneg hL hU'])
          (show (1:ℕ)≤3 by decide)
      have h2 : L*ρ^n*(D*(1+L*U))≤R := by
        unfold R
        nlinarith only [mul_le_mul_of_nonneg_right hpw (show 0≤L*D*ρ^n by positivity)]
      linarith only [h1,h2,hR]
    · have e2 := (R41_iteratedDeriv_power_jets isOpen_Iio hp hx (n+1)).2.1
      have e2' := (R41_iteratedDeriv_power_jets isOpen_Iio hq hx (n+1)).2.1
      change iteratedDeriv 2 S θ = _ at e2
      change iteratedDeriv 2 T θ = _ at e2'
      rw [iteratedDeriv_sub (hs.of_le (by decide)) (ht.of_le (by decide)), e2,e2']
      have h := R41_powD2_difference_common_budget hρ hρ1 h0p h0q h0
        hp₁ hq₁ e1 hp₂ (hDif 2 (by decide)) (D:=D) le_rfl le_rfl n
      change _ ≤ _*L*D*(1+L*U)^3*ρ^n at h
      exact h.trans (by unfold R; nlinarith only [hR])
    · rw [iteratedDeriv_sub hs ht,es,et]
      convert hmain using 1
      unfold R L
      ring
  unfold R at hgoal
  rw [hexp] at hgoal
  convert hgoal using 1
  unfold L
  ring

#print axioms R41_actual_power_difference_all
#print axioms R41_actual_spectral_uniform_constant
#print axioms R41_actual_power_difference_third
end StrongMaximalEndpoint
