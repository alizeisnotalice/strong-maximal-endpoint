import StrongMaximal.ChangedActionTiltPowerActual

namespace StrongMaximalEndpoint
open Set
open scoped ContDiff

theorem R41_direct_jet_term {p c x : ℂ} {ρ L U D : ℝ} {n k m : ℕ}
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (hp : ‖p‖≤ρ) (hL : 0≤L) (hU : 0≤U) (hD : 0≤D)
    (hc : ‖c‖≤D*L^m) (hx : ‖x‖≤U^m) (hk : n≤k) (hm : m≤3) :
    ‖c*(p^k*x)‖ ≤ D*(1+L*U)^3*ρ^n := by
  have hpk := (pow_le_pow_left₀ (norm_nonneg _) hp k).trans (pow_le_pow_of_le_one hρ hρ1 hk)
  have h0 : 0≤L*U := by positivity
  have h1 : 1≤1+L*U := by linarith
  have hpol := (pow_le_pow_left₀ h0 (show L*U≤1+L*U by linarith) m).trans
    (pow_le_pow_right₀ h1 hm)
  calc
    _ = ‖c‖*‖p‖^k*‖x‖ := by rw [norm_mul,norm_mul,norm_pow]; ring
    _ ≤ D*L^m*ρ^n*U^m := by
      exact mul_le_mul (mul_le_mul hc hpk (by positivity) (by positivity)) hx
        (by positivity) (by positivity)
    _ = D*(L*U)^m*ρ^n := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpol hD) (by positivity)

theorem R41_normalized_powerJet_direct {p p₁ p₂ p₃ : ℂ} {ρ U : ℝ}
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (hp : ‖p‖≤ρ)
    (hp₁ : ‖p₁‖≤U) (hp₂ : ‖p₂‖≤U) (hp₃ : ‖p₃‖≤U) (n : ℕ) :
    let L := (n:ℝ)+4
    let B := (1+L*U)^3*ρ^n
    ‖p^(n+4)‖≤B ∧ ‖R41_powD1 (n+1) p p₁‖≤B ∧
      ‖R41_powD2 (n+1) p p₁ p₂‖≤2*B ∧ ‖R41_powD3 (n+1) p p₁ p₂ p₃‖≤5*B := by
  let L := (n:ℝ)+4
  let B := (1+L*U)^3*ρ^n
  let c₁ : ℂ := ((n+1:ℕ):ℂ)+3
  let c₂ : ℂ := ((n+1:ℕ):ℂ)+2
  let c₃ : ℂ := ((n+1:ℕ):ℂ)+1
  have hL : 0≤L := by unfold L; positivity
  have hU : 0≤U := (norm_nonneg _).trans hp₁
  have hC₁ : ‖c₁‖=L := by
    unfold c₁ L
    have h := R41_norm_complex_nat_add (n+1) 3
    push_cast at h ⊢
    rw [h]
    ring
  have hC₂ : ‖c₂‖≤L := by
    unfold c₂ L
    have h := R41_norm_complex_nat_add (n+1) 2
    push_cast at h ⊢
    rw [h]
    linarith
  have hC₃ : ‖c₃‖≤L := by
    unfold c₃ L
    have h := R41_norm_complex_nat_add (n+1) 1
    push_cast at h ⊢
    rw [h]
    linarith
  have h1 (x : ℂ) (hx : ‖x‖≤U) : ‖c₁*(p^(n+1+2)*x)‖≤B := by
    have hc : ‖c₁‖≤(1:ℝ)*L^1 := by simp [hC₁]
    simpa [B] using R41_direct_jet_term hρ hρ1 hp hL hU zero_le_one
      hc (by simpa using hx) (by omega : n≤n+1+2) (by decide : (1:ℕ)≤3)
  have h21 : ‖c₁*c₂‖≤L^2 := by
    rw [norm_mul,hC₁,pow_two]
    exact mul_le_mul_of_nonneg_left hC₂ hL
  have h31 : ‖c₁*c₂*c₃‖≤L^3 := by
    rw [norm_mul,pow_succ]
    exact mul_le_mul h21 hC₃ (norm_nonneg _) (by positivity)
  have h22 : ‖p₁^2‖≤U^2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hp₁ _
  have h23 : ‖p₁*p₂‖≤U^2 := by
    rw [norm_mul,pow_two]
    exact mul_le_mul hp₁ hp₂ (norm_nonneg _) hU
  have h32 : ‖p₁^3‖≤U^3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hp₁ _
  have h2 : ‖(c₁*c₂)*(p^(n+1+1)*p₁^2)‖≤B := by
    simpa [B] using R41_direct_jet_term hρ hρ1 hp hL hU zero_le_one
      (show ‖c₁*c₂‖≤1*L^2 by simpa only [one_mul] using h21) h22 (by omega : n≤n+1+1) (by decide : (2:ℕ)≤3)
  have h3 : ‖(c₁*c₂*c₃)*(p^(n+1)*p₁^3)‖≤B := by
    simpa [B] using R41_direct_jet_term hρ hρ1 hp hL hU zero_le_one
      (show ‖c₁*c₂*c₃‖≤1*L^3 by simpa only [one_mul] using h31) h32 (by omega : n≤n+1) (by decide : (3:ℕ)≤3)
  have hm : ‖(3*c₁*c₂)*(p^(n+1+1)*(p₁*p₂))‖≤3*B := by
    have hc : ‖3*c₁*c₂‖≤(3:ℝ)*L^2 := by
      rw [show 3*c₁*c₂=(3:ℂ)*(c₁*c₂) by ring,norm_mul]
      have hh : ‖(3:ℂ)‖=3 := by norm_num
      rw [hh]
      exact mul_le_mul_of_nonneg_left h21 (by norm_num)
    have hh := R41_direct_jet_term hρ hρ1 hp hL hU (by norm_num : 0≤(3:ℝ)) hc h23
      (by omega : n≤n+1+1) (by decide : (2:ℕ)≤3)
    convert hh using 1
    unfold B
    ring
  change ‖p^(n+4)‖≤B ∧ ‖R41_powD1 (n+1) p p₁‖≤B ∧
    ‖R41_powD2 (n+1) p p₁ p₂‖≤2*B ∧ ‖R41_powD3 (n+1) p p₁ p₂ p₃‖≤5*B
  refine ⟨?_,?_,?_,?_⟩
  · rw [norm_pow]
    have hb := (pow_le_pow_left₀ (norm_nonneg _) hp (n+4)).trans
      (pow_le_pow_of_le_one hρ hρ1 (by omega : n≤n+4))
    have hc : 1≤(1+L*U)^3 := one_le_pow₀ (by nlinarith only [mul_nonneg hL hU])
    have hd : ρ^n≤B := by unfold B; exact le_mul_of_one_le_left (by positivity) hc
    exact hb.trans hd
  · unfold R41_powD1
    convert h1 p₁ hp₁ using 1
    unfold c₁
    ring
  · have he : R41_powD2 (n+1) p p₁ p₂=
        (c₁*c₂)*(p^(n+1+1)*p₁^2)+c₁*(p^(n+1+2)*p₂) := by unfold R41_powD2 c₁ c₂; ring
    rw [he]
    have hh := (norm_add_le _ _).trans (add_le_add h2 (h1 p₂ hp₂))
    linarith only [hh]
  · have he : R41_powD3 (n+1) p p₁ p₂ p₃=
        (c₁*c₂*c₃)*(p^(n+1)*p₁^3)+(3*c₁*c₂)*(p^(n+1+1)*(p₁*p₂))+
        c₁*(p^(n+1+2)*p₃) := by unfold R41_powD3 c₁ c₂ c₃; ring
    rw [he]
    have ht : ‖(c₁*c₂*c₃)*(p^(n+1)*p₁^3)+(3*c₁*c₂)*(p^(n+1+1)*(p₁*p₂))‖ ≤ B+3*B :=
      (norm_add_le _ _).trans (add_le_add h3 hm)
    have hh := (norm_add_le _ _).trans (add_le_add ht (h1 p₃ hp₃))
    linarith only [hh]

theorem R41_actual_power_direct_all :
    ∃ M : ℝ, 1≤M ∧ ∀ (a θ u : ℝ) (n j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → |u|≤1 → j≤3 →
      ‖iteratedDeriv j (fun η => (R41_trueCenteredFactor a η u)^(n+4)) θ‖ ≤
        5*(1+((n:ℝ)+4)*(M*|u|^2))^3*Real.exp (-(n:ℝ)*u^2/4) := by
  obtain ⟨M,hM,hU⟩ := R41_actual_spectral_uniform_constant
  refine ⟨M,hM,?_⟩
  intro a θ u n j ha hθ0 hθ1 hu hj
  let P := fun x => R41_trueCenteredFactor a x u
  let S := fun x => P x^(n+4)
  let ρ := Real.exp (-u^2/4)
  let U := M*|u|^2
  let B := (1+((n:ℝ)+4)*U)^3*ρ^n
  have hθ : θ<1 := hθ1.trans_lt (by norm_num)
  have hp : ContDiffOn ℝ ⊤ P (Iio 1) :=
    R41_eta_slice_smooth R41_trueCenteredFactor_joint_smooth a u
  have hx : θ∈Iio (1:ℝ) := hθ
  have hρ : 0≤ρ := Real.exp_nonneg _
  have hρ1 : ρ≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have h0p : ‖P θ‖≤ρ := R41_trueCenteredFactor_gaussian_damping a θ u hθ0 hθ hu
  obtain ⟨_,hJ⟩ := hU a θ u ha hθ0 hθ1 hu
  have hp₁ := (hJ 1 (by decide) (by decide)).1
  simp only [iteratedDeriv_one] at hp₁
  have hp₂ := (hJ 2 (by decide) (by decide)).1
  have hp₃ := (hJ 3 (by decide) (by decide)).1
  obtain ⟨b0,b1,b2,b3⟩ := R41_normalized_powerJet_direct hρ hρ1 h0p hp₁ hp₂ hp₃ n
  obtain ⟨e1,e2,e3⟩ := R41_iteratedDeriv_power_jets isOpen_Iio hp hx (n+1)
  have hB : 0≤B := by unfold B U; positivity
  have hmain : ‖iteratedDeriv j S θ‖≤5*B := by
    interval_cases j
    · rw [iteratedDeriv_zero]
      exact b0.trans (by linarith)
    · rw [iteratedDeriv_one]
      change deriv S θ = _ at e1
      rw [e1]
      exact b1.trans (by linarith)
    · change iteratedDeriv 2 S θ = _ at e2
      rw [e2]
      exact b2.trans (by linarith)
    · change iteratedDeriv 3 S θ = _ at e3
      rw [e3]
      exact b3
  unfold B ρ at hmain
  rw [← Real.exp_nat_mul,show (n:ℝ)*(-u^2/4)=-(n:ℝ)*u^2/4 by ring] at hmain
  convert hmain using 1 <;> ring

#print axioms R41_actual_power_direct_all
#print axioms R41_normalized_powerJet_direct
end StrongMaximalEndpoint
