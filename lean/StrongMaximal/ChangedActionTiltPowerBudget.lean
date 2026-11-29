import StrongMaximal.ChangedActionTiltPowerHigher

namespace StrongMaximalEndpoint

theorem R41_jet_error_nonnegative {ρ δ U V : ℝ} (hρ : 0≤ρ)
    (hδ : 0≤δ) (hU : 0≤U) (hV : 0≤V) (m k : ℕ) :
    0≤R41_jet_error ρ δ U V m k := by
  unfold R41_jet_error
  positivity

/-- A jet monomial with m differentiated factors costs m factors of U,
not n factors. Normalization to (1+L*U)^j gives a common budget. -/
theorem R41_scaled_jet_error_le {ρ δ U V D L : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤1)
    (hδ : 0≤δ) (hU : 0≤U) (hV : 0≤V) (hD : 0≤D) (hδD : δ≤D) (hVD : V≤D)
    (hL : 0≤L) {m j n k : ℕ} (hm : 0 < m) (hmj : m≤j)
    (hk : n+1≤k) (hkL : (k:ℝ)≤L) :
    L^m*R41_jet_error ρ δ U V m k ≤
      ((m:ℝ)+1)*L*D*(1+L*U)^j*ρ^n := by
  have hpk : ρ^k≤ρ^n := pow_le_pow_of_le_one hρ hρ1 (by omega)
  have hpk' : ρ^(k-1)≤ρ^n := pow_le_pow_of_le_one hρ hρ1 (by omega)
  have hB : 0≤L*U := by positivity
  have hp (s : ℕ) (hs : s≤j) : (L*U)^s≤(1+L*U)^j :=
    (pow_le_pow_left₀ hB (by linarith) s).trans (pow_le_pow_right₀ (by linarith) hs)
  have heq : L^m*U^(m-1) = L*(L*U)^(m-1) := by
    rw [mul_pow]
    have hLp : L^m = L^(m-1)*L := by
      rw [← pow_succ, show m-1+1=m by omega]
    rw [hLp]
    ring
  have hs1 : L^m*(k:ℝ)*ρ^(k-1)*δ*U^m ≤ L*D*(1+L*U)^j*ρ^n := by
    calc
      _ = (k:ℝ)*δ*(L*U)^m*ρ^(k-1) := by rw [mul_pow]; ring
      _ ≤ _ := by
        apply mul_le_mul
        · exact mul_le_mul (mul_le_mul hkL hδD hδ hL) (hp m hmj) (by positivity) (by positivity)
        · exact hpk'
        · positivity
        · positivity
  have hs2 : L^m*ρ^k*(m:ℝ)*U^(m-1)*V ≤ (m:ℝ)*L*D*(1+L*U)^j*ρ^n := by
    calc
      _ = (m:ℝ)*(L^m*U^(m-1))*V*ρ^k := by ring
      _ = (m:ℝ)*L*V*(L*U)^(m-1)*ρ^k := by rw [heq]; ring
      _ ≤ _ := by
        apply mul_le_mul
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hVD (by positivity)) (hp _ (by omega))
            (by positivity) (by positivity)
        · exact hpk
        · positivity
        · positivity
  unfold R41_jet_error
  nlinarith only [hs1,hs2]

theorem R41_powD3_difference_common_budget {p q p₁ q₁ p₂ q₂ p₃ q₃ : ℂ}
    {ρ δ U V D : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤1) (hp : ‖p‖≤ρ) (hq : ‖q‖≤ρ)
    (he : ‖p-q‖≤δ) (hp₁ : ‖p₁‖≤U) (hq₁ : ‖q₁‖≤U) (h₁ : ‖p₁-q₁‖≤V)
    (hp₂ : ‖p₂‖≤U) (hq₂ : ‖q₂‖≤U) (h₂ : ‖p₂-q₂‖≤V)
    (hp₃ : ‖p₃‖≤U) (h₃ : ‖p₃-q₃‖≤V) (hδD : δ≤D) (hVD : V≤D) (n : ℕ) :
    let L := (n:ℝ)+4
    ‖R41_powD3 (n+1) p p₁ p₂ p₃ - R41_powD3 (n+1) q q₁ q₂ q₃‖ ≤
      15*L*D*(1+L*U)^3*ρ^n := by
  let L := (n:ℝ)+4
  let T := L*D*(1+L*U)^3*ρ^n
  have hδ : 0≤δ := (norm_nonneg _).trans he
  have hV : 0≤V := (norm_nonneg _).trans h₁
  have hU : 0≤U := (norm_nonneg _).trans hp₁
  have hD : 0≤D := hδ.trans hδD
  have hL : 0≤L := by unfold L; positivity
  have hB (m k : ℕ) (hm : 0 < m) (hm3 : m≤3) (hk : n+1≤k) (hk' : k≤n+4) :
      L^m*R41_jet_error ρ δ U V m k≤((m:ℝ)+1)*T := by
    have hkL : (k:ℝ)≤L := by unfold L; exact_mod_cast hk'
    have h := R41_scaled_jet_error_le hρ hρ1 hδ hU hV hD hδD hVD hL hm hm3 hk hkL
    unfold T
    convert h using 1
    ring
  have hb := R41_powD3_difference_bound hρ hp hq he hp₁ hq₁ h₁ hp₂ hq₂ h₂ hp₃ h₃ (n+1)
  let B := R41_jet_error ρ δ U V
  have hplus : ((n+1:ℕ):ℝ)+3=L := by unfold L; push_cast; ring
  have hL1 : ((n+1:ℕ):ℝ)+2≤L := by unfold L; push_cast; linarith
  have hL2 : ((n+1:ℕ):ℝ)+1≤L := by unfold L; push_cast; linarith
  rw [hplus] at hb
  have h1 : L*(((n+1:ℕ):ℝ)+2)*(((n+1:ℕ):ℝ)+1)*B 3 (n+1) ≤ 4*T := by
    calc
      _ ≤ L^3*B 3 (n+1) := by
        rw [pow_succ,pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hL1 hL) hL2 (by positivity) (by positivity))
          (R41_jet_error_nonnegative hρ hδ hU hV _ _)
      _ ≤ _ := by
        have hh := hB 3 (n+1) (by decide) (by decide) (by omega) (by omega)
        norm_num at hh
        exact hh
  have h2 : 3*L*(((n+1:ℕ):ℝ)+2)*B 2 (n+1+1) ≤ 9*T := by
    have hx : L*(((n+1:ℕ):ℝ)+2)*B 2 (n+1+1) ≤ L^2*B 2 (n+1+1) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 hL)
        (R41_jet_error_nonnegative hρ hδ hU hV _ _)
    have hh := hB 2 (n+1+1) (by decide) (by decide) (by omega) (by omega)
    change L^2*B 2 (n+1+1) ≤ _ at hh
    norm_num at hh
    nlinarith only [hx,hh]
  have h3 : L*B 1 (n+1+2) ≤ 2*T := by
    have hh := hB 1 (n+1+2) (by decide) (by decide) (by omega) (by omega)
    norm_num at hh
    exact hh
  change _ ≤ 15*L*D*(1+L*U)^3*ρ^n
  have h := hb.trans (add_le_add (add_le_add h1 h2) h3)
  unfold T at h
  convert h using 1
  ring

theorem R41_powD2_difference_common_budget {p q p₁ q₁ p₂ q₂ : ℂ}
    {ρ δ U V D : ℝ} (hρ : 0≤ρ) (hρ1 : ρ≤1) (hp : ‖p‖≤ρ) (hq : ‖q‖≤ρ)
    (he : ‖p-q‖≤δ) (hp₁ : ‖p₁‖≤U) (hq₁ : ‖q₁‖≤U) (h₁ : ‖p₁-q₁‖≤V)
    (hp₂ : ‖p₂‖≤U) (h₂ : ‖p₂-q₂‖≤V) (hδD : δ≤D) (hVD : V≤D) (n : ℕ) :
    let L := (n:ℝ)+4
    ‖R41_powD2 (n+1) p p₁ p₂ - R41_powD2 (n+1) q q₁ q₂‖ ≤
      5*L*D*(1+L*U)^3*ρ^n := by
  let L := (n:ℝ)+4
  let T := L*D*(1+L*U)^3*ρ^n
  have hδ : 0≤δ := (norm_nonneg _).trans he
  have hV : 0≤V := (norm_nonneg _).trans h₁
  have hU : 0≤U := (norm_nonneg _).trans hp₁
  have hD : 0≤D := hδ.trans hδD
  have hL : 0≤L := by unfold L; positivity
  have hB (m k : ℕ) (hm : 0 < m) (hm3 : m≤3) (hk : n+1≤k) (hk' : k≤n+4) :
      L^m*R41_jet_error ρ δ U V m k≤((m:ℝ)+1)*T := by
    have hkL : (k:ℝ)≤L := by unfold L; exact_mod_cast hk'
    have h := R41_scaled_jet_error_le hρ hρ1 hδ hU hV hD hδD hVD hL hm hm3 hk hkL
    unfold T
    convert h using 1
    ring
  have hb := R41_powD2_difference_bound hρ hp hq he hp₁ hq₁ h₁ hp₂ h₂ (n+1)
  let B := R41_jet_error ρ δ U V
  have hplus : ((n+1:ℕ):ℝ)+3=L := by unfold L; push_cast; ring
  have hL1 : ((n+1:ℕ):ℝ)+2≤L := by unfold L; push_cast; linarith
  rw [hplus] at hb
  have h1 : L*(((n+1:ℕ):ℝ)+2)*B 2 (n+1+1) ≤ 3*T := by
    calc
      _ ≤ L^2*B 2 (n+1+1) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 hL)
          (R41_jet_error_nonnegative hρ hδ hU hV _ _)
      _ ≤ _ := by
        have hh := hB 2 (n+1+1) (by decide) (by decide) (by omega) (by omega)
        norm_num at hh
        exact hh
  have h2 : L*B 1 (n+1+2) ≤ 2*T := by
    have hh := hB 1 (n+1+2) (by decide) (by decide) (by omega) (by omega)
    norm_num at hh
    exact hh
  change _ ≤ 5*L*D*(1+L*U)^3*ρ^n
  have h := hb.trans (add_le_add h1 h2)
  unfold T at h
  convert h using 1
  ring

#print axioms R41_powD2_difference_common_budget
#print axioms R41_scaled_jet_error_le
#print axioms R41_powD3_difference_common_budget
end StrongMaximalEndpoint
