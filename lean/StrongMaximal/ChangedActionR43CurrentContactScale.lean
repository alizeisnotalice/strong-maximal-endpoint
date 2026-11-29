import StrongMaximal.ChangedActionR43SourcePhaseLower
import StrongMaximal.ChangedActionR43ActualWindowGeometry

namespace StrongMaximalEndpoint

set_option maxHeartbeats 10900000 in
/-- The current active contact branch supplies its own lower cube-root
scale. At large time the harmonic/source part is too small to create
contact by itself. -/
theorem R43_current_contact_forces_scale (P₀ D S U : ℝ)
    (hP₀ : 0 ≤ P₀) (hD : 0 ≤ D) (hS : 0 ≤ S) (hU : 0 ≤ U) :
    ∃ l C : ℝ, 0<l ∧ 0 ≤ C ∧ ∀ (a μ q ℓ α : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0<N → 0 ≤ a → μ=1+Real.exp (-μ) → 0<q → q ≤ 1/12 →
      |(1+q)*a| ≤ 3 → 2*(1+q) ≤ (N:ℝ)*q →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let w := T^((1:ℝ)/24)
      let y := saddleMean a (-q)
      let R := ((t+1:ℕ):ℝ)*y
      let f := R41_referenceDensity a (t+1) R
      let P := α*(actionP a/8)
      let Q := R41_poissonPotential a ℓ α s (t+1) R/R43_trueDeficit a N (t+1) R
      0<f → 0 ≤ P → P ≤ P₀ → s (t+1) ≤ S → |y-ℓ| ≤ D*q →
      R43_earlyMillsConst/(((t+1:ℕ):ℝ)*q^2) ≤ 1/2 → 1/2 ≤ Q →
      w^8*q ≤ U → C/w^7 ≤ 1/32 → l^3 ≤ T*q^3 := by
  obtain ⟨C₀,hC₀,HC⟩ := R43_actual_contact_cube_scale
  let L := 1/(64*(P₀*D^2+1))
  let l := L^((1:ℝ)/3)
  let C := U*(25*P₀*C₀+S)
  have hL : 0<L := by unfold L; positivity
  have hl : 0<l := Real.rpow_pos_of_pos hL _
  have hl₃ : l^3=L := by
    unfold l
    rw [← Real.rpow_natCast,← Real.rpow_mul hL.le,show (1:ℝ)/3*(3:ℕ)=1 by norm_num,Real.rpow_one]
  refine ⟨l,C,hl,by unfold C; positivity,?_⟩
  intro a μ q ℓ α N n s hN ha hμ hq hq' hscaled hGate hCut hSkew hErr
    t T w y R f P Q hf hP hP' hs hPhase hM hQ hUpper hSmall
  have hT : 1 ≤ T := by unfold T t; exact_mod_cast (show 1 ≤ n+16 by omega)
  have hT₀ : 0<T := by linarith only [hT]
  have hw : 1 ≤ w := Real.one_le_rpow hT (by norm_num)
  have hw₀ : 0<w := by linarith only [hw]
  let T' := ((t+1:ℕ):ℝ)
  have eT : T'=T+1 := by unfold T' T; push_cast; rfl
  have hT' : T ≤ T' := by rw [eT]; linarith
  have hT₂ : T' ≤ 2*T := by rw [eT]; linarith only [hT]
  have hLog : Real.log T' ≤ 25*w := by
    have h := Real.log_le_rpow_div hT₀.le (show (0:ℝ)<1/24 by norm_num)
    change Real.log T≤w/(1/24) at h
    have hlog := Real.log_le_log (show 0<T' from hT₀.trans_le hT') hT₂
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hT₀.ne'] at hlog
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [h,hlog,h2,hw]
  have hLog₀ : 0 ≤ Real.log T' := Real.log_nonneg (hT.trans hT')
  have hqBd : q ≤ U/w^8 := (le_div_iff₀ (show 0<w^8 by positivity)).2 (by rw [mul_comm]; exact hUpper)
  have hJ : q*(P*C₀*Real.log T'+s (t+1)) ≤ 1/32 := by
    have H₁ := mul_le_mul hP' hLog hLog₀ hP₀
    have H₂ := mul_le_mul_of_nonneg_right H₁ hC₀
    have H₃ := mul_le_mul_of_nonneg_left hw hS
    have hH : P*C₀*Real.log T'+s (t+1) ≤ (25*P₀*C₀+S)*w := by nlinarith only [H₂,H₃,hs]
    refine (mul_le_mul_of_nonneg_left hH hq.le).trans ?_
    have H := mul_le_mul_of_nonneg_right hqBd (show 0 ≤ (25*P₀*C₀+S)*w by positivity)
    have e : (U/w^8)*((25*P₀*C₀+S)*w)=C/w^7 := by
      unfold C
      field_simp [hw₀.ne'] <;> ring
    rw [e] at H
    exact H.trans hSmall
  have et : n+1+16=t+1 := by unfold t; omega
  have hCut' : (16:ℝ)^6 ≤ ((n+1+16:ℕ):ℝ) := by rw [et]; exact hCut.trans hT'
  have hSkew' : (43:ℝ)^2 ≤ ((n+1+16:ℕ):ℝ) := by rw [et]; exact hSkew.trans hT'
  have hErr' : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+1+16:ℕ):ℝ) := by
    rw [et]
    exact hErr.trans (mul_le_mul_of_nonneg_left hT' (by positivity [halfNormalFloor_pos,Real.pi_pos]))
  have Qeq : (R41_poissonPotential a ℓ α s (t+1) R/f)/
       (R43_trueDeficit a N (t+1) R/f)=Q := by
    unfold Q
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    calc
      _ = (R41_poissonPotential a ℓ α s (t+1) R*(R43_trueDeficit a N (t+1) R)⁻¹)*(f⁻¹*f) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hf.ne',mul_one]
  have hist := HC a μ q ℓ α D N (n+1) s hN (by omega) ha hμ hq hq' hscaled hGate hCut' hSkew' hErr'
  simp only [et] at hist
  have hContact : 1/(32*(P*D^2+1)) ≤ T'*q^3 := hist hP hD hPhase hM (by rwa [Qeq]) hJ
  have H := mul_le_mul_of_nonneg_right hT₂ (by positivity : 0≤q^3)
  have H' : 1/(32*(P₀*D^2+1)) ≤ T'*q^3 := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_).trans hContact
    have H := mul_le_mul_of_nonneg_right hP' (sq_nonneg D)
    nlinarith only [H]
  rw [hl₃]
  unfold L
  have ee : 1/(64*(P₀*D^2+1))=(1/2)*(1/(32*(P₀*D^2+1))) := by field_simp [show 0 < P₀*D^2+1 by positivity] <;> ring
  rw [ee]
  linarith only [H,H']

#print axioms R43_current_contact_forces_scale
end StrongMaximalEndpoint
