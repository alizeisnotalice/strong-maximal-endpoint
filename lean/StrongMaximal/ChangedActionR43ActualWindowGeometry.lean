import StrongMaximal.ChangedActionR43PhysicalPointGlue
import StrongMaximal.ChangedActionR43PredecessorContactTransport

namespace StrongMaximalEndpoint

private theorem R43_large_power_budget_down (w B : ℝ) (hw : 1 ≤ w) (hB : 0 ≤ B)
    (k j : ℕ) (hkj : k ≤ j) : B/w^j ≤ B/w^k :=
  div_le_div_of_nonneg_left hB (by positivity : 0<w^k) (pow_le_pow_right₀ hw hkj)

set_option maxHeartbeats 15000000 in
/-- Actual predecessor geometry uniformly over the short window. The
relative errors are bounded by ε=B/w³ after all constants are fixed. -/
theorem R43_actual_predecessor_window_geometry (K D U S P₀ : ℝ)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hU : 0 ≤ U) (hS : 0 ≤ S) (hP₀ : 0 ≤ P₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a μ q x ℓ α : ℝ) (N n : ℕ) (s : ℕ→ℝ),
      0<N → 0<n → 0 ≤ a → μ=1+Real.exp (-μ) → 0<q → q ≤ 1/48 →
      |(1+(3/2)*q)*a| ≤ 3 → 2*(1+(3/2)*q) ≤ (N:ℝ)*(q/2) →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      let t := n+16
      let T := (t:ℝ)
      let w := T^((1:ℝ)/24)
      let y := saddleMean a (-q)
      let r := T*y+x
      let R := ((t+1:ℕ):ℝ)*y
      let f := R41_referenceDensity a (t+1) R
      let f' := R41_referenceDensity a t r
      let P := α*(actionP a/8)
      let Q := R41_poissonPotential a ℓ α s (t+1) R/R43_trueDeficit a N (t+1) R
      let Q' := R41_poissonPotential a ℓ α s t r/R43_trueDeficit a N t r
      let k := T*tiltedVariance a (-q)*q^2
      let e := B/w^3
      0 ≤ P → P ≤ P₀ → 0 ≤ s t → 0 ≤ Q → Q ≤ 1 →
      R43_earlyMillsConst/(((t+1:ℕ):ℝ)*q^2) ≤ 1/2 →
      e ≤ 1/8 → 4*K ≤ w^11 → w^12 ≤ T*q → w^8*q ≤ U →
      |x| ≤ K*w → |y-ℓ| ≤ D*q → |s t-s (t+1)| ≤ S/w^3 →
      0<f ∧ 0<f' ∧ 0 ≤ Q' ∧ |Q'-Q| ≤ e ∧ |f'/f-1| ≤ e ∧
      ∃ q' : ℝ, q/2 ≤ q' ∧ q' ≤ (3/2)*q ∧ r=T*saddleMean a (-q') ∧
        |q'/q-1| ≤ e ∧ |(T*tiltedVariance a (-q')*q'^2)/k-1| ≤ e ∧
        |saddleMean a (-q')-ℓ| ≤ (2*D+1)*q' ∧
        ((1/2:ℝ) ≤ Q → |Q'-Q| ≤ e*(Q/k) ∧
          -(e*(Q'/(T*tiltedVariance a (-q')*q'^2))) ≤ 1-Q') := by
  obtain ⟨B₀,hB₀,HQ⟩ := R43_actual_short_window_predecessor_quotient K D U S P₀ hK hD hU hS hP₀
  obtain ⟨C,hC,HF⟩ := R43_actual_adjacent_reference_density_ratio
  let Bf := Real.exp 1*(C*(K+11+(K^2+10)/2)+U*(K+10))
  let B := Bf+U*(K+10)+5*(2*K+215*U)+B₀+20*U^2*B₀+90*U^2*B₀
  have hfB : 0 ≤ Bf := by unfold Bf; positivity
  have hU₁ : 0 ≤ U*(K+10) := by positivity
  have hU₂ : 0 ≤ 5*(2*K+215*U) := by positivity
  have hU₃ : 0 ≤ 20*U^2*B₀ := by positivity
  have hU₄ : 0 ≤ 90*U^2*B₀ := by positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro a μ q x ℓ α N n s hN hn ha hμ hq hq₀ hsc hg hCut hSkew hErr
    t T w y r R f f' P Q Q' k e hP hP' hs hQ₀ hQ₁ hM he hW₀ hLow hUp hx hPhase hΔ
  have hT : 1 ≤ T := by unfold T t; exact_mod_cast (show 1 ≤ n+16 by omega)
  have hT₀ : 0<T := by linarith only [hT]
  have hw : 1 ≤ w := Real.one_le_rpow hT (by norm_num)
  have hw₀ : 0<w := by linarith only [hw]
  have hwT : w^24=T := by
    unfold w
    rw [← Real.rpow_natCast,← Real.rpow_mul hT₀.le,
      show (1:ℝ)/24*(24:ℕ)=1 by norm_num, Real.rpow_one]
  have hq₁ : q ≤ 1/12 := hq₀.trans (by norm_num)
  have ha' : a ≤ 3 := by
    have h := (abs_le.mp hsc).2
    nlinarith only [h,mul_nonneg hq.le ha]
  have hsc₁ : |(1+q)*a| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have H := mul_le_mul_of_nonneg_right (show 1+q ≤ 1+(3/2)*q by linarith only [hq]) ha
    exact H.trans (le_abs_self _ |>.trans hsc)
  have hNg : 0 ≤ (N:ℝ) := by positivity
  have hg₁ : 2*(1+q) ≤ (N:ℝ)*q := by nlinarith only [hg,hq,mul_nonneg hNg hq.le]
  have hsmall (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ B) {j : ℕ} (hj : 3 ≤ j) :
      v/w^j ≤ e :=
    (R43_large_power_budget_down w v hw hv 3 j hj).trans (div_le_div_of_nonneg_right hv' (by positivity))
  have hB₀' : B₀ ≤ B := by unfold B; linarith only [hfB,hU₁,hU₂,hU₃,hU₄]
  have Hq : B₀/w^11 ≤ e := hsmall B₀ hB₀ hB₀' (by decide)
  have hQabs : |Q| ≤ 1 := by rwa [abs_of_nonneg hQ₀]
  obtain ⟨hA,hQdiff,hContact⟩ := HQ a μ q x ℓ α N n s hN hn ha hμ hq hq₁ hsc₁ hg₁
    hCut hSkew hErr hP hP' hQabs hM (Hq.trans (he.trans (by norm_num))) hLow hUp hx hPhase hΔ
  have hα : 0 ≤ α := by
    by_contra he
    exact (not_lt_of_ge hP) (mul_neg_of_neg_of_pos (lt_of_not_ge he) (by positivity [actionP_pos a]))
  have hQ' : 0 ≤ Q' := by
    apply div_nonneg _ hA.le
    unfold R41_poissonPotential
    exact add_nonneg (mul_nonneg hα (R41_poisson_bounds ha ℓ t r).1)
      (mul_nonneg hs (R41_referenceDensity_bounds ha t r).1)
  have ⟨hWt,hWf⟩ := R43_window_density_budget_numeric T w q x C K U
    hw hwT hq.le hC hK hU hx hUp
  have hWQ : U*(K+10)/w^7 ≤ e := hsmall _ (by positivity) (by unfold B; linarith only [hfB,hB₀,hU₁,hU₂,hU₃,hU₄]) (by decide)
  obtain ⟨hf,hfd⟩ := HF a μ q x N n ha hμ hN hq hq₁ hsc₁ hCut hSkew hErr
    (hWt.trans (hWQ.trans (he.trans (by norm_num))))
  have hfd' : |f'/f-1| ≤ e := by
    have h := mul_le_mul_of_nonneg_left hWf (Real.exp_nonneg 1)
    have hv : Bf/w^7 ≤ e := hsmall Bf hfB (by unfold B; linarith only [hfB,hB₀,hU₁,hU₂,hU₃,hU₄]) (by decide)
    refine hfd.trans (h.trans ?_)
    exact (show Real.exp 1*((C*(K+11+(K^2+10)/2)+U*(K+10))/w^7)=Bf/w^7 by unfold Bf; ring).le.trans hv
  have hf' : 0<f' := by
    have H := (abs_le.mp hfd').1
    have hp : 0 < f'/f := by linarith only [H,he]
    simpa only [zero_mul] using (lt_div_iff₀ hf).1 hp
  have hX₄ : 4* |x| ≤ T*q := by
    have h₁ := mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ 4 by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right hW₀ hw₀.le
    have ee : w^11*w=w^12 := by ring
    rw [ee] at h₂
    exact h₁.trans ((show 4*(K*w)=4*K*w by ring).le.trans (h₂.trans hLow))
  obtain ⟨q',hqL,hqU,hqd,hr⟩ := R43_short_step_predecessor_signed_saddle a q x T hT₀ hq hq₀ hX₄
  have hp : 0<q' := (by positivity : 0<q/2).trans_le hqL
  have hp' : q' ≤ 1/12 := by linarith only [hqU,hq₀]
  have hsc' : |(1+q')*a| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hqU]) ha).trans ((le_abs_self _).trans hsc)
  let η := (2*K+215*U)/w^7
  have hη : 0 ≤ η := by unfold η; positivity
  have hη' : 5*η ≤ e := by
    have H := hsmall (5*(2*K+215*U)) (by positivity) (by unfold B; linarith only [hfB,hB₀,hU₁,hU₂,hU₃,hU₄]) (by decide : 3≤7)
    exact (show 5*η=5*(2*K+215*U)/w^7 by unfold η; ring).le.trans H
  have hTilt : |q'/q-1| ≤ η := by
    have H := R43_window_relative_tilt_numeric T w q q' x K hw hwT hq hK hx hLow hqd
    exact H.trans ((R43_large_power_budget_down w (2*K) hw (by positivity) 7 11 (by decide)).trans
      (div_le_div_of_nonneg_right (by linarith only [hU]) (by positivity)))
  have hqUp : q ≤ U/w^8 := (le_div_iff₀ (by positivity : 0<w^8)).2 (by rw [mul_comm]; exact hUp)
  have hVar : |tiltedVariance a (-q')/tiltedVariance a (-q)-1| ≤ η := by
    have H := R43_window_relative_variance a q q' (by simpa only [abs_of_nonneg ha] using ha') hq.le hq₁ hp.le hp' hqU
    have h := mul_le_mul_of_nonneg_left hqUp (show (0:ℝ) ≤ 215 by norm_num)
    refine H.trans (h.trans ?_)
    have ee : 215*(U/w^8)=215*U/w^8 := by ring
    rw [ee]
    exact (R43_large_power_budget_down w (215*U) hw (by positivity) 7 8 (by decide)).trans
      (div_le_div_of_nonneg_right (by linarith only [hK]) (by positivity))
  have hν : 0<tiltedVariance a (-q) := tiltedVariance_pos a _ (by linarith only [hq])
  have hν' : 0<tiltedVariance a (-q') := tiltedVariance_pos a _ (by linarith only [hp])
  have hKr : |(T*tiltedVariance a (-q')*q'^2)/k-1| ≤ e := by
    have H := R43_window_K_ratio_numeric (tiltedVariance a (-q')/tiltedVariance a (-q))
      (q'/q) η hη (by linarith only [hη',he,hη]) hVar hTilt
    refine ?_ 
    have ee : (T*tiltedVariance a (-q')*q'^2)/k=
        (tiltedVariance a (-q')/tiltedVariance a (-q))*(q'/q)^2 := by
      unfold k
      field_simp [hT₀.ne',hν.ne',hq.ne'] <;> ring
    rw [ee]
    exact H.trans hη'
  have hPh' : |saddleMean a (-q')-ℓ| ≤ (2*D+1)*q' := by
    have eP : saddleMean a (-q')-ℓ=(y-ℓ)+x/T := by
      have H : T*y+x=T*saddleMean a (-q') := hr
      field_simp [hT₀.ne']
      linear_combination -H
    rw [eP]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hT₀]
    have hx₀ : |x|/T ≤ q/4 := (div_le_iff₀ hT₀).2 (by nlinarith only [hX₄])
    have H := mul_le_mul_of_nonneg_left hqL (show 0 ≤ 2*D+1 by positivity)
    nlinarith only [hPhase,hx₀,H,hq]
  refine ⟨hf,hf',hQ',hQdiff.trans Hq,hfd',q',hqL,hqU,hr,
    hTilt.trans (by linarith only [hη,hη']),hKr,hPh',?_⟩
  intro hQC
  have hV := R43_negative_saddle_variance_ceiling a q hq.le hsc₁
  have hV' := R43_negative_saddle_variance_ceiling a q' hp.le hsc'
  obtain ⟨HH,_⟩ := hContact _ hν hV hQC
  have hM₁ : 20*U^2*B₀/w^3 ≤ e := hsmall _ (by positivity) (by unfold B; linarith only [hfB,hB₀,hU₁,hU₂,hU₃,hU₄]) (by decide)
  have hM₂ : 90*U^2*B₀/w^3 ≤ e := hsmall _ (by positivity) (by unfold B; linarith only [hfB,hB₀,hU₁,hU₂,hU₃,hU₄]) (by decide)
  have H := R43_predecessor_own_tilt_contact_sign w T q q' (tiltedVariance a (-q')) Q Q' B₀ U
    hw hwT hp hqU hUp hν' hV' hB₀ hU hQC hQ₁ (Hq.trans (he.trans (by norm_num))) hQdiff
  exact ⟨HH.trans (mul_le_mul_of_nonneg_right hM₁ (by positivity)),
    (neg_le_neg (mul_le_mul_of_nonneg_right hM₂ (by positivity))).trans H.2.2⟩

#print axioms R43_actual_predecessor_window_geometry
end StrongMaximalEndpoint
