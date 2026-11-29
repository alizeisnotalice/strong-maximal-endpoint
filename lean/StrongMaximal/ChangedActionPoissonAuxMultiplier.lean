import StrongMaximal.ChangedActionPoissonAuxRatio
import StrongMaximal.ChangedActionTiltOuterUniform

namespace StrongMaximalEndpoint
open Set Filter Complex
open scoped Topology ContDiff

theorem R41_expPole_den_pos_real (u θ : ℝ) (hθ : θ < 1) :
    1-θ ≤ ‖R41_outerDen u θ‖ := by
  have e : (R41_outerDen u θ).re = 1-θ := by simp [R41_outerDen,Complex.mul_re]
  rw [← e]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

theorem R41_expPole_contDiffAt_all (u θ : ℝ) (hθ : θ < 1) :
    ContDiffAt ℝ ⊤ (R41_expPole u) θ := by
  by_cases hu : u = 0
  · subst u
    apply (contDiffAt_const (c:=(1:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hθ] with η hη
    have h : (1:ℂ)-(η:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hη).ne'
    simp [R41_expPole,R41_outerDen,h]
  · exact (R41_outerPole_contDiff hu).contDiffAt

theorem R41_expPole_global_jet_bound (u θ : ℝ) {j : ℕ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1/12) (hj : j ≤ 3) :
    ‖iteratedDeriv j (R41_expPole u) θ‖ ≤ 192/(1+|u|) := by
  have hθ : θ < 1 := by linarith
  have hu1 : 0 < 1+|u| := by positivity
  by_cases hu : 1 ≤ |u|
  · have hb : 6/|u| ≤ 192/(1+|u|) := by
      apply (div_le_div_iff₀ (by linarith) hu1).mpr
      linarith
    rcases j with _|j
    · rw [iteratedDeriv_zero]
      exact (R41_outerPole_value_bound hu hθ0 hθ).trans
        ((by rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) (abs_nonneg u) : |u|⁻¹ ≤ 6/|u|).trans hb)
    · refine (R41_outerPole_derivative_bound hu j).trans ?_
      apply le_trans _ hb
      have hh : j ≤ 2 := by omega
      have hc : ((j+1).factorial:ℝ) ≤ 6 := by interval_cases j <;> norm_num
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
  · have hu' : |u| ≤ 1 := (lt_of_not_ge hu).le
    have hb : 96 ≤ 192/(1+|u|) := by
      apply (le_div_iff₀ hu1).mpr
      linarith
    rcases j with _|j
    · rw [iteratedDeriv_zero]
      exact (R41_expPole_norm_le_one θ u hθ).trans ((by norm_num : (1:ℝ) ≤ 96).trans hb)
    · by_cases hzero : u = 0
      · subst u
        have e : R41_expPole 0 =ᶠ[𝓝 θ] (fun _ => (1:ℂ)) := by
          filter_upwards [gt_mem_nhds hθ] with η hη
          have h : (1:ℂ)-(η:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hη).ne'
          simp [R41_expPole,R41_outerDen,h]
        rw [e.iteratedDeriv_eq]
        have hh : j ≤ 2 := by omega
        interval_cases j <;> simp [iteratedDeriv_succ]
      · rw [R41_expPole_deriv_eta hzero]
        unfold R41_expPoleTail
        rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Complex.norm_I,
          mul_one,norm_pow,norm_inv]
        have hd : (1:ℝ)/2 ≤ ‖R41_outerDen u θ‖ :=
          (show (1:ℝ)/2 ≤ 1-θ by linarith).trans (R41_expPole_den_pos_real u θ hθ)
        have hinv : ‖R41_outerDen u θ‖⁻¹ ≤ 2 := by
          have h := inv_anti₀ (by norm_num : 0 < (1:ℝ)/2) hd
          norm_num at h
          exact h
        have hh : j ≤ 2 := by omega
        have hc : ((j+1).factorial:ℝ) ≤ 6 := by interval_cases j <;> norm_num
        have hpow : ‖R41_outerDen u θ‖⁻¹^(j+1+1) ≤ 16 := by
          refine (pow_le_pow_left₀ (by positivity) hinv _).trans ?_
          interval_cases j <;> norm_num
        have H : ((j+1).factorial:ℝ)*|u| * ‖R41_outerDen u θ‖⁻¹^(j+1+1) ≤ 6*1*16 := by
          gcongr
        norm_num at H
        simpa only [Real.norm_eq_abs,inv_pow] using H.trans hb


noncomputable def R41_auxAmplitude (a u b d η : ℝ) : ℂ :=
  (R41_expPole u η)^2 *
    (R41_outerPhase a (d*u) η * Complex.exp ((u:ℂ)*(b:ℂ)*Complex.I))

theorem R41_auxAmplitude_contDiffAt (a u b d η : ℝ) (hη : η < 1) :
    ContDiffAt ℝ ⊤ (R41_auxAmplitude a u b d) η := by
  exact ((R41_expPole_contDiffAt_all u η hη).pow 2).mul
    ((R41_outerPhase_contDiffAt a (d*u) η hη).mul contDiffAt_const)

theorem R41_auxAmplitude_global_jet :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ u b d : ℝ) (j : ℕ),
      |a| ≤ 3 → 0 ≤ θ → θ ≤ 1/12 → |d| ≤ 2 → j ≤ 3 →
      ‖iteratedDeriv j (R41_auxAmplitude a u b d) θ‖ ≤ C*(1+|u|) := by
  obtain ⟨A,hA,hAp⟩ := R41_outerPhase_bound
  have hA0 : 0 ≤ A := by linarith
  refine ⟨64*192^2*(8*A),by positivity,?_⟩
  intro a θ u b d j ha h0 h1 hd hj
  let z := 1+|u|
  let E := R41_expPole u
  let P := R41_outerPhase a (d*u)
  let C := Complex.exp ((u:ℂ)*(b:ℂ)*Complex.I)
  have hz : 0 < z := by unfold z; positivity
  have hc : ‖C‖ = 1 := by unfold C; simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hl : θ < 1 := by linarith
  have hcast : (j:WithTop ℕ∞) ≤ ⊤ := le_top
  have he : ContDiffAt ℝ j E θ := (R41_expPole_contDiffAt_all u θ hl).of_le hcast
  have hp : ContDiffAt ℝ j P θ := (R41_outerPhase_contDiffAt a (d*u) θ hl).of_le hcast
  have hp' (k : ℕ) (hk : k ≤ j) : ‖iteratedDeriv k (fun η => P η*C) θ‖ ≤ 8*A*z^3 := by
    rw [iteratedDeriv_mul_const_field,norm_mul,hc,mul_one]
    refine (hAp a θ (d*u) k ha h0 h1 (hk.trans hj)).trans ?_
    have hdd := mul_le_mul_of_nonneg_right hd (abs_nonneg u)
    have hdz : 1+|d*u| ≤ 2*z := by unfold z; rw [abs_mul]; linarith
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|d*u|) hdz 3
    have H := mul_le_mul_of_nonneg_left hh hA0
    nlinarith only [H]
  have he' (k : ℕ) (hk : k ≤ j) : ‖iteratedDeriv k E θ‖ ≤ 192/z :=
    R41_expPole_global_jet_bound u θ h0 h1 (hk.trans hj)
  have hpow (k : ℕ) (hk : k ≤ j) : ‖iteratedDeriv k (E*E) θ‖ ≤ 8*(192/z)^2 := by
    have hc : (k:WithTop ℕ∞) ≤ j := by exact_mod_cast hk
    have H := R41_iteratedDeriv_mul_budget k (he.of_le hc) (he.of_le hc)
      (by positivity : 0 ≤ 192/z) (by positivity : 0 ≤ 192/z)
      (fun l hl => he' l (hl.trans hk)) (fun l hl => he' l (hl.trans hk))
    refine H.trans ?_
    rw [mul_assoc,(show 192/z*(192/z)=(192/z)^2 by ring)]
    have h2 : (2:ℝ)^k ≤ 8 := by have hk3 := hk.trans hj; interval_cases k <;> norm_num
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hpc : ContDiffAt ℝ j (fun η => P η*C) θ := hp.mul contDiffAt_const
  have H := R41_iteratedDeriv_mul_budget j (he.mul he) hpc
    (by positivity : 0 ≤ 8*(192/z)^2) (by positivity : 0 ≤ 8*A*z^3) hpow hp'
  have Eeq : R41_auxAmplitude a u b d = (E*E)*(fun η => P η*C) := by
    funext η
    simp only [R41_auxAmplitude,E,P,C,Pi.mul_apply,pow_two]
  rw [Eeq]
  refine H.trans ?_
  have hj8 : (2:ℝ)^j ≤ 8 := by interval_cases j <;> norm_num
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj8 (by positivity))
    (by positivity)).trans_eq ?_
  change 8*(8*(192/z)^2)*(8*A*z^3) = 64*192^2*(8*A)*z
  field_simp
  <;> ring

#print axioms R41_expPole_global_jet_bound
#print axioms R41_auxAmplitude_global_jet
end StrongMaximalEndpoint
