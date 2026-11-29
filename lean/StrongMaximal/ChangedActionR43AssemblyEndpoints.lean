import StrongMaximal.ChangedActionR43BandOverlaps
import StrongMaximal.ChangedActionR43CentralNaturalClock
import StrongMaximal.ChangedActionR43RightUniformFloor

namespace StrongMaximalEndpoint
open Set Filter
open scoped Topology

theorem R43_fixed_cut_slope_compatible (μ ρ T : ℝ) (hμ : μ=1+Real.exp (-μ))
    (hρ : 0<ρ) (hρ' : 3*ρ ≤ 1/12) (hT : 10/ρ ≤ T) :
    (T+1)*saddleMean μ ρ ≤ T*saddleMean μ (2*ρ) := by
  have hμ₀ : 0≤μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₂ : μ ≤ 2 := by
    have H := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hμ₀)
    linarith only [H,hμ]
  have hT₀ : 0<T := (by positivity : 0<10/ρ).trans_le hT
  have H := R36_signed_mean_window_lower μ ρ (2*ρ) (by linarith only [hρ])
    (by linarith only [hρ,hρ']) (by linarith only [hρ])
  have hB := (le_abs_self _).trans (R36_signed_saddle_abs_le_five μ ρ hμ₀ (hμ₂.trans (by norm_num))
    (by linarith only [hρ,hρ']))
  have P := mul_le_mul_of_nonneg_left H hT₀.le
  have Q := (div_le_iff₀ hρ).1 hT
  nlinarith only [P,Q,hB]

/-- Small fixed interface chosen below both the right tilt cutoff and
the compact-saddle radius. The matching difference is kept explicit. -/
theorem R43_right_interface_deviation (a μ ρ y E : ℝ) (hμ : μ=1+Real.exp (-μ))
    (ha : 0≤a) (haμ : a ≤ μ) (hb : 0 ≤ actionMean a-a)
    (hρ : 0<ρ) (hρ' : ρ ≤ 1/10000) (hE : 100*ρ ≤ E)
    (hClose : |a-μ| ≤ ρ/10) (hY : y ≤ saddleMean μ ρ) :
    y-actionMean a ≤ 1/96 ∧ 2*(y-actionMean a) ≤ E := by
  have hμ₀ : 0 ≤ μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₂ : μ ≤ 2 := by
    have H := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hμ₀)
    linarith only [H,hμ]
  have HM := R43_signed_saddle_mean_displacement μ ρ hμ₀ hμ₂
    (by rw [abs_of_pos hρ]; exact hρ'.trans (by norm_num))
  have hm : actionMean μ=μ := by
    have H : μ-actionMean μ=0 := by rw [actionMean_loss_exact hμ]; simp
    linarith only [H]
  rw [hm,abs_of_pos hρ] at HM
  rw [abs_of_nonpos (sub_nonpos.mpr haμ),neg_sub] at hClose
  exact ⟨by linarith only [(abs_le.mp HM).2,hY,hb,hClose,hρ'],
    by linarith only [(abs_le.mp HM).2,hY,hb,hClose,hE,hρ]⟩

/-- At sufficiently large T, both the central radius and the matched
drift are much smaller than the scale of the early outer cut. -/
theorem R43_early_outer_cut_eventually (C Sb : ℝ) (hC : 0<C) (hSb : 0 ≤ Sb) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T≥T₀,
      C/(T+1)^((1:ℝ)/3) ≤ 1/96 ∧
      Real.sqrt Sb*Real.sqrt ((1+Real.log T)/T) ≤ C/(4*(T+1)^((1:ℝ)/3)) := by
  let R₀ := max 1 (max (96*C) (40*Real.sqrt Sb/C))
  let T₀ := R₀^24
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  refine ⟨T₀,one_le_pow₀ hR₀,?_⟩
  intro T hT₀
  have hT : 1 ≤ T := (one_le_pow₀ hR₀).trans hT₀
  have hTp : 0<T := by linarith only [hT]
  let w := T^((1:ℝ)/24)
  have hw : 1 ≤ w := Real.one_le_rpow hT (by norm_num)
  have hw₀ : 0<w := by linarith only [hw]
  have hwT : w^24=T := by
    unfold w
    rw [← Real.rpow_natCast,← Real.rpow_mul hTp.le,show (1:ℝ)/24*(24:ℕ)=1 by norm_num,Real.rpow_one]
  have hRw : R₀ ≤ w := (pow_le_pow_iff_left₀ (by linarith only [hR₀]) hw₀.le (by decide : (24:ℕ)≠0)).1
    (by rw [hwT]; exact hT₀)
  have hWq : 96*C ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans hRw)
  have hSbW : 40*Real.sqrt Sb/C ≤ w := (le_max_right _ _).trans ((le_max_right _ _).trans hRw)
  let z := (T+1)^((1:ℝ)/3)
  have hz₀ : 0<z := by unfold z; positivity
  have hz₃ : z^3=T+1 := by
    unfold z
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ T+1),show (1:ℝ)/3*(3:ℕ)=1 by norm_num,Real.rpow_one]
  have hwz : w ≤ z := (pow_le_pow_iff_left₀ hw₀.le hz₀.le (by decide : (3:ℕ)≠0)).1 (by
    rw [hz₃,← hwT]
    exact (pow_le_pow_right₀ hw (by decide : (3:ℕ)≤24)).trans (le_add_of_nonneg_right zero_le_one))
  have hzW : z ≤ 2*w^8 := (pow_le_pow_iff_left₀ hz₀.le (by positivity) (by decide : (3:ℕ)≠0)).1 (by
    rw [hz₃,mul_pow,← pow_mul,show (8:ℕ)*3=24 by decide,hwT]
    nlinarith only [hT])
  have hLog : Real.log T ≤ 24*w := by
    have H := Real.log_le_rpow_div hTp.le (show (0:ℝ)<1/24 by norm_num)
    change Real.log T ≤ w/(1/24) at H
    linarith only [H]
  have hLog₀ : 0 ≤ Real.log T := Real.log_nonneg hT
  let β := Real.sqrt ((1+Real.log T)/T)
  have hβ : β ≤ 5/w^11 := by
    apply (pow_le_pow_iff_left₀ (by unfold β; positivity) (by positivity) (by decide : (2:ℕ)≠0)).1
    unfold β
    rw [Real.sq_sqrt (by positivity : 0 ≤ (1+Real.log T)/T)]
    have H : (1+Real.log T)/T ≤ (25*w)/T :=
      div_le_div_of_nonneg_right (by linarith only [hLog,hw]) hTp.le
    have h1 : (25*w)/T=25/w^23 := by rw [← hwT]; field_simp [hw₀.ne'] <;> ring
    have h2 : (5/w^11)^2=25/w^22 := by field_simp [hw₀.ne'] <;> ring
    rw [h2]
    exact H.trans (h1.le.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hw (by decide))))
  refine ⟨(div_le_iff₀ hz₀).2 (by linarith only [hWq.trans hwz]),?_⟩
  apply (le_div_iff₀ (show 0<4*z by positivity)).2
  have H := mul_le_mul hβ hzW hz₀.le (by positivity)
  have H' : β*z ≤ 10/w^3 := H.trans_eq (by field_simp [hw₀.ne'] <;> ring)
  have H'' := mul_le_mul_of_nonneg_left H' (show 0 ≤ 4*Real.sqrt Sb by positivity)
  have hS := (div_le_iff₀ hC).1 hSbW
  have hS' : 40*Real.sqrt Sb ≤ w^3*C := by
    have HH : w ≤ w^3 := by simpa only [pow_one] using pow_le_pow_right₀ hw (by decide : (1:ℕ)≤3)
    exact hS.trans (mul_le_mul_of_nonneg_right HH hC.le)
  have hf : (4*Real.sqrt Sb)*(10/w^3) ≤ C := by
    rw [show (4*Real.sqrt Sb)*(10/w^3)=40*Real.sqrt Sb/w^3 by ring]
    exact (div_le_iff₀ (show 0<w^3 by positivity)).2 (by simpa only [mul_comm C] using hS')
  exact (show Real.sqrt Sb*β*(4*z)=(4*Real.sqrt Sb)*(β*z) by ring).le.trans (H''.trans hf)

#print axioms R43_fixed_cut_slope_compatible
#print axioms R43_right_interface_deviation
#print axioms R43_early_outer_cut_eventually
end StrongMaximalEndpoint
