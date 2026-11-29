import StrongMaximal.ChangedActionR43SignedConvolutionDCT
import StrongMaximal.ChangedActionR36PhysicalTubeScale

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology

private theorem R43_signed_jet_numeric (q τ S C v : ℝ) (j : ℕ) (hj : j≤4)
    (hq : 0≤q) (hq' : q≤1/12) (hτ : 0<τ) (hS : τ≤S) (hC : 0≤C)
    (hv : 0≤v) (hv' : v≤C/S^(j+1)) :
    (1+q)^(j+1)*v≤32*C/τ^(j+1) := by
  have hX : v≤C/τ^(j+1) := hv'.trans
    (div_le_div_of_nonneg_left hC (pow_pos hτ _) (pow_le_pow_left₀ hτ.le hS _))
  have h₁ : (1+q)^(j+1)≤(2:ℝ)^(j+1) :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hq']) _
  have h₂ : (2:ℝ)^(j+1)≤(2:ℝ)^5 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h₃ : (2:ℝ)^5=32 := by norm_num
  have h₄ : (1+q)^(j+1)≤32 := h₁.trans (h₂.trans_eq h₃)
  have h : (1+q)^(j+1)*v≤32*(C/τ^(j+1)) :=
    mul_le_mul h₄ hX hv (by norm_num)
  simpa only [mul_div_assoc] using h

set_option maxHeartbeats 3800000 in
theorem R43_signed_spatial_density_jets (a q : ℝ) (n : ℕ)
    (hq : 0≤q) (hq' : q≤1/12) (ha : |(1+q)*a|≤3) :
    let τ := Real.sqrt ((n+16:ℕ):ℝ)
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    ContDiff ℝ 4 g ∧ ∀ j≤4, ∀ x, |iteratedDeriv j g x|≤
      32*R41_densityConst j/τ^(j+1) := by
  intro τ g
  let b := (1+q)*a
  let G := actualCenteredTiltedDensity b 0 (n+15)
  let S := tiltedStandardDeviation b 0 (n+16)
  have e₀ : n+13+2=n+15 := by omega
  have e₁ : n+13+3=n+16 := by omega
  have hη : -q<1 := by linarith only [hq]
  have hS : τ≤S := R36_tube_standardDeviation_zero_lower b (n+16)
  have hτ : 0<τ := Real.sqrt_pos.mpr (by positivity)
  have hG : ContDiff ℝ 4 G := by
    have h := (actualCenteredTiltedDensity_higher_bound b 0 (n+13) 4 (by omega) ha le_rfl (by norm_num)).1
    simpa only [e₀,Nat.cast_ofNat] using h
  have hG' : ContDiff ℝ 4 (actualCenteredTiltedDensity ((1-(-q))*a) 0 (n+15)) := by
    rw [sub_neg_eq_add]; exact hG
  have hg := R43_signed_centered_smooth a (-q) (k:=n+15) (j:=4) (by omega) hη hG'
  refine ⟨hg,?_⟩
  intro j hj x
  have hGj : ContDiff ℝ j (actualCenteredTiltedDensity ((1-(-q))*a) 0 (n+15)) :=
    hG'.of_le (by exact_mod_cast hj)
  have e := R43_signed_centered_deriv_rescale a (-q) x (k:=n+15) (j:=j) (by omega) hη hGj
  rw [sub_neg_eq_add] at e
  change iteratedDeriv j g x=(1+q)^(j+1)*iteratedDeriv j G ((1+q)*x) at e
  rw [e,abs_mul,abs_of_nonneg (show 0≤(1+q)^(j+1) by positivity)]
  have h := R41_density_uniform b 0 (p:=n+13) (by omega) ha le_rfl (by norm_num) j hj ((1+q)*x)
  simp only [e₀,e₁] at h
  change |iteratedDeriv j G ((1+q)*x)|≤R41_densityConst j/S^(j+1) at h
  have hC : 0≤R41_densityConst j := by unfold R41_densityConst; positivity [Real.pi_pos]
  exact R43_signed_jet_numeric q τ S (R41_densityConst j) _ j hj hq hq' hτ hS hC (abs_nonneg _) h

#print axioms R43_signed_spatial_density_jets
end StrongMaximalEndpoint
