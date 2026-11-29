import StrongMaximal.ChangedActionR36CentralCombine

namespace StrongMaximalEndpoint

set_option maxHeartbeats 1900000 in
theorem R36_tube_errors_fit_calibrated_clock (t : ℕ) (ρ D f CJ CR CA : ℝ)
    (ht : 0<t) (hρ : 0≤ρ) (hD : 1≤D) (hf : 0≤f)
    (hCJ : 0≤CJ) (hCR : 0≤CR) (hCA : 0≤CA) (hl : 1≤Real.log (t:ℝ)) :
    let τ := Real.sqrt (t:ℝ)
    let J := CJ*f*τ^4*ρ^7
    let E := CR*ρ^2+CA*(τ^2*ρ^4+τ^4*ρ^6)
    1≤τ*ρ → (t:ℝ)*ρ^2≤D*Real.log (t:ℝ) →
    J≤(CJ*D^4)*f*R36_logCubeSource t ∧
      E^2≤(4*(CR+CA)^2*D^6)*R36_logCubeSource t := by
  intro τ J E hτρ hLog
  have hT : 0<(t:ℝ) := by exact_mod_cast ht
  have hT₁ : 1≤(t:ℝ) := by exact_mod_cast ht
  have hτ : 1≤τ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT₁
  have hτ₀ : 0≤τ := Real.sqrt_nonneg _
  have hτ₂ : τ^2=(t:ℝ) := Real.sq_sqrt hT.le
  have hτ₃ : τ^3=(t:ℝ)^(3/2:ℝ) := by
    unfold τ
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hT.le]
    norm_num
  have hLog' : (τ*ρ)^2≤D*Real.log (t:ℝ) := by rwa [mul_pow,hτ₂]
  obtain ⟨hJ,hE⟩ := R36_tube_monomials_summable τ ρ (Real.log (t:ℝ)) D hτ hρ hl hD hτρ hLog'
  have hEst : ρ^2≤τ^2*ρ^4 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hτρ 2
    change (1:ℝ)^2≤(τ*ρ)^2 at H
    rw [one_pow,mul_pow] at H
    nlinarith only [mul_le_mul_of_nonneg_right H (sq_nonneg ρ)]
  let M := τ^2*ρ^4+τ^4*ρ^6
  have hM : 0≤M := by unfold M; positivity
  have hE₀ : 0≤E := by unfold E; positivity
  have hEM : E≤(CR+CA)*M := by
    have H := mul_le_mul_of_nonneg_left hEst hCR
    have H' : 0≤CR*τ^4*ρ^6 := by positivity
    unfold E M
    nlinarith only [H,H']
  have hEM₂ := pow_le_pow_left₀ hE₀ hEM 2
  rw [mul_pow] at hEM₂
  have hE' : E^2≤(CR+CA)^2*(4*D^6*(Real.log (t:ℝ))^6/τ^3) :=
    hEM₂.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
  have hJ' := mul_le_mul_of_nonneg_left hJ (mul_nonneg hCJ hf)
  rw [hτ₃] at hE' hJ'
  unfold R36_logCubeSource
  constructor
  · have H := hJ'.trans_eq (show CJ*f*(D^4*(Real.log (t:ℝ))^6/(t:ℝ)^(3/2:ℝ))=
      CJ*D^4*f*((Real.log (t:ℝ))^6/(t:ℝ)^(3/2:ℝ)) by ring)
    convert H using 1 <;> unfold J <;> ring
  · exact hE'.trans_eq (show (CR+CA)^2*(4*D^6*(Real.log (t:ℝ))^6/(t:ℝ)^(3/2:ℝ))=
      4*(CR+CA)^2*D^6*((Real.log (t:ℝ))^6/(t:ℝ)^(3/2:ℝ)) by ring)

#print axioms R36_tube_errors_fit_calibrated_clock
end StrongMaximalEndpoint
