import StrongMaximal.ChangedActionBellmanNearRate

namespace StrongMaximalEndpoint
open MeasureTheory
open scoped ENNReal

/-- Logarithmic reference-payoff bridge keeping the distance of the
action from the critical action, instead of imposing a θ-sized band. -/
theorem R41_bridge_log_general (a c θ μ D : ℝ) {N p : ℕ}
    (hN : 0<N) (hp : 9≤p) (hθ : 0<θ) (hθ1 : θ≤1/12)
    (ha0 : 0≤a) (ha : a≤3) (hc : 0≤c)
    (hμ : 0≤μ) (hroot : μ=1+Real.exp (-μ))
    (hD : 0≤D) (hA : |(1-θ)*a-μ|≤D) (hB : |(1-θ)*c-μ|≤D)
    (hCut : (16:ℝ)^6≤((p+4:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4≤((p+4:ℕ):ℝ)*θ^2) :
    let t := p+3
    let r := ((t+1:ℕ):ℝ)*saddleMean a θ
    Real.log (((∫⁻ z,referencePayoff a N t (r-z) ∂incrementLaw c)/
      referencePayoff a N (t+1) r).toReal) ≤
      Real.log (actionMGF c θ/actionMGF a θ).toReal +
        (2*D*(R41_payoffConst/((t:ℝ)*θ))+15*changedActionMomentConst*(R41_payoffConst/(t:ℝ)))*|c-a| := by
  intro t r
  let T := (t:ℝ)
  let L := R41_payoffConst
  let J := ∫⁻ z,referencePayoff a N t (r-z) ∂incrementLaw c
  let V := referencePayoff a N (t+1) r
  let M := (actionMGF c θ/actionMGF a θ).toReal
  let H := ∫ z, normalizedTiltedPayoff a θ N t (saddleMean a θ-z) ∂tiltedIncrement c θ
  have ha' : |a|≤3 := by rwa [abs_of_nonneg ha0]
  have hT : 1≤T := by unfold T t; exact_mod_cast (show 1≤p+3 by omega)
  have hTp : 0<T := by linarith
  have hθ2 : θ^2≤θ := by nlinarith only [mul_nonneg hθ.le (show 0≤1-θ by linarith)]
  have ht2 : ((p+4:ℕ):ℝ)≤2*T := by unfold T; exact_mod_cast (show p+4≤2*t by dsimp [t]; omega)
  have htθ : 1≤T*θ := by
    have h1 := mul_le_mul_of_nonneg_left hθ2 (Nat.cast_nonneg (α:=ℝ) (p+4))
    have h2 := mul_le_mul_of_nonneg_right ht2 hθ.le
    linarith only [hWidth,h1,h2]
  have hη : θ<1 := by linarith
  have hL := R41_payoffConst_nonneg
  obtain ⟨h₁,h₂,h₃,h₄⟩ := R41_actual_payoff_rates a θ hN hp ha' hθ hθ1 hCut hSkew hErr hWidth
  have h3' : _ ≤ L/T := h₃.trans (div_le_div_of_nonneg_left hL hTp (by
    have hh := mul_le_mul_of_nonneg_left htθ hTp.le; nlinarith only [hh]))
  have h4' : L/T^2 ≤ L/T := div_le_div_of_nonneg_left hL hTp (by nlinarith only [hT,mul_nonneg hTp.le (sub_nonneg.mpr hT)])
  have hbudget := R41_changedAction_polynomial_budget a c θ hN t hθ hθ1 ha0 hc
    μ D _ _ _ (L/T^2) hμ hroot hA hB (by positivity [R41_payoffConst_nonneg])
    (saddleMean_abs_le_five a θ ha0 ha hθ1) h₄
  let F := normalizedTiltedPayoff a θ N t
  have hcoef : (2*D*|iteratedDeriv 1 F 0| +
      9*changedActionMomentConst*(|iteratedDeriv 2 F 0|/2+|iteratedDeriv 3 F 0|/6+L/T^2)) ≤
        2*D*(L/(T*θ))+15*changedActionMomentConst*(L/T) := by
    dsimp [F,t,T,L] at *
    have h1 := mul_le_mul_of_nonneg_left h₁ (show 0≤2*D by positivity)
    have hh := mul_le_mul_of_nonneg_left
      (show |iteratedDeriv 2 (normalizedTiltedPayoff a θ N (p+3)) 0|/2+
        |iteratedDeriv 3 (normalizedTiltedPayoff a θ N (p+3)) 0|/6+R41_payoffConst/((p+3:ℕ):ℝ)^2 ≤
        5/3*(R41_payoffConst/((p+3:ℕ):ℝ)) by linarith only [h₂,h3',h4'])
      (show 0≤9*changedActionMomentConst by positivity [changedActionMomentConst_pos])
    linarith only [h1,hh]
  have hH : |H-1| ≤ (2*D*(L/(T*θ))+15*changedActionMomentConst*(L/T))*|c-a| :=
    hbudget.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
  have hM (d : ℝ) : 0<(actionMGF d θ).toReal :=
    ENNReal.toReal_pos (actionMGF_pos d θ hη).ne' (actionMGF_ne_top d θ hη)
  have hMp : 0<M := by unfold M; rw [ENNReal.toReal_div]; exact div_pos (hM c) (hM a)
  obtain ⟨hJ0,hJt⟩ := R41_payoff_kernel_finite_pos a c θ hN t r hθ hη
  obtain ⟨hV0,hVt⟩ := R41_referencePayoff_finite_pos a θ hN (t+1) r hθ hη
  have hPos : 0<(J/V).toReal := by
    rw [ENNReal.toReal_div]
    exact div_pos (ENNReal.toReal_pos hJ0 hJt) (ENNReal.toReal_pos hV0 hVt)
  have heq : (J/V).toReal=M*H := normalizedPayoffBridge_real a c θ hN t hθ hη
  rw [heq] at hPos
  have hHp : 0<H := pos_of_mul_pos_right hPos hMp.le
  change Real.log (J/V).toReal ≤ Real.log M+_
  rw [heq,Real.log_mul hMp.ne' hHp.ne']
  have h := Real.log_le_sub_one_of_pos hHp
  have h' := (le_abs_self (H-1)).trans hH
  linarith only [h,h']

#print axioms R41_bridge_log_general
end StrongMaximalEndpoint
