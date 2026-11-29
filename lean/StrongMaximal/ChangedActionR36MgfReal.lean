import StrongMaximal.ChangedActionR36AuxCommonShift
import StrongMaximal.ChangedActionR36PhysicalMainJet

namespace StrongMaximalEndpoint
open scoped ENNReal

theorem R36_actionMGF_real_split (a θ : ℝ) (hθ : θ<1) :
    (actionMGF a θ).toReal=R36_bernoulliNormalizer a θ/(1-θ) := by
  have hP := ENNReal.toReal_pos (actionMGF_pos a θ hθ).ne' (actionMGF_ne_top a θ hθ)
  rw [← Real.exp_log hP]
  change Real.exp (actionLogMGF a θ)=_
  rw [actionLogMGF_split a θ hθ]
  have hB : 1+actionP a*(Real.exp (a*θ)-1)=R36_bernoulliNormalizer a θ := by
    unfold R36_bernoulliNormalizer
    ring
  rw [hB,Real.exp_sub,Real.exp_log (R36_bernoulliNormalizer_pos a θ),Real.exp_log (sub_pos.mpr hθ)]

theorem R36_actual_auxiliary_from_centered (a θ : ℝ) (hθ : θ<1)
    (n : ℕ) (x : ℝ) :
    let t := n+3
    let y := (t:ℝ)*saddleMean a θ
    let A := (actionMGF a θ^t*weightExp (-θ*y)).toReal
    let s := 1-θ
    let q := tiltedActionP a θ
    R36_actualPairFullDensity a n (y+x) =
      A*Real.exp (-θ*x)*
       (s⁻¹^2*R41_auxPhysicalDensity a θ (n+4) (n+3) t 0 x+
        a^2*q*(1-q)*R41_auxPhysicalDensity a θ (n+2) (n+1) t a x) := by
  intro t y A s q
  rw [R36_auxiliary_common_tilt_shifted a θ hθ]
  unfold A weightExp
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.exp_nonneg _),
    R36_actionMGF_real_split a θ hθ,show -θ*(y+x)=-θ*y+(-θ*x) by ring,Real.exp_add]
  change _ = _
  ring

#print axioms R36_actionMGF_real_split
#print axioms R36_actual_auxiliary_from_centered
end StrongMaximalEndpoint
