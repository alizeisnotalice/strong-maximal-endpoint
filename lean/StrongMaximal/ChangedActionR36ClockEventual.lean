import StrongMaximal.ChangedActionR36SummableSource

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

/-- The clock multiplier is chosen first. Only the lower time cutoff depends
on it, so the local coefficients may be chosen before the multiplier. -/
theorem R36_calibratedSource_eventually_log (B : ℝ) (hB : 0≤B) :
    ∀ᶠ t : ℕ in atTop,
      0≤R36_calibratedSource B t ∧ R36_calibratedSource B t≤Real.log (t:ℝ) ∧
        R36_calibratedSource B t≤R36_calibratedSource B (t+1) := by
  have h : Tendsto (fun t : ℕ => Real.log (t:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (B*∑' j,R36_logCubeSource j)] with t ht
  obtain ⟨h₀,h₁,h₂⟩ := R36_calibratedSource_bounds B hB t
  exact ⟨h₀,h₁.trans ht,h₂⟩


theorem R36_calibratedSource_spends (t : ℕ) (J E f b N q g CJ CE B : ℝ)
    (hf : 0≤f) (hq : 0≤q) (hg : 0<g)
    (hJ : J≤CJ*f*R36_logCubeSource t)
    (hE : E^2≤CE*R36_logCubeSource t)
    (hB : CJ+q*(CE/g)≤B) :
    J+q*(b^2/N+f*E^2/g)≤
      (R36_calibratedSource B (t+1)-R36_calibratedSource B t)*f+q*(b^2/N) := by
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE hf) hg.le
  have h' := mul_le_mul_of_nonneg_left h hq
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hf) (R36_logCubeSource_nonneg t)
  have e₁ : q*(f*(CE*R36_logCubeSource t)/g)=q*(CE/g)*f*R36_logCubeSource t := by ring
  rw [e₁] at h'
  rw [R36_calibratedSource_step,mul_add]
  nlinarith only [hJ,h',hb]

#print axioms R36_calibratedSource_eventually_log
#print axioms R36_calibratedSource_spends
end StrongMaximalEndpoint
