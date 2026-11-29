import StrongMaximal.ChangedActionR43GlobalMatched
import StrongMaximal.ChangedActionR44MatchedWindow

namespace StrongMaximalEndpoint
open Set Filter
open scoped Topology

set_option maxHeartbeats 4500000 in
/-- The actual finite recursion bound at the R44 moving location. The
matching assumptions from R43 are discharged by a real matched action. -/
theorem R44_actual_finite_matched_threshold (μ α C : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hα : 1<α) :
    ∃ Λ ρ : ℝ, ∃ s : ℕ→ℝ, ∃ t₀ : ℕ,
      0≤Λ ∧ 0<ρ ∧ Monotone s ∧ (∀ t : ℕ, 0 ≤ s t ∧ s t ≤ 1) ∧
      ∀ᶠ N : ℕ in atTop, ∃ a : ℝ,
        let r := (N:ℝ)*μ-Real.sqrt (μ*(N:ℝ))*paperZ μ N+C*Real.log (N:ℝ)
        let κ := Λ*(actionMean a-a)^2/(N:ℝ)
        1≤a ∧ a≤μ ∧ (N:ℝ)*matchedEll a=r ∧
        adaptiveU N r ≤
          gluedSupersolution (fun k => Iic ((k:ℝ)*saddleMean μ (2*ρ))) (R43_outer μ N)
            (R43_innerPayoff a (matchedEll a) α κ s N) N (r-4*(t₀:ℝ)) := by
  have hμ₁ : 1<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₀ : 0≤μ := by linarith only [hμ₁]
  obtain ⟨Λ,ρ,δ,s,t₀,hΛ,hΛbig,hρ,hρtiny,hδ,hMon,hs,H⟩ :=
    R43_global_finite_matched_assembly μ α μ 1 (2+9*1/(μ/4)) hμ hα hμ₀ zero_lt_one
  refine ⟨Λ,ρ,s,t₀,hΛ,hρ,hMon,hs,?_⟩
  filter_upwards [eventually_ge_atTop t₀,eventually_gt_atTop (0:ℕ),
    R44_exact_matched_window μ C δ 1 Λ hμ hδ zero_lt_one hΛbig] with N hN₀ hN ha
  obtain ⟨a,ha₁,haμ,he,hA,hAx,hb,hbLo,hbHi,haB,hbB,hFloor⟩ := ha
  let r := (N:ℝ)*μ-Real.sqrt (μ*(N:ℝ))*paperZ μ N+C*Real.log (N:ℝ)
  have hNR : (0:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have hr : (N:ℝ)*matchedEll a=r := by
    rw [he]
    unfold R44_exactMatchedDistance r
    field_simp [hNR.ne']
    <;> ring
  exact ⟨a,ha₁,haμ,hr,H a N hN₀ ha₁ haμ hA hb haB hbB hFloor r⟩

#print axioms R44_actual_finite_matched_threshold
end StrongMaximalEndpoint
