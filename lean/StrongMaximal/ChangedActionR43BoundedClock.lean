import StrongMaximal.ChangedActionR36ClockEventual

namespace StrongMaximalEndpoint
open Filter
open scoped Topology

/-- Delay the calibrated clock until the remaining summable mass fits the
fixed cap. This removes the circular dependency between the central
window radius and the right-band bound on the source. -/
theorem R43_delayed_bounded_clock (B : ℝ) (hB : 0 ≤ B) :
    ∃ s : ℕ→ℝ, ∃ t₀ : ℕ, Monotone s ∧ (∀ t, 0 ≤ s t ∧ s t ≤ 1) ∧
      ∀ t≥t₀, s (t+1)-s t=B*R36_logCubeSource t := by
  let L := B*∑' j,R36_logCubeSource j
  have hT : Tendsto (R36_calibratedSource B) atTop (𝓝 L) := by
    have H := R36_logCubeSource_summable.hasSum.tendsto_sum_nat
    exact tendsto_const_nhds.mul H
  obtain ⟨t₀,hT₀⟩ := eventually_atTop.mp
    (hT.eventually (lt_mem_nhds (show L-1<L by linarith)))
  let s := fun t => max 0 (R36_calibratedSource B t-R36_calibratedSource B t₀)
  have hMon : Monotone (R36_calibratedSource B) :=
    monotone_nat_of_le_succ (fun t => (R36_calibratedSource_bounds B hB t).2.2)
  have hs : Monotone s := fun i j hij =>
    max_le_max le_rfl (sub_le_sub_right (hMon hij) _)
  refine ⟨s,t₀,hs,?_,?_⟩
  · intro t
    have H := (R36_calibratedSource_bounds B hB t).2.1
    have J : L-1 < R36_calibratedSource B t₀ := hT₀ t₀ le_rfl
    exact ⟨le_max_left _ _,max_le (by norm_num) (by change R36_calibratedSource B t ≤ L at H; linarith only [H,J])⟩
  · intro t ht
    have H := hMon ht
    have J := hMon (ht.trans (Nat.le_succ t))
    unfold s
    rw [max_eq_right (sub_nonneg.mpr J),max_eq_right (sub_nonneg.mpr H)]
    rw [show (R36_calibratedSource B (t+1)-R36_calibratedSource B t₀)-
        (R36_calibratedSource B t-R36_calibratedSource B t₀)=
        R36_calibratedSource B (t+1)-R36_calibratedSource B t by ring]
    exact R36_calibratedSource_step B t

theorem R43_clock_power_denominator (t : ℕ) :
    R36_logCubeSource t = (Real.log (t:ℝ))^6/(Real.sqrt (t:ℝ))^3 := by
  have e : (Real.sqrt (t:ℝ))^3=(t:ℝ)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  unfold R36_logCubeSource
  rw [e]

#print axioms R43_delayed_bounded_clock
#print axioms R43_clock_power_denominator
end StrongMaximalEndpoint
