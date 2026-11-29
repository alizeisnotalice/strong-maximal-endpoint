import StrongMaximal.ChangedActionR44ActualFiniteMatched
import StrongMaximal.ChangedActionCubicCancellation

namespace StrongMaximalEndpoint
open Set Filter
open scoped Topology

/-- At the actual moving threshold the glued barrier is in the overlap
set, so it is bounded by the inner branch. This assertion is only at the
terminal states under consideration and does not assert a global W≤I. -/
theorem R44_finite_inner_branch_at_threshold (μ α C : ℝ)
    (hμ : μ=1+Real.exp (-μ)) (hα : 1<α) :
    ∃ Λ : ℝ, ∃ s : ℕ→ℝ, ∃ t₀ : ℕ,
      0≤Λ ∧ Monotone s ∧ (∀ t : ℕ, 0 ≤ s t ∧ s t ≤ 1) ∧
      ∀ᶠ N : ℕ in atTop, ∃ a : ℝ,
        let x := R44_exactMatchedDistance μ C N
        let b := actionMean a-a
        let r := (N:ℝ)*matchedEll a
        1≤a ∧ a≤μ ∧ matchedEll a=μ-x ∧ |a-μ|≤x ∧
        0 < x ∧ x/3≤b ∧ b≤x/2 ∧ b^2≤μ*Real.log (N:ℝ)/(N:ℝ) ∧
        adaptiveU N r ≤ R43_innerPayoff a (matchedEll a) α (Λ*b^2/(N:ℝ)) s N N (r-4*(t₀:ℝ)) := by
  have hμ₁ : 1<μ := by linarith only [hμ,Real.exp_pos (-μ)]
  have hμ₀ : 0≤μ := by linarith only [hμ₁]
  obtain ⟨Λ,ρ,δ,s,t₀,hΛ,hΛbig,hρ,hρtiny,hδ,hMon,hs,H⟩ :=
    R43_global_finite_matched_assembly μ α μ 1 (2+9*1/(μ/4)) hμ hα hμ₀ zero_lt_one
  have hR : μ ≤ saddleMean μ (2*ρ) := by
    have H := R36_signed_mean_window_lower μ 0 (2*ρ) (by norm_num)
      (by linarith only [hρtiny]) (by positivity)
    rw [(R41_zeroTilt_optimal_coefficients μ hμ).1] at H
    linarith only [H,hρ]
  refine ⟨Λ,s,t₀,hΛ,hMon,hs,?_⟩
  have hX : ∀ᶠ N : ℕ in atTop, 0<R44_exactMatchedDistance μ C N := by
    have H := ((R44_matched_distance_scale μ C (zero_lt_one.trans hμ₁)).1).eventually_const_lt
      (Real.sqrt_pos.2 (zero_lt_one.trans hμ₁))
    filter_upwards [H,eventually_gt_atTop (1:ℕ)] with N h hN
    have hn : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
    have hden : 0<Real.sqrt (Real.log (N:ℝ)/(N:ℝ)) :=
      Real.sqrt_pos.2 (div_pos (Real.log_pos hn) (by linarith only [hn]))
    exact (div_pos_iff_of_pos_right hden).1 h
  filter_upwards [eventually_ge_atTop t₀,hX,
    R44_exact_matched_window μ C δ 1 Λ hμ hδ zero_lt_one hΛbig] with N hN₀ hx ha
  obtain ⟨a,ha₁,haμ,he,hA,hAx,hb,hbLo,hbHi,haB,hbB,hFloor⟩ := ha
  let r := (N:ℝ)*matchedEll a
  let y := r-4*(t₀:ℝ)
  have hm : matchedEll a≤μ := by linarith only [he,hx]
  have hR₁ : y∈Iic ((N:ℝ)*saddleMean μ (2*ρ)) := by
    apply le_trans (show y≤r by unfold y; apply sub_le_self; positivity)
    exact mul_le_mul_of_nonneg_left (hm.trans hR) (by positivity)
  have J := H a N hN₀ ha₁ haμ hA hb haB hbB hFloor r
  let I := R43_innerPayoff a (matchedEll a) α (Λ*(actionMean a-a)^2/(N:ℝ)) s N
  change adaptiveU N r≤gluedSupersolution (fun k => Iic ((k:ℝ)*saddleMean μ (2*ρ)))
    (R43_outer μ N) I N y at J
  rw [gluedSupersolution,if_pos hR₁] at J
  exact ⟨a,ha₁,haμ,he,hAx,hx,hbLo,hbHi,hbB,J.trans (min_le_right _ _)⟩

#print axioms R44_finite_inner_branch_at_threshold
end StrongMaximalEndpoint
