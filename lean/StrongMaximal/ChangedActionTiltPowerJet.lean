import StrongMaximal.ChangedActionTiltCubic

namespace StrongMaximalEndpoint

theorem R41_powerDifference_first_bound {P Q : ℝ→ℂ} {x : ℝ} {P₁ Q₁ : ℂ}
    (hp : HasDerivAt P P₁ x) (hq : HasDerivAt Q Q₁ x) {ρ δ U V : ℝ}
    (hρ : 0≤ρ) (hp0 : ‖P x‖≤ρ) (hq0 : ‖Q x‖≤ρ)
    (hδ : ‖P x-Q x‖≤δ) (hU : ‖P₁‖≤U) (hV : ‖P₁-Q₁‖≤V) (n : ℕ) :
    ‖deriv (fun η => P η^(n+2)-Q η^(n+2)) x‖ ≤
      ((n:ℝ)+2)*ρ^n*(((n:ℝ)+1)*δ*U+ρ*V) := by
  change ‖deriv (P^(n+2)-Q^(n+2)) x‖ ≤ _

  rw [((hp.pow (n+2)).sub (hq.pow (n+2))).deriv]
  have H : ((n+2:ℕ):ℂ)*P x^(n+2-1)*P₁-((n+2:ℕ):ℂ)*Q x^(n+2-1)*Q₁ =
      ((n+2:ℕ):ℂ)*((P x^(n+1)-Q x^(n+1))*P₁+Q x^(n+1)*(P₁-Q₁)) := by
    rw [show n+2-1=n+1 by omega]
    ring
  rw [H,norm_mul,Complex.norm_natCast]
  push_cast
  have h0 := R41_tilt_power_difference_le hρ hp0 hq0 hδ (n+1)
  simp only [Nat.add_sub_cancel,Nat.cast_succ] at h0
  have h0' : ‖P x^(n+1)-Q x^(n+1)‖ * ‖P₁‖ ≤
      ((n:ℝ)+1)*ρ^n*δ*U :=
    mul_le_mul h0 hU (norm_nonneg _) (by positivity [le_trans (norm_nonneg _) hδ])
  have h1 : ‖Q x^(n+1)‖*‖P₁-Q₁‖ ≤ ρ^(n+1)*V := by
    rw [norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq0 _) hV (norm_nonneg _) (by positivity)
  calc
    _ ≤ ((n:ℝ)+2)*(‖(P x^(n+1)-Q x^(n+1))*P₁‖+‖Q x^(n+1)*(P₁-Q₁)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ ((n:ℝ)+2)*(((n:ℝ)+1)*ρ^n*δ*U+ρ^(n+1)*V) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add h0' h1) (by positivity)
    _ = _ := by rw [pow_succ]; ring

#print axioms R41_powerDifference_first_bound
end StrongMaximalEndpoint
