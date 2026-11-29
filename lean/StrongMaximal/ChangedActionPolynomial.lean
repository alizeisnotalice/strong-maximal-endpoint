import StrongMaximal.ChangedActionActualBudget
import StrongMaximal.ChangedActionExpGrowth

open MeasureTheory
open scoped ENNReal
namespace StrongMaximalEndpoint

noncomputable def changedActionMomentConst : ℝ := 6144*Real.exp (5/4)

theorem changedActionMomentConst_pos : 0 < changedActionMomentConst := by
  unfold changedActionMomentConst
  positivity

theorem changedAction_centered_pow_envelope {y z : ℝ} (hy : |y| ≤ 5) (hz : 0 ≤ z)
    (k : ℕ) (hk : k ≤ 4) :
    |y-z|^k ≤ changedActionMomentConst*Real.exp ((1/4:ℝ)*z) := by
  have h₁ : |y-z| ≤ 5+z := (abs_sub y z).trans (by rw [abs_of_nonneg hz]; linarith)
  have h₂ : |y-z|^k ≤ (5+z)^4 :=
    (pow_le_pow_left₀ (abs_nonneg _) h₁ _).trans (pow_le_pow_right₀ (by linarith) hk)
  have h₃ := Real.pow_div_factorial_le_exp (x := (5+z)/4) (by positivity) 4
  have h₄ : (5+z)^4 ≤ 6144*Real.exp ((5+z)/4) := by
    norm_num [Nat.factorial] at h₃
    nlinarith only [h₃]
  refine h₂.trans (h₄.trans_eq ?_)
  unfold changedActionMomentConst
  rw [show (5+z)/4=5/4+(1/4:ℝ)*z by ring,Real.exp_add]
  ring

theorem changedAction_centered_moment_le (a c θ y : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12)
    (hy : |y| ≤ 5) (k : ℕ) (hk : k ≤ 4) :
    |(∫ z, (y-z)^k ∂tiltedIncrement c θ) - ∫ z, (y-z)^k ∂tiltedIncrement a θ| ≤
      9*changedActionMomentConst*|c-a| :=
  changedAction_actual_expGrowth_le a c θ changedActionMomentConst ha hc hθ0 hθ
    changedActionMomentConst_pos.le (fun z => (y-z)^k) (by fun_prop)
    (fun z hz => by rw [abs_pow]; exact changedAction_centered_pow_envelope hy hz k hk)

private theorem measurable_normalized_for_change (a θ : ℝ) (N t : ℕ) (hθ : θ < 1) :
    Measurable (normalizedTiltedPayoff a θ N t) := by
  let D := centeredWeightedPayoff a θ N (t+1) 0
  have hm := measurable_centeredWeightedPayoff a θ N t hθ
  have hDm : Measurable (fun _ : ℝ => D⁻¹) := measurable_const
  change Measurable (fun x => (centeredWeightedPayoff a θ N t x / D).toReal)
  simpa only [div_eq_mul_inv, Pi.mul_apply] using (hm.mul hDm).ennreal_toReal

/-- A quantitative Eq. (9) bridge with the second and third moments and the
remainder expectation already estimated under the true action laws. The
remaining analytic obligations are the three coefficient rates and the
pointwise fourth-order remainder bound. -/
theorem R41_changedAction_polynomial_budget (a c θ : ℝ) {N : ℕ} (hN : 0 < N) (t : ℕ)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (μ D A₁ A₂ A₃ C : ℝ) (hμ : 0 ≤ μ) (hroot : μ = 1 + Real.exp (-μ))
    (hA : |(1-θ)*a-μ| ≤ D) (hC : |(1-θ)*c-μ| ≤ D) (hC0 : 0 ≤ C)
    (hy : |saddleMean a θ| ≤ 5)
    (hR : ∀ x, |tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ x| ≤ C*|x|^4) :
    |(∫ z, normalizedTiltedPayoff a θ N t (saddleMean a θ-z) ∂tiltedIncrement c θ)-1| ≤
      (2*D*|A₁| + 9*changedActionMomentConst*(|A₂|/2+|A₃|/6+C))*|c-a| := by
  have hθ1 : θ < 1 := by linarith
  let X := fun z : ℝ => saddleMean a θ-z
  let R := fun z : ℝ => tiltedPayoffThirdRemainder a θ N t A₁ A₂ A₃ (X z)
  have hXm : Measurable X := by unfold X; fun_prop
  have hRm : Measurable R := by
    unfold R tiltedPayoffThirdRemainder
    have hh := (measurable_normalized_for_change a θ N t hθ1).comp hXm
    exact (((hh.sub measurable_const).sub (measurable_const.mul hXm)).sub
      (measurable_const.mul (hXm.pow_const 2))).sub
      (measurable_const.mul (hXm.pow_const 3))
  have hRe (z : ℝ) (hz : 0 ≤ z) : |R z| ≤ (C*changedActionMomentConst)*Real.exp ((1/4:ℝ)*z) := by
    calc
      _ ≤ C*|X z|^4 := hR _
      _ ≤ C*(changedActionMomentConst*Real.exp ((1/4:ℝ)*z)) :=
        mul_le_mul_of_nonneg_left (changedAction_centered_pow_envelope hy hz 4 le_rfl) hC0
      _ = _ := by ring
  have hR0 : 0 ≤ C*changedActionMomentConst :=
    mul_nonneg hC0 changedActionMomentConst_pos.le
  have hcR := tiltedIncrement_expGrowth_integrable c θ _ hc hθ0.le hθ hR0 R hRm hRe
  have hbR := changedAction_actual_expGrowth_le a c θ _ ha hc hθ0.le hθ hR0 R hRm hRe
  have hb₂ := changedAction_centered_moment_le a c θ _ ha hc hθ0.le hθ hy 2 (by norm_num)
  have hb₃ := changedAction_centered_moment_le a c θ _ ha hc hθ0.le hθ hy 3 (by norm_num)
  refine (normalizedTiltedPayoff_R41_changedAction_budget a c θ hN t hθ0 hθ1 ha hc
    μ D A₁ A₂ A₃ _ _ _ hμ hroot hA hC hcR hb₂ hb₃ hbR).trans_eq ?_
  ring

#print axioms changedAction_centered_moment_le
#print axioms R41_changedAction_polynomial_budget
end StrongMaximalEndpoint
