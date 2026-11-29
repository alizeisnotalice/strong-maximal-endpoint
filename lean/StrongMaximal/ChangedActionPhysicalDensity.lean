import StrongMaximal.ChangedActionDensityUntwist

open MeasureTheory Set
open scoped ENNReal
namespace StrongMaximalEndpoint

/-- The same pointwise physical density represented through the tilted
Fourier density at any permissible θ. -/
noncomputable def R41_physicalDensity (a θ : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (actionMGF a θ ^ (k+1) * weightExp (-θ*r)).toReal *
    actualCenteredTiltedDensity a θ k (r-((k+1:ℕ):ℝ)*saddleMean a θ)

theorem R41_physicalDensity_nonneg (a θ : ℝ) (hθ : θ < 1) (k : ℕ) (r : ℝ) :
    0 ≤ R41_physicalDensity a θ k r := by
  have hs := tiltedStandardDeviation_pos a θ (Nat.succ_pos k) hθ
  unfold R41_physicalDensity actualCenteredTiltedDensity
  exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (inv_nonneg.mpr hs.le)
    (actualTiltedStandardizedDensity_nonneg a θ k hθ _))

theorem R41_physicalDensity_continuous (a θ : ℝ) {k : ℕ} (hk : 0 < k) :
    Continuous (R41_physicalDensity a θ k) := by
  unfold R41_physicalDensity actualCenteredTiltedDensity
  simp only [ENNReal.toReal_mul, weightExp, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  exact (continuous_const.mul ((by fun_prop : Continuous (fun r : ℝ => Real.exp (-θ*r))))).mul
    (continuous_const.mul ((actualTiltedStandardizedDensity_continuous a θ hk).comp
      (by fun_prop)))

theorem R41_physicalDensity_test (a θ : ℝ) (hθ : θ < 1) {k : ℕ} (hk : 0 < k)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    R41_referenceTest a F (k+1) 0 =
      ∫⁻ r, ENNReal.ofReal (R41_physicalDensity a θ k r)*F r := by
  let y := ((k+1:ℕ):ℝ)*saddleMean a θ
  let g := actualCenteredTiltedDensity a θ k
  let D := actionMGF a θ ^ (k+1)
  let H := fun r : ℝ => ENNReal.ofReal (R41_physicalDensity a θ k r)*F r
  have hh : Measurable H := (R41_physicalDensity_continuous a θ hk).measurable.ennreal_ofReal.mul hF
  have hf : Measurable (fun w : ℝ => weightExp (-θ*(w+y)) * F (w+y)) := by fun_prop
  have hg : Measurable (fun w => ENNReal.ofReal (g w)) := by
    unfold g actualCenteredTiltedDensity
    exact (measurable_const.mul ((actualTiltedStandardizedDensity_continuous a θ hk).measurable.comp
      (measurable_id.div_const _))).ennreal_ofReal
  rw [R41_referenceTest_untwist a θ hθ hF (k+1) 0, centeredTiltedSum_actual_density a θ hk hθ]
  simp only [zero_add]
  change D*(∫⁻ w, weightExp (-θ*(w+y))*F (w+y) ∂volume.withDensity (fun w => ENNReal.ofReal (g w))) =
    ∫⁻ r, H r
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hf, ← lintegral_const_mul _ (hg.mul hf)]
  have hm : Measurable (fun w : ℝ => w+y) := by fun_prop
  have hshift : (volume:Measure ℝ).map (fun w : ℝ => w+y) = volume :=
    MeasureTheory.Measure.IsAddRightInvariant.map_add_right_eq_self _
  conv_rhs => rw [← hshift, lintegral_map hh hm]
  apply lintegral_congr
  intro w
  unfold H R41_physicalDensity
  change D*(ENNReal.ofReal (g w)*(weightExp (-θ*(w+y))*F (w+y))) =
    ENNReal.ofReal ((D*weightExp (-θ*(w+y))).toReal * g (w+y-y)) * F (w+y)
  rw [add_sub_cancel_right, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (actionMGF_ne_top a θ hθ)) (weightExp_ne_top _))]
  dsimp only [D]
  ac_rfl

/-- The tilted representations coincide pointwise, not only almost everywhere.
This is needed at the exact saddle, a singleton of zero Lebesgue measure. -/
theorem R41_physicalDensity_independent (a θ ψ : ℝ) (hθ : θ < 1) (hψ : ψ < 1)
    {k : ℕ} (hk : 0 < k) :
    R41_physicalDensity a θ k = R41_physicalDensity a ψ k := by
  let f := R41_physicalDensity a θ k
  let g := R41_physicalDensity a ψ k
  have hfc : Continuous f := R41_physicalDensity_continuous a θ hk
  have hgc : Continuous g := R41_physicalDensity_continuous a ψ hk
  have H : (fun r => ENNReal.ofReal (f r)) =ᵐ[volume] fun r => ENNReal.ofReal (g r) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hfc.measurable.ennreal_ofReal
      hgc.measurable.ennreal_ofReal
    intro S hS _
    let F := S.indicator (fun _ : ℝ => (1:ℝ≥0∞))
    have hF : Measurable F := measurable_const.indicator hS
    have hf := R41_physicalDensity_test a θ hθ hk hF
    have hg := R41_physicalDensity_test a ψ hψ hk hF
    have eqf : (fun r => ENNReal.ofReal (f r)*F r) =
        S.indicator (fun r => ENNReal.ofReal (f r)) := by
      funext r; by_cases hr : r ∈ S <;> simp [F, hr]
    have eqg : (fun r => ENNReal.ofReal (g r)*F r) =
        S.indicator (fun r => ENNReal.ofReal (g r)) := by
      funext r; by_cases hr : r ∈ S <;> simp [F, hr]
    change _ = ∫⁻ r, ENNReal.ofReal (f r)*F r at hf
    change _ = ∫⁻ r, ENNReal.ofReal (g r)*F r at hg
    rw [eqf, lintegral_indicator hS] at hf
    rw [eqg, lintegral_indicator hS] at hg
    exact hf.symm.trans hg
  have H' : f =ᵐ[volume] g := by
    filter_upwards [H] with r hr
    have he := congrArg ENNReal.toReal hr
    change _ = _ at he
    have hf0 : 0 ≤ f r := R41_physicalDensity_nonneg a θ hθ k r
    have hg0 : 0 ≤ g r := R41_physicalDensity_nonneg a ψ hψ k r
    simpa only [ENNReal.toReal_ofReal hf0, ENNReal.toReal_ofReal hg0] using he
  exact Measure.eq_of_ae_eq H' hfc hgc


/-- The true untilted density, independent of the saddle representation. -/
theorem R41_true_density_at_saddle (a θ : ℝ) (hθ : θ < 1)
    {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hr : r = ((k+1:ℕ):ℝ)*saddleMean a θ) :
    R41_physicalDensity a 0 k r =
      (actionMGF a θ ^ (k+1) * weightExp (-θ*r)).toReal *
        actualCenteredTiltedDensity a θ k 0 := by
  rw [R41_physicalDensity_independent a 0 θ (by norm_num) hθ hk]
  unfold R41_physicalDensity
  rw [sub_eq_zero.mpr hr]

/-- The true physical density/payoff ratio at the saddle, without an extra
density hypothesis. -/
theorem R41_true_saddle_ratio (a θ : ℝ) (N : ℕ) (hθ : θ < 1)
    {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hr : r = ((k+1:ℕ):ℝ)*saddleMean a θ) :
    R41_physicalDensity a 0 k r / (referencePayoff a N (k+1) r).toReal =
      actualCenteredTiltedDensity a θ k 0 / (centeredWeightedPayoff a θ N (k+1) 0).toReal :=
  R41_reference_saddle_ratio a θ N (k+1) hθ hr (R41_true_density_at_saddle a θ hθ hk hr)

#print axioms R41_true_saddle_ratio
#print axioms R41_physicalDensity_test
#print axioms R41_physicalDensity_independent
end StrongMaximalEndpoint
