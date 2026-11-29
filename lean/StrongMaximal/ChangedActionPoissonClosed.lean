import StrongMaximal.ChangedActionPoissonClosedAE

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal MeasureTheory Topology

theorem R36_truncExp_continuousAt {x : ℝ} (hx : x≠0) :
    ContinuousAt (fun r : ℝ => if 0≤r then Real.exp (-r) else 0) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine (show ContinuousAt (fun _ : ℝ => (0:ℝ)) x from continuousAt_const).congr ?_
    filter_upwards [gt_mem_nhds h] with y hy
    simp [not_le.mpr hy]
  · refine (continuous_neg.rexp.continuousAt (x := x)).congr ?_
    filter_upwards [lt_mem_nhds h] with y hy
    simp [hy.le]

theorem R36_referenceDensity_one_continuousAt (a x : ℝ) (h0 : x≠0) (ha : x≠a) :
    ContinuousAt (R41_referenceDensity a 1) x := by
  have hsub : ContinuousAt (fun r : ℝ => r-a) x := by fun_prop
  have hA : ContinuousAt ((fun u : ℝ => if 0≤u then Real.exp (-u) else 0) ∘ (fun r : ℝ => r-a)) x :=
    (R36_truncExp_continuousAt (sub_ne_zero.mpr ha)).comp_of_eq hsub rfl
  exact (continuousAt_const.mul (R36_truncExp_continuousAt h0)).add (continuousAt_const.mul hA)

theorem R36_poisson_one_continuousAt (a ℓ x : ℝ) (h0 : x≠0) (ha : x≠a) :
    ContinuousAt (R41_poisson a ℓ 1) x := by
  have h : R41_poisson a ℓ 1 =
      (fun r : ℝ => (actionP a/8)*R41_referenceDensity a 1 r*(r-ℓ)^2) := by
    funext r
    simp [R41_poisson]
  rw [h]
  exact (continuousAt_const.mul (R36_referenceDensity_one_continuousAt a x h0 ha)).mul
    (((continuous_id.sub continuous_const).pow 2).continuousAt)

theorem R36_poisson_conv_continuous {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (t : ℕ)
    (hreg : ∀ x, x≠0 → x≠a → ContinuousAt (R41_poisson a ℓ t) x) :
    Continuous (fun r : ℝ => ∫ z, R41_poisson a ℓ t (r-z) ∂incrementLaw a) := by
  let μ := incrementLaw a
  have hμ : NullSingletonClass μ := by
    unfold μ
    rw [R36_incrementLaw_density]
    infer_instance
  apply continuous_iff_continuousAt.mpr
  intro r
  let B := (actionP a/8)*(t:ℝ)*(max (r+1) 0+|ℓ|)^2
  apply continuousAt_of_dominated (bound := fun _ : ℝ => B)
  · apply Eventually.of_forall
    intro x
    exact ((R41_poisson_measurable a ℓ t).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · have hr : r<r+1 := by linarith
    filter_upwards [gt_mem_nhds hr] with x hx
    filter_upwards [R41_increment_nonneg_ae ha] with z hz
    obtain ⟨h0,hU,_⟩ := R41_poisson_bounds ha ℓ t (x-z)
    change ‖R41_poisson a ℓ t (x-z)‖ ≤ B
    rw [Real.norm_of_nonneg h0]
    apply hU.trans
    unfold B
    have hM : max (x-z) 0 ≤ max (r+1) 0 :=
      max_le_max_right _ (by linarith)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (le_max_right _ _) (abs_nonneg ℓ))
        (add_le_add_left hM |ℓ|) 2)
      (by positivity [(actionP_pos a).le])
  · exact integrable_const _
  · filter_upwards [μ.ae_ne r, μ.ae_ne (r-a)] with z h0 hA
    have h0' : r-z≠0 := fun h => h0 (by linarith)
    have hA' : r-z≠a := fun h => hA (by linarith)
    have hs : ContinuousAt (fun x : ℝ => x-z) r := by fun_prop
    change ContinuousAt (R41_poisson a ℓ t ∘ (fun x : ℝ => x-z)) r
    exact (hreg (r-z) h0' hA').comp_of_eq hs rfl

theorem R36_poisson_continuous {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (n : ℕ) :
    Continuous (R41_poisson a ℓ (n+2)) := by
  induction n with
  | zero =>
    have hc := R36_poisson_conv_continuous ha ℓ 1 (R36_poisson_one_continuousAt a ℓ)
    change Continuous (fun r : ℝ =>
      (∫ z, R41_poisson a ℓ 1 (r-z) ∂incrementLaw a) +
        (actionP a/8)*R41_referenceDensity a 2 r*(r/((2:ℕ):ℝ)-ℓ)^2)
    have hD : Continuous (R41_referenceDensity a 2) :=
      R41_physicalDensity_continuous a 0 (by decide : 0 < (1:ℕ))
    fun_prop
  | succ n ih =>
    have hc := R36_poisson_conv_continuous ha ℓ (n+2) (fun _ _ _ => ih.continuousAt)
    change Continuous (fun r : ℝ =>
      (∫ z, R41_poisson a ℓ (n+2) (r-z) ∂incrementLaw a) +
        (actionP a/8)*R41_referenceDensity a (n+3) r*(r/((n+3:ℕ):ℝ)-ℓ)^2)
    have hD : Continuous (R41_referenceDensity a (n+3)) :=
      R41_physicalDensity_continuous a 0 (show 0<n+2 by omega)
    fun_prop

/-- Manuscript R36 (4), without division by a density.  It identifies the
original recursively defined Poisson term at every real state for t≥3. -/
theorem R36_poisson_closed_pointwise {a : ℝ} (ha : 0 ≤ a) (ℓ : ℝ) (n : ℕ) (r : ℝ) :
    R41_poisson a ℓ (n+3) r = R36_closedPoisson a ℓ n r := by
  exact congrFun (Measure.eq_of_ae_eq (R36_poisson_closed_ae ha ℓ n)
    (R36_poisson_continuous ha ℓ (n+1)) (R36_closedPoisson_continuous a ℓ n)) r

#print axioms R36_poisson_continuous
#print axioms R36_poisson_closed_pointwise
end StrongMaximalEndpoint
