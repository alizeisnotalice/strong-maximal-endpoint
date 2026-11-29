import StrongMaximal.ChangedActionR36KernelIdentity

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem R36_reference_toReal_finite (a : ℝ) {N : ℕ} (hN : 0<N) (t : ℕ) (r : ℝ) :
    0<(referencePayoff a N t r).toReal ∧ referencePayoff a N t r≠⊤ := by
  obtain ⟨h₀,h₁⟩ := R41_referencePayoff_finite_pos a (1/2) hN t r (by norm_num) (by norm_num)
  exact ⟨ENNReal.toReal_pos h₀ h₁,h₁⟩

theorem R36_reference_toReal_step (a μ : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    {N : ℕ} (hN : 0<N) (t : ℕ) (r : ℝ) :
    (referencePayoff a N (t+1) r).toReal=
      ∫ z,(referencePayoff a N t (r-z)).toReal ∂incrementLaw a := by
  have hR := R43_ref_toReal_integrable a μ ha hμ N t r
  have hEq := ofReal_integral_eq_lintegral_ofReal hR
    (Eventually.of_forall fun z => ENNReal.toReal_nonneg (a:=referencePayoff a N t (r-z)))
  simp_rw [ENNReal.ofReal_toReal (R36_reference_toReal_finite a hN t _).2] at hEq
  change ENNReal.ofReal _ = referencePayoff a N (t+1) r at hEq
  have hEq' := congrArg ENNReal.toReal hEq
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)] using hEq'.symm

theorem R36_reference_antitone_toReal (a : ℝ) {N : ℕ} (hN : 0<N) (t : ℕ) :
    Antitone (fun r => (referencePayoff a N t r).toReal) := by
  intro x y hxy
  exact ENNReal.toReal_mono (R36_reference_toReal_finite a hN t x).2
    (R43_referencePayoff_antitone a N t hxy)

theorem R36_terminal_toReal_continuous (N : ℕ) :
    Continuous (fun r => (upperPayoffModel N r).toReal) := by
  let φ := fun r : ℝ => if 0<r then Real.exp (-r) else 1-r/(N:ℝ)
  have hφ : Continuous φ := by
    unfold φ
    apply continuous_if (p:=fun x : ℝ => x∈Ioi (0:ℝ))
    · intro x hx
      change x∈frontier (Ioi (0:ℝ)) at hx
      rw [frontier_Ioi] at hx
      have h : x=0 := mem_singleton_iff.mp hx
      subst x
      simp
    · fun_prop
    · fun_prop
  have hN : 0≤(N:ℝ) := Nat.cast_nonneg _
  have hE : (fun r => (upperPayoffModel N r).toReal)=φ := by
    funext r
    unfold upperPayoffModel φ
    apply ENNReal.toReal_ofReal
    split_ifs with hr
    · positivity
    · linarith only [div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) hN]
  rwa [hE]

theorem R36_reference_toReal_continuous (a μ : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    {N : ℕ} (hN : 0<N) (t : ℕ) : Continuous (fun r => (referencePayoff a N t r).toReal) := by
  induction t with
  | zero => exact R36_terminal_toReal_continuous N
  | succ t ih =>
    simp_rw [R36_reference_toReal_step a μ ha hμ hN t]
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    let v := fun r => (referencePayoff a N t r).toReal
    apply continuousAt_of_dominated (bound := fun z : ℝ => v (x-1-z))
    · exact Eventually.of_forall fun r => (R43_ref_toReal_integrable a μ ha hμ N t r).aestronglyMeasurable
    · filter_upwards [lt_mem_nhds (show x-1<x by linarith)] with y hy
      apply Eventually.of_forall
      intro z
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact R36_reference_antitone_toReal a hN t (sub_le_sub_right hy.le z)
    · exact R43_ref_toReal_integrable a μ ha hμ N t (x-1)
    · exact Eventually.of_forall fun z => (ih.comp (by fun_prop : Continuous (fun r : ℝ => r-z))).continuousAt

theorem R36_reference_left_affine (a μ : ℝ) (ha : 0≤a) (hμ : μ=1+Real.exp (-μ))
    {N : ℕ} (hN : 0<N) (t : ℕ) (r : ℝ) (hr : r≤0) :
    (referencePayoff a N t r).toReal=1-r/(N:ℝ)+(t:ℝ)*actionMean a/N := by
  induction t generalizing r with
  | zero =>
    have h : 0≤1-r/(N:ℝ) := by linarith only [div_nonpos_of_nonpos_of_nonneg hr (Nat.cast_nonneg (α:=ℝ) N)]
    simp [referencePayoff,upperPayoffModel,not_lt_of_ge hr,h]
  | succ t ih =>
    rw [R36_reference_toReal_step a μ ha hμ hN t]
    let A := fun z : ℝ => (1-r/(N:ℝ)+(t:ℝ)*actionMean a/N)+(1/(N:ℝ))*z
    calc
      _ = ∫ z,A z ∂incrementLaw a := by
        apply integral_congr_ae
        filter_upwards [R41_increment_nonneg_ae ha] with z hz
        rw [ih (r-z) (by linarith)]
        unfold A
        rw [sub_div]
        ring
      _ = _ := by
        rw [show (∫ z,A z ∂incrementLaw a)=_ from (R43_integral_affine a _ _).2]
        push_cast
        ring

#print axioms R36_reference_toReal_continuous
#print axioms R36_reference_left_affine
end StrongMaximalEndpoint
