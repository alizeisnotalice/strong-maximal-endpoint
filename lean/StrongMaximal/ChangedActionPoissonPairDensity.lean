import StrongMaximal.ChangedActionPoissonBridgeTest
import StrongMaximal.ChangedActionPoissonBinomialLaw
import StrongMaximal.IntegerGamma

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory Interval

theorem R36_pair_slice_integral {x : ℝ} (_hx : 0 ≤ x) (d : ℝ) :
    (∫ y in (0 : ℝ)..x, (2*y-x+d)^2/2) = x^3/6+d^2*x/2 := by
  have h1 : IntervalIntegrable (fun y : ℝ => 2*y^2) volume 0 x :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun y : ℝ => (2*(d-x))*y) volume 0 x :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun _ : ℝ => (d-x)^2/2) volume 0 x :=
    continuous_const.intervalIntegrable _ _
  calc
    _ = ∫ y in (0 : ℝ)..x, (2*y^2 + (2*(d-x))*y) + (d-x)^2/2 := by
      apply intervalIntegral.integral_congr
      intro y _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (h1.add h2) h3,
        intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, ← pow_one (x:ℝ)]
      simp only [zero_pow (by decide : (3:ℕ) ≠ 0), sub_zero]
      rw [show (fun y : ℝ => y) = (fun y : ℝ => y^1) by funext y; simp,
        integral_pow, intervalIntegral.integral_const]
      push_cast
      ring

/-- Exact conditional-slice computation for two independent unit exponentials,
with any fixed difference shift; the linear cross term cancels. -/
theorem R36_exponential_pair_density (x d : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal ((2*y-x+d)^2/2) *
      intGammaDensity 0 y * intGammaDensity 0 (x-y)) =
      intGammaDensity 3 x + ENNReal.ofReal (d^2/2) * intGammaDensity 1 x := by
  have heq (y : ℝ) : ENNReal.ofReal ((2*y-x+d)^2/2) *
      intGammaDensity 0 y * intGammaDensity 0 (x-y) =
        (Icc 0 x).indicator (fun y => ENNReal.ofReal
          (Real.exp (-x) * ((2*y-x+d)^2/2))) y := by
    by_cases hy : 0 ≤ y
    · by_cases hxy : y ≤ x
      · have hp : 0 ≤ x-y := sub_nonneg.mpr hxy
        have hy' : y ∈ Icc 0 x := ⟨hy,hxy⟩
        simp only [intGammaDensity, ite_eq_left hy, ite_eq_left hp,
          Set.indicator_of_mem hy', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*y-x+d)^2/2),
          ← ENNReal.ofReal_mul (by positivity :
            0 ≤ (2*y-x+d)^2/2 * Real.exp (-y))]
        congr 1
        rw [mul_assoc, ← Real.exp_add, show -y + -(x-y) = -x by ring, mul_comm]
      · have hp : ¬0 ≤ x-y := by linarith
        simp only [intGammaDensity, ite_eq_right hp, mul_zero]
        rw [Set.indicator_of_notMem]
        exact fun he => hxy he.2
    · simp only [intGammaDensity, ite_eq_right hy, mul_zero, zero_mul]
      rw [Set.indicator_of_notMem]
      exact fun he => hy he.1
  simp_rw [heq]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases hx : 0 ≤ x
  · have hpos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc 0 x)]
        fun y => Real.exp (-x) * ((2*y-x+d)^2/2) :=
      Filter.Eventually.of_forall (fun _ => by positivity)
    have hfi : IntegrableOn (fun y : ℝ => Real.exp (-x) * ((2*y-x+d)^2/2))
        (Icc 0 x) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp
        ((by fun_prop : Continuous (fun y : ℝ => Real.exp (-x) * ((2*y-x+d)^2/2))).intervalIntegrable _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hfi hpos, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
      R36_pair_slice_integral hx, intGammaDensity, intGammaDensity, ite_eq_left hx, ite_eq_left hx,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ d^2/2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    norm_num
    ring
  · rw [Icc_eq_empty hx, Measure.restrict_empty, lintegral_zero_measure,
      intGammaDensity, intGammaDensity, ite_eq_right hx, ite_eq_right hx, mul_zero, add_zero]

theorem R36_shifted_exponential_pair_density (r a b : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal ((2*y-r)^2/2) *
      intGammaDensity 0 (y-a) * intGammaDensity 0 (r-y-b)) =
      intGammaDensity 3 (r-a-b) +
        ENNReal.ofReal ((a-b)^2/2) * intGammaDensity 1 (r-a-b) := by
  rw [← lintegral_add_right_eq_self
    (fun y => ENNReal.ofReal ((2*y-r)^2/2) *
      intGammaDensity 0 (y-a) * intGammaDensity 0 (r-y-b)) a]
  rw [← R36_exponential_pair_density (r-a-b) (a-b)]
  apply lintegral_congr
  intro y
  rw [add_sub_cancel_right, show r-(y+a)-b = r-a-b-y by ring,
    show 2*(y+a)-r = 2*y-(r-a-b)+(a-b) by ring]

noncomputable def R36_incrementPairPDF (a p r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1-p)*intGammaDensity 0 r +
    ENNReal.ofReal p*intGammaDensity 0 (r-a)

theorem R36_measurable_intGammaDensity (k : ℕ) : Measurable (intGammaDensity k) := by
  unfold intGammaDensity
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem R36_incrementLaw_density (a : ℝ) :
    incrementLaw a = volume.withDensity (R36_incrementPairPDF a (1+Real.exp a)⁻¹) := by
  let p : ℝ := (1+Real.exp a)⁻¹
  let f := gammaPDF 1 1
  change ENNReal.ofReal (1-p) • volume.withDensity f +
    ENNReal.ofReal p • (volume.withDensity f).map (fun z => z+a) = _
  rw [map_add_withDensity f measurable_exp_one_density]
  have hm : Measurable (fun z => f (z-a)) := measurable_exp_one_density.comp (by fun_prop)
  have hl : Measurable (ENNReal.ofReal (1-p) • f) :=
    measurable_const.smul measurable_exp_one_density
  rw [← withDensity_smul (ENNReal.ofReal (1-p)) measurable_exp_one_density,
    ← withDensity_smul _ hm, ← withDensity_add_left hl]
  congr 1
  funext z
  have hg (x : ℝ) : f x = intGammaDensity 0 x := (by simpa using (intGammaDensity_eq 0 x).symm)
  change ENNReal.ofReal (1-p)*f z + ENNReal.ofReal p*f (z-a) = _
  rw [hg, hg]
  rfl

/-- Push the weighted product to the sum coordinate, as an identity for
every nonnegative measurable test on the sum. -/
theorem R36_pair_sum_test {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : ℝ, ∫⁻ z : ℝ, F (y+z)*ENNReal.ofReal ((y-z)^2/2)*f y*g z) =
      ∫⁻ r : ℝ, F r*(∫⁻ y : ℝ, ENNReal.ofReal ((2*y-r)^2/2)*f y*g (r-y)) := by
  calc
    _ = ∫⁻ y : ℝ, ∫⁻ r : ℝ, F r*ENNReal.ofReal ((2*y-r)^2/2)*f y*g (r-y) := by
      apply lintegral_congr
      intro y
      rw [← lintegral_add_right_eq_self
        (fun r => F r*ENNReal.ofReal ((2*y-r)^2/2)*f y*g (r-y)) y]
      apply lintegral_congr
      intro z
      rw [add_comm z y, add_sub_cancel_left, show 2*y-(y+z)=y-z by ring]
    _ = _ := by
      have h : Measurable (fun z : ℝ × ℝ =>
          F z.2*ENNReal.ofReal ((2*z.1-z.2)^2/2)*f z.1*g (z.2-z.1)) := by fun_prop
      rw [lintegral_lintegral_swap h.aemeasurable]
      apply lintegral_congr
      intro r
      rw [← lintegral_const_mul _ (by fun_prop :
        Measurable (fun y => ENNReal.ofReal ((2*y-r)^2/2)*f y*g (r-y)))]
      apply lintegral_congr
      intro y
      ac_rfl

theorem R36_bernoulli_pair_density (a p r : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal ((2*y-r)^2/2)*R36_incrementPairPDF a p y*
      R36_incrementPairPDF a p (r-y)) =
    ENNReal.ofReal (1-p)^2*intGammaDensity 3 r +
      (2*ENNReal.ofReal (1-p)*ENNReal.ofReal p)*intGammaDensity 3 (r-a) +
      ENNReal.ofReal p^2*intGammaDensity 3 (r-2*a) +
      (2*ENNReal.ofReal (1-p)*ENNReal.ofReal p*ENNReal.ofReal (a^2/2))*
        intGammaDensity 1 (r-a) := by
  let q := ENNReal.ofReal (1-p)
  let b := ENNReal.ofReal p
  let N := fun y : ℝ => ENNReal.ofReal ((2*y-r)^2/2)
  let K := fun c d (y : ℝ) => N y * intGammaDensity 0 (y-c) * intGammaDensity 0 (r-y-d)
  have hm := R36_measurable_intGammaDensity 0
  have hK (c d : ℝ) : Measurable (K c d) := by dsimp [K,N]; fun_prop
  have hInt (c d : ℝ) : ∫⁻ y, K c d y =
      intGammaDensity 3 (r-c-d) +
        ENNReal.ofReal ((c-d)^2/2)*intGammaDensity 1 (r-c-d) :=
    R36_shifted_exponential_pair_density r c d
  have hsplit (y : ℝ) : N y*R36_incrementPairPDF a p y*R36_incrementPairPDF a p (r-y) =
      ((q*q*K 0 0 y+q*b*K 0 a y)+b*q*K a 0 y)+b*b*K a a y := by
    dsimp [R36_incrementPairPDF, K, q, b]
    simp only [sub_zero]
    ring
  change (∫⁻ y, N y*R36_incrementPairPDF a p y*R36_incrementPairPDF a p (r-y)) = _
  simp_rw [hsplit]
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (hK 0 0), lintegral_const_mul _ (hK 0 a),
    lintegral_const_mul _ (hK a 0), lintegral_const_mul _ (hK a a), hInt, hInt, hInt, hInt]
  rw [show r-a-a = r-2*a by ring]
  simp only [sub_zero, zero_sub, neg_sq, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_div, ENNReal.ofReal_zero, zero_mul, add_zero]
  dsimp [q,b]
  ring

noncomputable def R36_pairWeightedPDF (a p r : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (1-p)^2*intGammaDensity 3 r +
      (2*ENNReal.ofReal (1-p)*ENNReal.ofReal p)*intGammaDensity 3 (r-a) +
      ENNReal.ofReal p^2*intGammaDensity 3 (r-2*a) +
      (2*ENNReal.ofReal (1-p)*ENNReal.ofReal p*ENNReal.ofReal (a^2/2))*
        intGammaDensity 1 (r-a)

/-- Actual two-coordinate reference law, not an abstract density assumption. -/
theorem R36_actual_pair_weighted_test (a : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, ∫⁻ z, F (y+z)*ENNReal.ofReal ((y-z)^2/2) ∂incrementLaw a ∂incrementLaw a) =
      ∫⁻ r : ℝ, F r*R36_pairWeightedPDF a (1+Real.exp a)⁻¹ r := by
  let p : ℝ := (1+Real.exp a)⁻¹
  let f := R36_incrementPairPDF a p
  have hm := R36_measurable_intGammaDensity 0
  have hf : Measurable f := by
    change Measurable (fun r => ENNReal.ofReal (1-p)*intGammaDensity 0 r +
      ENNReal.ofReal p*intGammaDensity 0 (r-a))
    fun_prop
  have hG (y : ℝ) : Measurable (fun z => F (y+z)*ENNReal.ofReal ((y-z)^2/2)) := by fun_prop
  have hK : Measurable (fun x : ℝ × ℝ => f x.2 *
      (F (x.1+x.2)*ENNReal.ofReal ((x.1-x.2)^2/2))) := by fun_prop
  have heq (y : ℝ) : (∫⁻ z, F (y+z)*ENNReal.ofReal ((y-z)^2/2) ∂incrementLaw a) =
      ∫⁻ z : ℝ, f z*(F (y+z)*ENNReal.ofReal ((y-z)^2/2)) := by
    rw [R36_incrementLaw_density, lintegral_withDensity_eq_lintegral_mul _ hf (hG y)]
    rfl
  simp_rw [heq]
  rw [R36_incrementLaw_density,
    lintegral_withDensity_eq_lintegral_mul _ hf hK.lintegral_prod_right]
  calc
    _ = ∫⁻ y : ℝ, ∫⁻ z : ℝ, F (y+z)*ENNReal.ofReal ((y-z)^2/2)*f y*f z := by
      apply lintegral_congr
      intro y
      change f y * (∫⁻ z : ℝ, f z*(F (y+z)*ENNReal.ofReal ((y-z)^2/2))) = _
      have hy : Measurable (fun z => f z*(F (y+z)*ENNReal.ofReal ((y-z)^2/2))) :=
        hf.mul (hG y)
      calc
        _ = ∫⁻ z : ℝ, f y*(f z*(F (y+z)*ENNReal.ofReal ((y-z)^2/2))) :=
          (lintegral_const_mul (f y) hy).symm
        _ = _ := by
          apply lintegral_congr
          intro z
          ac_rfl
    _ = _ := by
      rw [R36_pair_sum_test hf hf hF]
      apply lintegral_congr
      intro r
      congr 1
      exact R36_bernoulli_pair_density a p r

/-- The exact weighted pair law may be substituted under any independent
remainder; in particular, the sum of the remaining reference increments. -/
theorem R36_actual_pair_tail_test (a : ℝ) (ν : Measure ℝ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, ∫⁻ y, ∫⁻ z, F (u+(y+z))*ENNReal.ofReal ((y-z)^2/2)
        ∂incrementLaw a ∂incrementLaw a ∂ν) =
      ∫⁻ u, ∫⁻ r : ℝ, F (u+r)*R36_pairWeightedPDF a (1+Real.exp a)⁻¹ r ∂volume ∂ν := by
  apply lintegral_congr
  intro u
  exact R36_actual_pair_weighted_test a (F := fun r => F (u+r)) (by fun_prop)

theorem R36_iid_cons_test (a : ℝ) (n : ℕ)
    {G : (Fin (n+1) → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ z, G z ∂R36_iid a (n+1)) =
      ∫⁻ y, ∫⁻ z, G (Fin.cons y z) ∂R36_iid a n ∂incrementLaw a := by
  let _ : IsProbabilityMeasure (R36_iid a n) := by unfold R36_iid; infer_instance
  let i : Fin (n+1) := 0
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hE : (R36_iid a (n+1)).map E = (incrementLaw a).prod (R36_iid a n) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => incrementLaw a) i).map_eq
  let H : ℝ × (Fin n → ℝ) → ℝ≥0∞ := G ∘ E.symm
  have hH : Measurable H := hG.comp E.symm.measurable
  have hG' (z : Fin (n+1) → ℝ) : H (E z) = G z := by simp [H]
  calc
    _ = ∫⁻ z, H (E z) ∂R36_iid a (n+1) := lintegral_congr (fun z => (hG' z).symm)
    _ = _ := by
      rw [← lintegral_map hH E.measurable, hE, lintegral_prod _ hH.aemeasurable]
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro z
      change G (E.symm (y,z)) = G (Fin.cons y z)
      congr 1
      apply E.injective
      change (y,z) = (Fin.cons (α := fun _ : Fin (n+1) => ℝ) y z 0,
        fun j : Fin n => Fin.cons (α := fun _ : Fin (n+1) => ℝ) y z (Fin.succAbove 0 j))
      simp

/-- A weighted ordered pair in the actual finite iid product, before
convolving the explicit two-coordinate density with the remaining sum. -/
theorem R36_iid_first_pair_weighted (a : ℝ) (n : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F (R36_total z)*ENNReal.ofReal ((z 0-z (Fin.succ 0))^2/2) ∂R36_iid a (n+2)) =
      ∫⁻ z, ∫⁻ r : ℝ, F (R36_total z+r)*R36_pairWeightedPDF a (1+Real.exp a)⁻¹ r
        ∂volume ∂R36_iid a n := by
  let M := R36_iid a n
  let μ := incrementLaw a
  let W := fun y z : ℝ => ENNReal.ofReal ((y-z)^2/2)
  let K := fun y z (v : Fin n → ℝ) => F (R36_total v+(y+z))*W y z
  have hM : IsProbabilityMeasure M := by unfold M R36_iid; infer_instance
  have hμ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hK (y : ℝ) : Measurable (fun u : ℝ × (Fin n → ℝ) => K y u.1 u.2) := by
    dsimp [K,W,R36_total]
    fun_prop
  have hK' : Measurable (fun p : (ℝ × (Fin n → ℝ)) × ℝ => K p.1.1 p.2 p.1.2) := by
    dsimp [K,W,R36_total]
    fun_prop
  calc
    _ = ∫⁻ y, ∫⁻ z, ∫⁻ v, K y z v ∂M ∂μ ∂μ := by
      rw [R36_iid_cons_test a (n+1) (by unfold R36_total; fun_prop)]
      apply lintegral_congr
      intro y
      rw [R36_iid_cons_test a n (by
        simp only [R36_total, Fin.sum_cons, Fin.cons_zero, Fin.cons_succ]
        fun_prop)]
      apply lintegral_congr
      intro z
      apply lintegral_congr
      intro v
      simp only [K,W,R36_total,Fin.sum_cons,Fin.cons_zero,Fin.cons_succ]
      rw [show y+(z+∑ j,v j) = (∑ j,v j)+(y+z) by ring]
    _ = ∫⁻ y, ∫⁻ v, ∫⁻ z, K y z v ∂μ ∂M ∂μ := by
      apply lintegral_congr
      intro y
      exact lintegral_lintegral_swap (hK y).aemeasurable
    _ = ∫⁻ v, ∫⁻ y, ∫⁻ z, K y z v ∂μ ∂μ ∂M := by
      exact lintegral_lintegral_swap (hK'.lintegral_prod_right' (ν := μ)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro v
      exact R36_actual_pair_weighted_test a (F := fun r => F (R36_total v+r)) (by fun_prop)

#print axioms R36_iid_cons_test
#print axioms R36_iid_first_pair_weighted
#print axioms R36_actual_pair_tail_test
#print axioms R36_actual_pair_weighted_test
#print axioms R36_pair_sum_test
#print axioms R36_bernoulli_pair_density
#print axioms R36_shifted_exponential_pair_density
#print axioms R36_incrementLaw_density
#print axioms R36_pair_slice_integral
#print axioms R36_exponential_pair_density
end StrongMaximalEndpoint
