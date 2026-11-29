import StrongMaximal.ChangedActionPoissonAuxChar
import StrongMaximal.ChangedActionTiltFourierDensity

namespace StrongMaximalEndpoint
open Set MeasureTheory ProbabilityTheory Complex
open scoped MeasureTheory ENNReal FourierTransform

noncomputable def R41_auxPhysicalDensity (a θ : ℝ) (j k t : ℕ) (b x : ℝ) : ℝ :=
  (1-θ)*R36_mixedDensity j k ((1-θ)*a) (tiltedActionP a θ)
    ((1-θ)*(x-b+(t:ℝ)*saddleMean a θ))

theorem R41_mixedDensity_continuous (j k : ℕ) (a p : ℝ) :
    Continuous (R36_mixedDensity j k a p) := by
  unfold R36_mixedDensity
  exact continuous_finsetSum _ fun i hi => continuous_const.mul
    ((continuous_positiveGammaDensity j).comp (by fun_prop))

theorem R41_auxPhysicalDensity_continuous (a θ : ℝ) (j k t : ℕ) (b : ℝ) :
    Continuous (R41_auxPhysicalDensity a θ j k t b) := by
  unfold R41_auxPhysicalDensity
  exact continuous_const.mul ((R41_mixedDensity_continuous j k _ _).comp (by fun_prop))

theorem R41_auxPhysicalDensity_nonneg (a θ : ℝ) (hθ : θ < 1) (j k t : ℕ) (b x : ℝ) :
    0 ≤ R41_auxPhysicalDensity a θ j k t b x := by
  unfold R41_auxPhysicalDensity
  exact mul_nonneg (sub_pos.mpr hθ).le (R36_mixedDensity_nonneg _ _ _ _ _
    (tiltedActionP_nonneg a θ) (sub_nonneg.mpr (tiltedActionP_le_one a θ)))

theorem R41_auxPhysicalDensity_law (a θ : ℝ) (hθ : θ < 1) {j : ℕ} (hj : 0 < j)
    (k t : ℕ) (b : ℝ) :
    (R41_rateOneAux a θ j k).map (R41_auxAffine a θ t b) =
      volume.withDensity (fun x => ENNReal.ofReal (R41_auxPhysicalDensity a θ j k t b x)) := by
  let s := 1-θ
  let c := b-(t:ℝ)*saddleMean a θ
  let q := fun r : ℝ => ENNReal.ofReal (R36_mixedDensity j k (s*a) (tiltedActionP a θ) r)
  have hs : 0 < s := sub_pos.mpr hθ
  have hq : Measurable q := (R41_mixedDensity_continuous j k _ _).measurable.ennreal_ofReal
  rw [R41_rateOneAux_eq_density a θ hj k]
  change ((volume:Measure ℝ).withDensity q).map (fun x => s⁻¹*x+c) = _
  rw [show (fun x : ℝ => s⁻¹*x+c) = (fun x => x+c) ∘ (fun x => s⁻¹*x) by rfl,
    ← Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x+c))
      (by fun_prop : Measurable (fun x : ℝ => s⁻¹*x)),
    map_scale_withDensity q hq hs]
  have hQ : Measurable (fun x : ℝ => ENNReal.ofReal s*q (s*x)) := by fun_prop
  rw [map_add_withDensity _ hQ c]
  congr 1
  funext x
  unfold R41_auxPhysicalDensity q
  change ENNReal.ofReal s*ENNReal.ofReal (R36_mixedDensity j k _ _ (s*(x-c))) =
    ENNReal.ofReal (s*R36_mixedDensity j k _ _ (s*(x-b+(t:ℝ)*saddleMean a θ)))
  rw [← ENNReal.ofReal_mul hs.le]
  congr 3
  unfold c
  ring

theorem R41_auxPhysicalDensity_fourier (a θ b : ℝ) (hθ : θ < 1) (k t : ℕ) (v : ℝ) :
    𝓕 (fun x : ℝ => (R41_auxPhysicalDensity a θ (k+2) (k+1) t b x:ℂ)) v =
      let u := -2*Real.pi*v
      (R41_trueCenteredFactor a θ u)^(k+1)*(R41_expPole u θ)^2 *
        Complex.exp ((u:ℂ)*((b+((k+1:ℕ):ℝ)*saddleMean a θ-(t:ℝ)*saddleMean a θ):ℂ)*Complex.I) := by
  rw [density_charFun (R41_auxPhysicalDensity_continuous a θ (k+2) (k+1) t b).measurable
    (R41_auxPhysicalDensity_nonneg a θ hθ (k+2) (k+1) t b) v,
    ← R41_auxPhysicalDensity_law a θ hθ (by omega : 0 < k+2) (k+1) t b]
  exact R41_aux_extra_gamma_char a θ _ b hθ k t

#print axioms R41_auxPhysicalDensity_law
#print axioms R41_auxPhysicalDensity_fourier
end StrongMaximalEndpoint
