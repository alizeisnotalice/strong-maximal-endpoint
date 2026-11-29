import StrongMaximal.TiltedDerivativeInversion

namespace StrongMaximalEndpoint
open MeasureTheory Set
open scoped ENNReal

noncomputable def actualCenteredTiltedDensity (a θ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  let s := tiltedStandardDeviation a θ (k+1)
  s⁻¹*actualTiltedStandardizedDensity a θ k (x/s)

theorem centeredTiltedSum_actual_density (a θ : ℝ) {k : ℕ} (hk : 0 < k) (hθ : θ < 1) :
    centeredTiltedSum a θ (k+1) =
      (volume:Measure ℝ).withDensity (fun x => ENNReal.ofReal (actualCenteredTiltedDensity a θ k x)) := by
  let s := tiltedStandardDeviation a θ (k+1)
  let g := actualTiltedStandardizedDensity a θ k
  let q := fun x => ENNReal.ofReal (g x)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) hθ
  have hq : Measurable q := (actualTiltedStandardizedDensity_continuous a θ hk).measurable.ennreal_ofReal
  have he : (standardizedTiltedSum a θ (k+1)).map (fun x => s*x) =
      centeredTiltedSum a θ (k+1) := by
    unfold standardizedTiltedSum
    change (((centeredTiltedSum a θ (k+1)).map (fun x => s⁻¹*x)).map (fun x => s*x)) = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rw [show (fun x => s*x) ∘ (fun x => s⁻¹*x) = id by
      funext x; simp only [Function.comp_apply, id_eq, ← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul],
      Measure.map_id]
  rw [← he, standardizedTiltedSum_actual_density a θ hk hθ]
  change ((volume:Measure ℝ).withDensity q).map (fun x => s*x) = _
  rw [show (fun x => s*x) = (fun x => (s⁻¹)⁻¹*x) by simp,
    map_scale_withDensity q hq (inv_pos.mpr hs)]
  congr 1
  funext x
  unfold actualCenteredTiltedDensity q
  change ENNReal.ofReal s⁻¹ * ENNReal.ofReal (g (s⁻¹*x)) =
    ENNReal.ofReal (s⁻¹*g (x/s))
  rw [ENNReal.ofReal_mul (inv_pos.mpr hs).le, show x/s=s⁻¹*x by ring]

/-- The same bound in physical spatial units: density contributes s⁻¹
and its derivative contributes another s⁻¹. -/
theorem actualCenteredTiltedDensity_deriv_error (a θ : ℝ) (m : ℕ)
    (ha : |a| ≤ 3) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1/12) (x : ℝ) :
    let n := m+3
    let L := numericTiltedCutoff n
    let s := tiltedStandardDeviation a θ n
    let f := fun x => actualCenteredTiltedDensity a θ (m+2) x -
      s⁻¹*edgeRef (tiltedSkewness a θ n) (x/s)
    DifferentiableAt ℝ f x ∧ |deriv f x| ≤
      (40000/(n:ℝ)+52*Real.exp (-L^2/52)+2*(1/Real.sqrt 2)^m*s^2+
        1156*Real.exp (-L^2/4))/(2*Real.pi*s^2) := by
  let n := m+3
  let s := tiltedStandardDeviation a θ n
  let L := numericTiltedCutoff n
  let f := fun x => actualTiltedStandardizedDensity a θ (m+2) x -
    edgeRef (tiltedSkewness a θ n) x
  let g := fun x => actualCenteredTiltedDensity a θ (m+2) x -
    s⁻¹*edgeRef (tiltedSkewness a θ n) (x/s)
  have hs : 0 < s := tiltedStandardDeviation_pos a θ (by omega) (by linarith)
  obtain ⟨hd,hb⟩ := actualTiltedDensity_deriv_error a θ m ha hθ0 hθ (x/s)
  have hdiv : HasDerivAt (fun x : ℝ => x/s) s⁻¹ x := by
    convert (hasDerivAt_id x).div_const s using 1 <;> simp [one_div]
  have hs' := hd.hasDerivAt
  have H : HasDerivAt g (s⁻¹*(deriv f (x/s)*s⁻¹)) x := by
    have he : g = fun x : ℝ => s⁻¹*f (x/s) := by
      funext x
      unfold f g actualCenteredTiltedDensity
      change s⁻¹*actualTiltedStandardizedDensity a θ (m+2) (x/s)-
        s⁻¹*edgeRef (tiltedSkewness a θ n) (x/s) = _
      ring
    rw [he]
    exact (hs'.comp x hdiv).const_mul _
  change DifferentiableAt ℝ g x ∧ |deriv g x| ≤ _
  refine ⟨H.differentiableAt,?_⟩
  rw [H.deriv, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  have hb' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (inv_pos.mpr hs).le) (inv_pos.mpr hs).le
  refine hb'.trans_eq ?_
  change s⁻¹*(((_ : ℝ)/(2*Real.pi))*s⁻¹) = _ / (2*Real.pi*s^2)
  field_simp [hs.ne', Real.pi_ne_zero]

#print axioms centeredTiltedSum_actual_density
#print axioms actualCenteredTiltedDensity_deriv_error
end StrongMaximalEndpoint
