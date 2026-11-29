import StrongMaximal.ChangedActionR43ActualActionTail
import StrongMaximal.ChangedActionR43EarlyGapActionDerivative
import StrongMaximal.ChangedActionR43WindowTaylor

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter

set_option maxHeartbeats 8500000 in
/-- Integrate a local cubic approximation against every action density.
The tail of the real profile is supplied separately and the Taylor
polynomial's own tail is explicitly restored. -/
theorem R43_action_window_quadratic_moments (F : ℝ→ℝ) (a c L V S D C W : ℝ)
    (ha : |a| ≤ 5) (hc : 0 ≤ c) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hF : Measurable F) (hI : Integrable F (incrementLaw c))
    (hWin : ∀ z≥0, z ≤ L → |F z-V+S*(z-a)-(D/2)*(z-a)^2| ≤ C*|z-a|^3)
    (hTail : |∫ z in Ioi L,F z ∂incrementLaw c| ≤ W) :
    let K := ∫ z,F z ∂incrementLaw c
    let b := actionMean c-a
    |K-(V-b*S+(tiltedVariance c 0+b^2)*D/2)| ≤
      8*C*R41_doobMomentPolyConst+W+
        8*R41_doobMomentPolyConst*(|V|+7*|S|+44*|D|)*Real.exp (-L/8) := by
  intro K b
  let μ := incrementLaw c
  let P := fun z : ℝ => V+(-S)*(z-a)+(D/2)*(z-a)^2
  let R := fun z : ℝ => F z-P z
  let I := Iic L
  let J := Ioi L
  have hIset : MeasurableSet I := measurableSet_Iic
  have hJset : MeasurableSet J := measurableSet_Ioi
  obtain ⟨hSq,hSqVal⟩ := R36_increment_shifted_square c a
  have hAff : (fun z : ℝ => V+(-S)*(z-a))=fun z => (V+S*a)+(-S)*z := by funext z; ring
  have hP₁ : Integrable (fun z : ℝ => V+(-S)*(z-a)) μ := by
    rw [hAff]
    exact (R43_integral_affine c _ _).1
  have hP₂ : Integrable (fun z : ℝ => (D/2)*(z-a)^2) μ := hSq.const_mul _
  have hP : Integrable P μ := hP₁.add hP₂
  have hR : Integrable R μ := hI.sub hP
  have hMean : (∫ z,P z ∂μ)=V-b*S+(tiltedVariance c 0+b^2)*D/2 := by
    have h₁ : (∫ z,V+(-S)*(z-a) ∂μ)=V+S*a+(-S)*actionMean c := by
      change integral μ (fun z : ℝ => V+(-S)*(z-a))=_
      rw [hAff]
      exact (R43_integral_affine c _ _).2
    unfold P
    rw [integral_add hP₁ hP₂,h₁,integral_const_mul,hSqVal]
    unfold b
    ring
  have hTotal : K-(V-b*S+(tiltedVariance c 0+b^2)*D/2)=∫ z,R z ∂μ := by
    rw [← hMean]
    unfold R K
    rw [integral_sub hI hP]
  have hm : Measurable R := hF.sub (by unfold P; fun_prop)
  have hWin' : |∫ z in I,R z ∂μ| ≤ 8*C*R41_doobMomentPolyConst := by
    have hBd (z : ℝ) (hz : 0 ≤ z) :
        |I.indicator R z| ≤ (C*R41_doobMomentPolyConst)*Real.exp ((1/4:ℝ)*z) := by
      by_cases h : z∈I
      · rw [indicator_of_mem h]
        have he : R z=F z-V+S*(z-a)-(D/2)*(z-a)^2 := by unfold R P; ring
        rw [he]
        have h' : z ≤ L := h
        have H := R41_centered_pow_exp8 (y:=a) ha hz 3 (by decide)
        rw [show a-z= -(z-a) by ring,abs_neg] at H
        refine (hWin z hz h').trans ?_
        have hExp : Real.exp (z/8) ≤ Real.exp ((1/4:ℝ)*z) := Real.exp_le_exp.mpr (by linarith only [hz])
        exact (mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left hExp R41_doobMomentPolyConst_pos.le))
          hC).trans_eq (by ring)
      · rw [indicator_of_notMem h,abs_zero]
        positivity [R41_doobMomentPolyConst_pos]
    have H := tiltedIncrement_expGrowth_integral_abs_le c 0 (C*R41_doobMomentPolyConst) hc le_rfl
      (by norm_num) (mul_nonneg hC R41_doobMomentPolyConst_pos.le) (I.indicator R)
      (hm.indicator hIset) hBd
    rw [R41_tiltedIncrement_zero,integral_indicator hIset] at H
    exact H.trans_eq (by ring)
  have hPdom (z : ℝ) (hz : 0 ≤ z) :
      |P z| ≤ (|V|+6*|S|+43*|D|)+(|S|+|D|)*z^2 := by
    have hd : |z-a| ≤ z+5 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg hz]; exact add_le_add le_rfl ha)
    have hdom₁ : |z-a| ≤ 6+z^2 := hd.trans (by nlinarith only [sq_nonneg (z-1/2)])
    have hd₂ := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hd₂
    have hdom₂ : (z-a)^2 ≤ 2*z^2+86 := by
      nlinarith only [hd₂,sq_nonneg (z-5)]
    have hP₀ := (abs_add_le (V+(-S)*(z-a)) ((D/2)*(z-a)^2)).trans
      (add_le_add (abs_add_le V ((-S)*(z-a))) le_rfl)
    rw [abs_mul (-S),abs_neg,abs_mul (D/2),abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),
      abs_of_nonneg (sq_nonneg (z-a))] at hP₀
    have h₁ := mul_le_mul_of_nonneg_left hdom₁ (abs_nonneg S)
    have h₂ := mul_le_mul_of_nonneg_left hdom₂ (show 0 ≤ |D|/2 by positivity)
    exact (show |P z| ≤ _ from hP₀).trans (by nlinarith only [h₁,h₂])
  have hPt := R43_exponential_uniform_action_tail P c L
    (|V|+6*|S|+43*|D|) (|S|+|D|) hc hL (by positivity) (by positivity) hP hPdom
  have hRt : |∫ z in J,R z ∂μ| ≤ W+
      8*R41_doobMomentPolyConst*(|V|+7*|S|+44*|D|)*Real.exp (-L/8) := by
    unfold R
    rw [integral_sub hI.integrableOn hP.integrableOn]
    exact (abs_sub _ _).trans (add_le_add hTail (hPt.trans_eq (by ring)))
  have hIJ : Iᶜ=J := compl_Iic
  rw [hTotal,← integral_add_compl hIset hR,hIJ]
  change |(∫ z in I,R z ∂μ)+(∫ z in J,R z ∂μ)| ≤ _
  exact (abs_add_le _ _).trans ((add_le_add hWin' hRt).trans_eq (by ring))

#print axioms R43_action_window_quadratic_moments
end StrongMaximalEndpoint
