import StrongMaximal.ChangedActionPhaseTaylor

open MeasureTheory Set
namespace StrongMaximalEndpoint

noncomputable def R41_phaseResidual (w : ℝ) : ℝ :=
  w^2*Real.exp (max 0 w)/2

noncomputable def R41_phaseShort (A θ : ℝ) : ℝ → ℝ :=
  (Ici 0).indicator (fun z => (A^2*θ^4*changedActionMomentConst*Real.exp (1/6)/2) *
    Real.exp (-(1/2:ℝ)*z))

noncomputable def R41_phaseLong (t θ B L : ℝ) : ℝ → ℝ :=
  (Ici L).indicator (fun z => (B^2*t^2*θ^6*Real.exp (B*t*θ^3)/2) *
    Real.exp (-(11/12:ℝ)*z))

private theorem phaseIci_exponential (a L : ℝ) (ha : a < 0) :
    Integrable ((Ici L).indicator (fun z : ℝ => Real.exp (a*z))) ∧
    (∫ z, (Ici L).indicator (fun z : ℝ => Real.exp (a*z)) z) = -(Real.exp (a*L))/a := by
  constructor
  · exact ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
      (integrableOn_exp_mul_Ioi ha L)).integrable_indicator measurableSet_Ici
  · rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi ha]

private theorem phaseIci_const_exp (a L K : ℝ) (ha : a < 0) :
    Integrable ((Ici L).indicator (fun z : ℝ => K*Real.exp (a*z))) ∧
    (∫ z, (Ici L).indicator (fun z : ℝ => K*Real.exp (a*z)) z) =
        K*((-(Real.exp (a*L)))/a) := by
  have h : (Ici L).indicator (fun z : ℝ => K*Real.exp (a*z)) =
      fun z => K*(Ici L).indicator (fun w : ℝ => Real.exp (a*w)) z := by
    funext z; by_cases hz : z ∈ Ici L <;> simp [hz]
  rw [h,integral_const_mul,(phaseIci_exponential a L ha).2]
  exact ⟨(phaseIci_exponential a L ha).1.const_mul K,rfl⟩

theorem R41_phaseShort_integral (A θ : ℝ) :
    Integrable (R41_phaseShort A θ) ∧
    (∫ z, R41_phaseShort A θ z) = A^2*θ^4*changedActionMomentConst*Real.exp (1/6) := by
  unfold R41_phaseShort
  have h := phaseIci_const_exp (-(1/2)) 0
    (A^2*θ^4*changedActionMomentConst*Real.exp (1/6)/2) (by norm_num)
  refine ⟨h.1,h.2.trans ?_⟩
  norm_num

theorem R41_phaseLong_integral (t θ B L : ℝ) :
    Integrable (R41_phaseLong t θ B L) ∧
    (∫ z, R41_phaseLong t θ B L z) =
      (6/11)*B^2*(t^2*θ^6*Real.exp (B*t*θ^3-(11/12:ℝ)*L)) := by
  unfold R41_phaseLong
  have h := phaseIci_const_exp (-(11/12)) L
    (B^2*t^2*θ^6*Real.exp (B*t*θ^3)/2) (by norm_num)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [show B*t*θ^3-(11/12:ℝ)*L = B*t*θ^3+(-(11/12:ℝ))*L by ring,Real.exp_add]
  ring

private theorem phaseResidual_le {w U : ℝ} (h : |w| ≤ U) :
    R41_phaseResidual w ≤ U^2*Real.exp U/2 := by
  have hU : 0 ≤ U := (abs_nonneg w).trans h
  have hW : max 0 w ≤ U := max_le hU ((le_abs_self w).trans h)
  have hSq : w^2 ≤ U^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg w) h 2
    rwa [sq_abs] at hh
  unfold R41_phaseResidual
  exact div_le_div_of_nonneg_right
    (mul_le_mul hSq (Real.exp_le_exp.mpr hW) (Real.exp_nonneg _) (sq_nonneg U)) (by norm_num)

theorem R41_phase_envelope_pointwise (t θ A B L : ℝ)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hGate : A*θ^2 ≤ 1/6) (D : ℝ → ℝ)
    (hLocal : ∀ z, 0 ≤ z → z ≤ L → |D z| ≤ A*θ^2*(1+z))
    (hGlobal : ∀ z, 0 ≤ z → |D z| ≤ B*t*θ^3) (z : ℝ) :
    (if 0 ≤ z then Real.exp (-(11/12:ℝ)*z)*R41_phaseResidual (D z) else 0) ≤
      R41_phaseShort A θ z + R41_phaseLong t θ B L z := by
  have hS0 : 0 ≤ R41_phaseShort A θ z := by
    unfold R41_phaseShort
    by_cases hz : z ∈ Ici (0:ℝ)
    · rw [indicator_of_mem hz]
      positivity [changedActionMomentConst_pos]
    · rw [indicator_of_notMem hz]
  have hL0 : 0 ≤ R41_phaseLong t θ B L z := by
    unfold R41_phaseLong
    by_cases hz : z ∈ Ici L
    · rw [indicator_of_mem hz]; positivity
    · rw [indicator_of_notMem hz]
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz]
    by_cases hL : z ≤ L
    · apply le_trans _ (le_add_of_nonneg_right hL0)
      unfold R41_phaseShort
      rw [indicator_of_mem (show z ∈ Ici (0:ℝ) from hz)]
      have h := phaseResidual_le (hLocal z hz hL)
      have hp := changedAction_centered_pow_envelope (y:= -1) (by norm_num) hz 2 (by decide)
      rw [show (-1:ℝ)-z = -(1+z) by ring,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 1+z)] at hp
      have he : Real.exp (A*θ^2*(1+z)) ≤ Real.exp ((1/6:ℝ)*(1+z)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hGate (by linarith))
      have hp' := mul_le_mul hp he (Real.exp_nonneg _) (by positivity [changedActionMomentConst_pos])
      calc
        _ ≤ Real.exp (-(11/12:ℝ)*z)*((A*θ^2*(1+z))^2*Real.exp (A*θ^2*(1+z))/2) :=
          mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
        _ = (A^2*θ^4/2)*Real.exp (-(11/12:ℝ)*z)*((1+z)^2*Real.exp (A*θ^2*(1+z))) := by ring
        _ ≤ (A^2*θ^4/2)*Real.exp (-(11/12:ℝ)*z)*
            ((changedActionMomentConst*Real.exp ((1/4:ℝ)*z))*Real.exp ((1/6:ℝ)*(1+z))) :=
          mul_le_mul_of_nonneg_left hp' (by positivity)
        _ = _ := by
          rw [show (1/6:ℝ)*(1+z)=1/6+(1/6:ℝ)*z by ring, Real.exp_add]
          calc
            _ = (A^2*θ^4*changedActionMomentConst*Real.exp (1/6)/2)*
                 (Real.exp (-(11/12:ℝ)*z)*Real.exp ((1/4:ℝ)*z)*Real.exp ((1/6:ℝ)*z)) := by ring
            _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 2; ring
    · apply le_trans _ (le_add_of_nonneg_left hS0)
      unfold R41_phaseLong
      rw [indicator_of_mem (show z ∈ Ici L from (lt_of_not_ge hL).le)]
      calc
        _ ≤ Real.exp (-(11/12:ℝ)*z)*((B*t*θ^3)^2*Real.exp (B*t*θ^3)/2) :=
          mul_le_mul_of_nonneg_left (phaseResidual_le (hGlobal z hz)) (Real.exp_nonneg _)
        _ = _ := by ring
  · simp only [ite_eq_right hz]
    exact add_nonneg hS0 hL0

#print axioms R41_phaseShort_integral
#print axioms R41_phaseLong_integral
#print axioms R41_phase_envelope_pointwise
end StrongMaximalEndpoint
