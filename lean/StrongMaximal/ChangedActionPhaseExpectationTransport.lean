import StrongMaximal.ChangedActionPhaseRemainder

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory
open scoped ContDiff Topology

set_option maxHeartbeats 900000 in
theorem R41_phase_expectation_transport {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {w : ℝ→ℝ} {r y θ T A B M E₁ E₂ : ℝ}
    (hw : Measurable w) (hy : 0≤y) (hy5 : y≤5)
    (hθ : 0<θ) (hT : 0<T) (hWidth : 1≤T*θ^2) (hscale : 20≤T*θ)
    (hA : 0≤A) (hB : 0≤B) (hM : 0≤M)
    (hC : ∀ x∈Icc (r-T*θ/4) r, ContDiffAt ℝ 3 w x ∧
      |deriv w x|≤A*θ^2 ∧ |iteratedDeriv 2 w x|≤A*θ/T ∧ |iteratedDeriv 3 w x|≤A/T^2)
    (hG : ∀ x≤r, 0≤w x ∧ w x≤B*T*θ^3)
    (hμ : ∀ᵐ z ∂μ, 0≤z) (hν : ∀ᵐ z ∂ν, 0≤z)
    (hIμ : Integrable (fun z : ℝ => Real.exp (z/4)) μ)
    (hIν : Integrable (fun z : ℝ => Real.exp (z/4)) ν)
    (hMμ : (∫ z, Real.exp (z/4) ∂μ)≤M)
    (hMν : (∫ z, Real.exp (z/4) ∂ν)≤M)
    (h₁ : |(∫ z,y-z ∂ν)-(∫ z,y-z ∂μ)|≤E₁)
    (h₂ : |(∫ z,(y-z)^2 ∂ν)-(∫ z,(y-z)^2 ∂μ)|≤E₂) :
    |(∫ z,w (r-z) ∂ν)-(∫ z,w (r-z) ∂μ)| ≤
      A*θ^2*E₁+(A*θ/T/2)*E₂+2*R41_phaseRemainderConst A B*M*θ^4 := by
  let b := r-y
  let p := deriv w b
  let q := iteratedDeriv 2 w b/2
  let X := fun z : ℝ => y-z
  let Y := fun z : ℝ => (y-z)^2
  let R := R41_phaseQuadraticRemainder w r y
  let K := R41_phaseRemainderConst A B
  let P := R41_doobMomentPolyConst
  have hK : 0≤K := R41_phaseRemainderConst_nonneg hA hB
  have hP : 0≤P := R41_doobMomentPolyConst_pos.le
  have hb : b∈Icc (r-T*θ/4) r := ⟨by dsimp [b]; linarith,sub_le_self _ hy⟩
  have hp : |p|≤A*θ^2 := (hC b hb).2.1
  have hq : |q|≤A*θ/T/2 := by unfold q; rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]; gcongr; exact (hC b hb).2.2.1
  have hRm : Measurable R := ((hw.comp (by fun_prop : Measurable (fun z : ℝ => r-z))).sub
    (((measurable_const.add (by unfold X; fun_prop : Measurable (fun z => p*X z)))).add
      (by unfold Y; fun_prop : Measurable (fun z => q*Y z))))
  have hR (z : ℝ) (hz : 0≤z) : |R z|≤K*θ^4*Real.exp (z/4) :=
    R41_phase_remainder_exp_bound hy hy5 hθ hT hWidth hscale hA hB hC hG z hz
  have hX (z : ℝ) (hz : 0≤z) : |X z|≤P*Real.exp (z/4) := by
    have h := R41_centered_pow_exp8 (show |y|≤5 by rwa [abs_of_nonneg hy]) hz 1 (by decide)
    rw [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hP)
  have hY (z : ℝ) (hz : 0≤z) : |Y z|≤P*Real.exp (z/4) := by
    have h := R41_centered_pow_exp8 (show |y|≤5 by rwa [abs_of_nonneg hy]) hz 2 (by decide)
    unfold Y
    rw [abs_pow]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hP)
  have hAux (τ : Measure ℝ) [IsProbabilityMeasure τ] (hτ : ∀ᵐ z ∂τ, 0≤z)
      (hI : Integrable (fun z : ℝ => Real.exp (z/4)) τ)
      (hM' : (∫ z,Real.exp (z/4) ∂τ)≤M) :
      (∫ z,w (r-z) ∂τ)=w b+p*(∫ z,X z ∂τ)+q*(∫ z,Y z ∂τ)+(∫ z,R z ∂τ) ∧
      |∫ z,R z ∂τ| ≤ K*θ^4*M := by
    have hInt (F : ℝ→ℝ) (hm : Measurable F) (L : ℝ)
        (hF : ∀ z≥0, |F z|≤L*Real.exp (z/4)) : Integrable F τ := by
      refine (hI.const_mul L).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hτ] with z hz
      rw [Real.norm_eq_abs]
      exact hF z hz
    have hiX := hInt X (by unfold X; fun_prop) P hX
    have hiY := hInt Y (by unfold Y; fun_prop) P hY
    have hiR := hInt R hRm (K*θ^4) hR
    have hiB : Integrable (fun _ : ℝ => w b) τ := integrable_const _
    have e : (fun z => w (r-z)) = ((fun _ : ℝ => w b)+(fun z => p*X z)+(fun z => q*Y z)+R) := by
      funext z
      simp only [Pi.add_apply]
      unfold R R41_phaseQuadraticRemainder X Y b p q
      ring
    constructor
    · have i1 : (∫ z,w b+p*X z ∂τ)=(∫ _ : ℝ,w b ∂τ)+(∫ z,p*X z ∂τ) :=
        integral_add hiB (hiX.const_mul p)
      have i2 : (∫ z,w b+p*X z+q*Y z ∂τ)=(∫ z,w b+p*X z ∂τ)+(∫ z,q*Y z ∂τ) :=
        integral_add (hiB.add (hiX.const_mul p)) (hiY.const_mul q)
      have i3 : (∫ z,w b+p*X z+q*Y z+R z ∂τ)=(∫ z,w b+p*X z+q*Y z ∂τ)+(∫ z,R z ∂τ) :=
        integral_add ((hiB.add (hiX.const_mul p)).add (hiY.const_mul q)) hiR
      calc
        _ = ∫ z,w b+p*X z+q*Y z+R z ∂τ := congrArg (integral τ) e
        _ = _ := by rw [i3,i2,i1,integral_const,integral_const_mul,integral_const_mul]; simp
    · rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hiR.norm (hI.const_mul (K*θ^4))
        (hτ.mono (fun z hz => by change ‖R z‖≤K*θ^4*Real.exp (z/4); rw [Real.norm_eq_abs]; exact hR z hz))).trans ?_)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hM' (by positivity)
  obtain ⟨eμ,bμ⟩ := hAux μ hμ hIμ hMμ
  obtain ⟨eν,bν⟩ := hAux ν hν hIν hMν
  rw [eν,eμ]
  have e : w b+p*(∫ z,X z ∂ν)+q*(∫ z,Y z ∂ν)+(∫ z,R z ∂ν) -
      (w b+p*(∫ z,X z ∂μ)+q*(∫ z,Y z ∂μ)+(∫ z,R z ∂μ)) =
        p*((∫ z,X z ∂ν)-(∫ z,X z ∂μ))+
        q*((∫ z,Y z ∂ν)-(∫ z,Y z ∂μ))+((∫ z,R z ∂ν)-(∫ z,R z ∂μ)) := by ring
  rw [e]
  have a₁ : |p*((∫ z,X z ∂ν)-(∫ z,X z ∂μ))|≤A*θ^2*E₁ := by
    rw [abs_mul]
    exact mul_le_mul hp h₁ (abs_nonneg _) (by positivity)
  have a₂ : |q*((∫ z,Y z ∂ν)-(∫ z,Y z ∂μ))|≤A*θ/T/2*E₂ := by
    rw [abs_mul]
    exact mul_le_mul hq h₂ (abs_nonneg _) (by positivity)
  have a₃ := (abs_sub (∫ z,R z ∂ν) (∫ z,R z ∂μ)).trans (add_le_add bν bμ)
  have H := abs_add_le (p*((∫ z,X z ∂ν)-(∫ z,X z ∂μ))+q*((∫ z,Y z ∂ν)-(∫ z,Y z ∂μ)))
    ((∫ z,R z ∂ν)-(∫ z,R z ∂μ))
  have H' := abs_add_le (p*((∫ z,X z ∂ν)-(∫ z,X z ∂μ)))
    (q*((∫ z,Y z ∂ν)-(∫ z,Y z ∂μ)))
  change _≤A*θ^2*E₁+(A*θ/T/2)*E₂+2*K*M*θ^4
  nlinarith only [H,H',a₁,a₂,a₃]

#print axioms R41_phase_expectation_transport
end StrongMaximalEndpoint
