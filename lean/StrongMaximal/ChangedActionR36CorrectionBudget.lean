import StrongMaximal.ChangedActionR36PhysicalAuxJet
import StrongMaximal.ChangedActionR36PotentialDerivative
import StrongMaximal.ChangedActionR36PayoffDerivatives
import StrongMaximal.ChangedActionR36ActionCancellation

namespace StrongMaximalEndpoint

theorem R36_exp_cancellation_coefficient {w : ℝ} (hw : 0 ≤ w) :
    |Real.exp w*(1-w)-1|≤Real.exp w*w^2 := by
  have h₀ := Real.add_one_le_exp (-w)
  rw [Real.exp_neg] at h₀
  have h₁ := mul_le_mul_of_nonneg_left h₀ (Real.exp_nonneg w)
  rw [mul_inv_cancel₀ (Real.exp_pos w).ne'] at h₁
  have hA : Real.exp w*(1-w)≤1 := by nlinarith only [h₁]
  rw [abs_of_nonpos (sub_nonpos.mpr hA)]
  have hB : Real.exp w-1≤w*Real.exp w := by nlinarith only [h₁]
  have hC := mul_le_mul_of_nonneg_left hB hw
  nlinarith only [hC,Real.add_one_le_exp w]

theorem R36_actual_potential_globally_differentiable (a ℓ α : ℝ) (s : ℕ→ℝ)
    (ha : 0 ≤ a) (ha' : |a|≤3) (n : ℕ) (hn : 0<n) :
    Differentiable ℝ (R41_poissonPotential a ℓ α s (n+16)) := by
  intro x
  let t := n+16
  let y := (t:ℝ)*saddleMean a 0
  let w := y-x
  have ha₀ : |(1-(0:ℝ))*a|≤3 := by simpa only [sub_zero,one_mul] using ha'
  have hp : n+13+3=t := by unfold t; omega
  obtain ⟨hf,_⟩ := R36_signed_shifted_density_derivative a 0 (p:=n+13) (by omega) ha₀ (by norm_num) w
  simp only [hp] at hf
  change DifferentiableAt ℝ (R41_referenceDensity a t) (y-w) at hf
  rw [show y-w=x by unfold w; ring] at hf
  obtain ⟨C₀,C₁,h₀,h₁,hG⟩ := R36_physical_auxiliary_jet
  obtain ⟨_,hg,_⟩ := hG a 0 (-w) n ha₀ (by norm_num) hn
  change DifferentiableAt ℝ (R36_actualPairFullDensity a (n+13)) (y+(-w)) at hg
  rw [show y+(-w)=x by unfold w; ring] at hg
  exact (R36_actual_potential_first a ℓ α s ha (n+13) x hf hg).differentiableAt

/-- Absence of a linear-in-phase coefficient on the reference derivative.
The remaining second spatial derivative obligation is explicitly on U. -/
theorem R36_actual_correction_jet_budget (a μ ℓ α : ℝ) (s : ℕ→ℝ) {N : ℕ}
    (hN : 0<N) (ha : 0 ≤ a) (ha' : |a|≤3) (hμ : μ=1+Real.exp (-μ))
    (n : ℕ) (hn : 0<n) (x W : ℝ) :
    let t := n+16
    let v := fun x => (referencePayoff a N t x).toReal
    let U := R41_poissonPotential a ℓ α s t
    let F := R36_nonlinearCorrection a ℓ α s N t
    let w := fun x => U x/v x
    0 ≤ w x → w x≤W →
    |deriv F x|≤Real.exp W*(W^2*|deriv v x|+|deriv U x|) ∧
    (∀ ddU, HasDerivAt (deriv U) ddU x →
      ∃ ddF, HasDerivAt (deriv F) ddF x ∧
       |ddF|≤Real.exp W*(W^2*|deriv (deriv v) x|+|ddU|+v x*(deriv w x)^2)) := by
  intro t v U F w hw hW
  have hW₀ : 0 ≤ W := hw.trans hW
  have hv (r : ℝ) : 0 < v r := (R36_reference_toReal_finite a hN t r).1
  have hv₁ (r : ℝ) : HasDerivAt v (deriv v r) r :=
    (R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) r).1.differentiableAt.hasDerivAt
  have hv₂ : HasDerivAt (deriv v) (deriv (deriv v) x) x :=
    (R36_reference_actual_derivatives a μ ha hμ hN (t:=t) (by unfold t; omega) x).2.differentiableAt.hasDerivAt
  have hU₁ (r : ℝ) : HasDerivAt U (deriv U r) r :=
    (R36_actual_potential_globally_differentiable a ℓ α s ha ha' n hn r).hasDerivAt
  have he : F=(fun r => R36_exponentiated v U r-v r) := rfl
  have hp := Real.exp_le_exp.mpr hW
  have hq : (w x)^2≤W^2 := pow_le_pow_left₀ hw hW 2
  have hC : |Real.exp (w x)*(1-w x)-1|≤Real.exp W*W^2 :=
    (R36_exp_cancellation_coefficient hw).trans (mul_le_mul hp hq (sq_nonneg _) (Real.exp_nonneg _))
  constructor
  · have hd := R36_correction_jet_first v U x _ _ (hv x).ne' (hv₁ x) (hU₁ x)
    rw [he,hd.deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (Real.exp (w x)),abs_of_nonneg (Real.exp_nonneg _)]
    have h₁ := mul_le_mul_of_nonneg_right hC (abs_nonneg (deriv v x))
    have h₂ := mul_le_mul_of_nonneg_right hp (abs_nonneg (deriv U x))
    nlinarith only [h₁,h₂]
  intro ddU hU₂
  let P := Real.exp (w x)*(1-w x)-1
  let d := P*deriv (deriv v) x+Real.exp (w x)*(ddU+v x*(deriv w x)^2)
  have hD := R36_exp_jet_second v U (deriv v) (deriv U) x _ ddU
    (fun x => (hv x).ne') hv₁ hU₁ hv₂ hU₂
  have hF₁ : deriv F=(fun y => deriv (R36_exponentiated v U) y-deriv v y) := by
    funext y
    rw [he]
    exact (((R36_exp_jet_first v U y _ _ (hv y).ne' (hv₁ y) (hU₁ y)).differentiableAt.hasDerivAt).sub
      (hv₁ y)).deriv
  have hd : HasDerivAt (deriv F) d x := by
    rw [hF₁]
    have H := hD.sub hv₂
    convert H using 1
    unfold d P w
    ring
  refine ⟨d,hd,?_⟩
  unfold d
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (Real.exp (w x)),abs_of_nonneg (Real.exp_nonneg _)]
  have h₁ := mul_le_mul_of_nonneg_right hC (abs_nonneg (deriv (deriv v) x))
  have h₂ : |ddU+v x*(deriv w x)^2|≤|ddU|+v x*(deriv w x)^2 := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_of_nonneg (mul_nonneg (hv x).le (sq_nonneg _))]
  have h₃ := mul_le_mul h₂ hp (Real.exp_nonneg _) (by positivity [hv x])
  nlinarith only [h₁,h₃]

#print axioms R36_exp_cancellation_coefficient
#print axioms R36_actual_correction_jet_budget
end StrongMaximalEndpoint
