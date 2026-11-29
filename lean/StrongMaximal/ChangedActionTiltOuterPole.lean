import StrongMaximal.ChangedActionTiltGaussianScale

namespace StrongMaximalEndpoint
open Complex MeasureTheory ProbabilityTheory

noncomputable def R41_outerDen (u θ : ℝ) : ℂ := 1-(θ:ℂ)-(u:ℂ)*Complex.I
noncomputable def R41_expPole (u θ : ℝ) : ℂ := (1-(θ:ℂ))/R41_outerDen u θ
noncomputable def R41_expPoleTail (u : ℝ) (j : ℕ) (θ : ℝ) : ℂ :=
  (j.factorial:ℂ)*((u:ℂ)*Complex.I)*(R41_outerDen u θ)⁻¹^(j+1)

theorem R41_outerDen_norm_ge (u θ : ℝ) :
    |u|≤‖R41_outerDen u θ‖ := by
  simpa [R41_outerDen,Complex.mul_im] using Complex.abs_im_le_norm (R41_outerDen u θ)

theorem R41_outerDen_ne {u : ℝ} (hu : u≠0) (θ : ℝ) :
    R41_outerDen u θ≠0 := by
  intro he
  have h := R41_outerDen_norm_ge u θ
  rw [he,norm_zero] at h
  exact ((abs_pos.mpr hu).not_ge) h

theorem R41_outerDen_inv_hasDerivAt {u : ℝ} (hu : u≠0) (θ : ℝ) :
    HasDerivAt (fun t => (R41_outerDen u t)⁻¹) ((R41_outerDen u θ)⁻¹^2) θ := by
  have hD : HasDerivAt (R41_outerDen u) (-1:ℂ) θ := by
    have h := (((hasDerivAt_id θ).ofReal_comp).const_sub 1).sub_const ((u:ℂ)*Complex.I)
    change HasDerivAt (fun t : ℝ => 1-(t:ℂ)-(u:ℂ)*Complex.I) (-1:ℂ) θ
    simpa only [id_eq,Complex.ofReal_one] using h
  have h := hD.inv (R41_outerDen_ne hu θ)
  convert h using 1
  simp only [neg_neg,one_div,inv_pow]

theorem R41_expPoleTail_hasDerivAt {u : ℝ} (hu : u≠0) (j : ℕ) (θ : ℝ) :
    HasDerivAt (R41_expPoleTail u j) (R41_expPoleTail u (j+1) θ) θ := by
  have h := ((R41_outerDen_inv_hasDerivAt hu θ).pow (j+1)).const_mul
    ((j.factorial:ℂ)*((u:ℂ)*Complex.I))
  convert h using 1
  · rfl
  · unfold R41_expPoleTail
    simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    rw [show j+1+1=j+2 by omega,pow_add]
    ring

theorem R41_expPole_eq_one_add_tail {u : ℝ} (hu : u≠0) :
    R41_expPole u = fun θ => 1+R41_expPoleTail u 0 θ := by
  funext θ
  unfold R41_expPole R41_expPoleTail
  have hd := R41_outerDen_ne hu θ
  simp only [Nat.factorial_zero,Nat.cast_one,Nat.zero_add,pow_one,one_mul]
  field_simp [hd]
  unfold R41_outerDen
  ring

theorem R41_expPole_deriv_eta {u : ℝ} (hu : u≠0) (j : ℕ) :
    iteratedDeriv (j+1) (R41_expPole u)=R41_expPoleTail u (j+1) := by
  induction j with
  | zero =>
    rw [iteratedDeriv_one,R41_expPole_eq_one_add_tail hu]
    funext θ
    exact ((R41_expPoleTail_hasDerivAt hu 0 θ).const_add 1).deriv
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext θ
    exact (R41_expPoleTail_hasDerivAt hu (j+1) θ).deriv

theorem R41_outerPole_derivative_bound {u θ : ℝ} (hu : 1≤|u|) (j : ℕ) :
    ‖iteratedDeriv (j+1) (R41_expPole u) θ‖ ≤ ((j+1).factorial:ℝ)*|u|⁻¹ := by
  have hu0 : 0 < |u| := by linarith
  have hne := (abs_pos.mp hu0)
  rw [R41_expPole_deriv_eta hne]
  unfold R41_expPoleTail
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Complex.norm_I,mul_one,
    norm_pow,norm_inv]
  have hD : ‖R41_outerDen u θ‖⁻¹≤|u|⁻¹ :=
    by rw [← one_div, ← one_div]
       exact one_div_le_one_div_of_le hu0 (R41_outerDen_norm_ge u θ)
  have hP : |u|⁻¹^(j+1+1)≤|u|⁻¹^2 :=
    pow_le_pow_of_le_one (inv_nonneg.mpr hu0.le) (inv_le_one_of_one_le₀ hu) (by omega)
  calc
    _ ≤ ((j+1).factorial:ℝ)*|u| *|u|⁻¹^2 := by
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hD _).trans hP) (by positivity)
    _ = _ := by field_simp [hu0.ne']

theorem R41_outerPole_value_bound {u θ : ℝ} (hu : 1≤|u|) (hθ0 : 0≤θ) (hθ1 : θ<1) :
    ‖R41_expPole u θ‖≤|u|⁻¹ := by
  unfold R41_expPole
  rw [norm_div,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr hθ1.le),← one_div]
  have h0 : 0 < |u| := by linarith
  apply (div_le_div_iff₀ (h0.trans_le (R41_outerDen_norm_ge u θ)) h0).2
  have h := mul_le_mul_of_nonneg_right (show 1-θ≤1 by linarith) (abs_nonneg u)
  simp only [one_mul] at h ⊢
  exact h.trans (R41_outerDen_norm_ge u θ)

noncomputable def R41_outerPhase (a u θ : ℝ) : ℂ :=
  Complex.exp (-(saddleMean a θ:ℂ)*((u:ℂ)*Complex.I))

noncomputable def R41_outerBern (a u θ : ℝ) : ℂ :=
  1+(tiltedActionP a θ:ℂ)*(Complex.exp ((a:ℂ)*((u:ℂ)*Complex.I))-1)

theorem R41_trueCenteredFactor_outer_factors (a θ u : ℝ) (hθ : θ<1) :
    R41_trueCenteredFactor a θ u = R41_expPole u θ*R41_outerBern a u θ*R41_outerPhase a u θ := by
  rw [← R41_trueCenteredFactor_eq_charFun a θ u hθ, centeredTiltedSum_charFun a θ u hθ 1,
    tiltedIncrement_charFun a θ u hθ]
  simp only [pow_one,Nat.cast_one,neg_one_mul,R41_expPole,R41_outerDen,R41_outerBern,R41_outerPhase]
  push_cast
  rw [show (u:ℂ)*(a:ℂ)*Complex.I = (a:ℂ)*((u:ℂ)*Complex.I) by ring,
    show (u:ℂ)*(-(saddleMean a θ:ℂ))*Complex.I = -(saddleMean a θ:ℂ)*((u:ℂ)*Complex.I) by ring]
  ring

#print axioms R41_trueCenteredFactor_outer_factors
#print axioms R41_outerPole_value_bound
#print axioms R41_expPole_deriv_eta
#print axioms R41_outerPole_derivative_bound
end StrongMaximalEndpoint
