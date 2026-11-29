import StrongMaximal.ChangedActionDoobMeasure

open MeasureTheory Set
namespace StrongMaximalEndpoint

/-- Derivative estimate on one physical interval suffices for the short jumps:
the whole segment between the two predecessors stays in the interval. -/
theorem R41_phase_physical_short {w : ℝ → ℝ} {r y L A θ : ℝ}
    (hy : 0 ≤ y) (hy5 : y ≤ 5) (hA : 0 ≤ A)
    (hd : ∀ s ∈ Icc (r-max L 5) r, DifferentiableAt ℝ w s)
    (hb : ∀ s ∈ Icc (r-max L 5) r, |deriv w s| ≤ A*θ^2) :
    ∀ z, 0 ≤ z → z ≤ L → |w (r-z)-w (r-y)| ≤ (5*A)*θ^2*(1+z) := by
  intro z hz hL
  have hyI : r-y ∈ Icc (r-max L 5) r := by
    refine ⟨sub_le_sub_left (hy5.trans (le_max_right _ _)) _,sub_le_self _ hy⟩
  have hzI : r-z ∈ Icc (r-max L 5) r := by
    exact ⟨sub_le_sub_left (hL.trans (le_max_left _ _)) _,sub_le_self _ hz⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hd
    (fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs) (convex_Icc _ _) hyI hzI
  simp only [Real.norm_eq_abs] at h
  refine h.trans ?_
  have hab : |(r-z)-(r-y)| ≤ 5*(1+z) := by
    rw [show (r-z)-(r-y)=y-z by ring]
    refine (abs_sub y z).trans ?_
    rw [abs_of_nonneg hy,abs_of_nonneg hz]
    linarith
  calc
    _ ≤ (A*θ^2)*(5*(1+z)) := mul_le_mul_of_nonneg_left hab (by positivity)
    _ = _ := by ring

/-- The nonnegative phase and its uniform predecessor bound immediately give
the long-jump oscillation with no extra factor of two. -/
theorem R41_phase_physical_global {w : ℝ → ℝ} {r y U : ℝ}
    (hy : 0 ≤ y) (hg : ∀ s ≤ r, 0 ≤ w s ∧ w s ≤ U) :
    ∀ z, 0 ≤ z → |w (r-z)-w (r-y)| ≤ U := by
  intro z hz
  obtain ⟨hY,hY'⟩ := hg (r-y) (sub_le_self _ hy)
  obtain ⟨hZ,hZ'⟩ := hg (r-z) (sub_le_self _ hz)
  apply abs_le.mpr
  constructor <;> linarith

/-- Interface for the physical phase in R41 §5. Proof of its actual
derivative and global predecessor estimates is not claimed here. -/
theorem R41_phase_log_defect_of_physical_bounds (a c θ A B ell : ℝ) {N p : ℕ}
    (hN : 0 < N) (hp : 9 ≤ p)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/12) (ha : 0 ≤ a) (ha3 : a ≤ 3) (hc : 0 ≤ c)
    (hCut : (16:ℝ)^6 ≤ ((p+4:ℕ):ℝ))
    (hSkew : (43:ℝ)^2 ≤ ((p+4:ℕ):ℝ))
    (hErr : R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((p+4:ℕ):ℝ))
    (hWidth : 4 ≤ ((p+4:ℕ):ℝ)*θ^2)
    (hsize : 96*R41_payoffConst*changedActionMomentConst ≤ ((p+3:ℕ):ℝ)*θ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hell : 0 < ell)
    (hShort : (5*A)*θ^2 ≤ 1/6) (hLong : B*θ^2 ≤ ((11/12:ℝ)*ell)/2)
    (w : ℝ → ℝ) (hW : Measurable w) :
    let t := p+3
    let r := ((t+1:ℕ):ℝ)*saddleMean a θ
    let νlaw := R41_payoffDoob a c N t r
    (∀ s ∈ Icc (r-max (ell*(t:ℝ)*θ) 5) r, DifferentiableAt ℝ w s) →
    (∀ s ∈ Icc (r-max (ell*(t:ℝ)*θ) 5) r, |deriv w s| ≤ A*θ^2) →
    (∀ s ≤ r, 0 ≤ w s ∧ w s ≤ B*(t:ℝ)*θ^3) →
    Real.log (∫ z, Real.exp (w (r-z)) ∂νlaw) - (∫ z, w (r-z) ∂νlaw) ≤
      ((4*(R41_densityConst 0/R41_floorConst))*
        ((5*A)^2*changedActionMomentConst*Real.exp (1/6)+(6/11)*B^2*(8/((11/12:ℝ)*ell)^2)))*θ^4 := by
  let t := p+3
  let y := saddleMean a θ
  let r := ((t+1:ℕ):ℝ)*y
  have hy : 0 ≤ y := by
    unfold y saddleMean
    exact add_nonneg (inv_nonneg.mpr (by linarith)) (mul_nonneg ha (tiltedActionP_nonneg _ _))
  have hy5 : y ≤ 5 := (le_abs_self _).trans (saddleMean_abs_le_five a θ ha ha3 hθ)
  dsimp only
  intro hdiff hderiv hglobal
  have hf : Measurable (fun z => w (r-z)) := hW.comp (by fun_prop)
  exact R41_phase_log_defect_actual_law a c θ (5*A) B ell hN hp hθ0 hθ ha ha3 hc
    hCut hSkew hErr hWidth hsize (by positivity) hB hell hShort hLong (fun z => w (r-z))
    (w (r-y)) hf (R41_phase_physical_short hy hy5 hA hdiff hderiv) (R41_phase_physical_global hy hglobal)

#print axioms R41_phase_log_defect_of_physical_bounds
end StrongMaximalEndpoint
