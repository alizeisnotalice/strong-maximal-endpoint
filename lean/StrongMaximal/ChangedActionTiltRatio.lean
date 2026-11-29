import StrongMaximal.ChangedActionTiltNormalize
import StrongMaximal.ChangedActionTiltInvBudget

namespace StrongMaximalEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff

/-- Actual normalized centered density, with a uniform bound for each tilt jet. -/
theorem R41_actual_density_normalized_eta_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a θ : ℝ) (n j : ℕ) (x : ℝ),
      |a| ≤ 3 → 0 < θ → θ < 1/12 → 0 < n → j ≤ 3 →
      (16:ℝ)^6 ≤ ((n+14:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+14:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+14:ℕ):ℝ) →
      ‖iteratedDeriv j (fun η => (actualCenteredTiltedDensity a η (n+13) x:ℂ) /
        (actualCenteredTiltedDensity a η (n+13) 0:ℂ) - 1) θ‖ ≤
        C*(|x|+x^2)/(n:ℝ) := by
  obtain ⟨A,hA,hUpper⟩ := R41_actualCenteredDensity_mixed_direct_bound 0 (by decide)
  obtain ⟨D,hD,hDiff⟩ := R41_actual_density_eta_difference_bound
  let m := halfNormalFloor/28
  let R := max 1 (8*A/m)
  have hm : 0 < m := div_pos halfNormalFloor_pos (by norm_num)
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨8*D*R^3/m,by positivity,?_⟩
  intro a θ n j x ha h0 h1 hn hj hCut hSkew hErr
  let s := Real.sqrt (n:ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs2 : s^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  let f (y η : ℝ) : ℂ := (actualCenteredTiltedDensity a η (n+13) y:ℂ)
  let H := f 0
  let E := fun η => f x η - H η
  have hc : ContDiffAt ℝ 3 H θ := R41_actualDensity_eta_contDiffAt a θ n 0 ha h0 h1
  have hcE : ContDiffAt ℝ 3 E θ :=
    (R41_actualDensity_eta_contDiffAt a θ n x ha h0 h1).sub hc
  have hfloor (η : ℝ) (hη : η∈Ioo (0:ℝ) (1/12)) :
      m/s ≤ actualCenteredTiltedDensity a η (n+13) 0 :=
    R41_actual_center_floor a η n ha hη.1.le hη.2.le hn hCut hSkew hErr
  have hlow : m/s ≤ ‖H θ‖ := by
    change m/s ≤ ‖(actualCenteredTiltedDensity a θ (n+13) 0:ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      ((div_pos hm hs).le.trans (hfloor θ ⟨h0,h1⟩))]
    exact hfloor θ ⟨h0,h1⟩
  have hup (k : ℕ) (hk : k ≤ 3) : ‖iteratedDeriv k H θ‖ ≤ A/s := by
    simpa only [H,f,s,iteratedDeriv_zero,zero_add,pow_one] using hUpper a θ n k 0 ha h0 h1 hn hk
  let I := fun η => (H η)⁻¹
  have hInv (k : ℕ) (hk : k ≤ 3) :
      ‖iteratedDeriv k I θ‖ ≤ R^3*s/m := by
    have h := R41_inverse_jet_budget hc (div_pos hm hs) hlow (div_nonneg hA hs.le) hup k hk
    have e : 8*(A/s)/(m/s) = 8*A/m := by field_simp
    rw [e] at h
    refine h.trans ?_
    rw [show (max 1 (8*A/m))^k/(m/s)=R^k*s/m by unfold R; field_simp]
    gcongr
  have hI : ContDiffAt ℝ 3 I θ := hc.inv (norm_pos_iff.mp ((div_pos hm hs).trans_le hlow))
  have hcj : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have hC := R41_iteratedDeriv_mul_budget j (hcE.of_le hcj) (hI.of_le hcj)
      (show 0 ≤ D*(|x|+x^2)/s^3 by positivity) (show 0 ≤ R^3*s/m by positivity)
      (fun k hk => hDiff a θ n k x ha h0 h1 hn (hk.trans hj))
      (fun k hk => hInv k (hk.trans hj))
  have HH : ∀ᶠ η in 𝓝 θ, η∈Ioo (0:ℝ) (1/12) := Ioo_mem_nhds h0 h1
  have e : (fun η => f x η / H η - 1) =ᶠ[𝓝 θ] E*I := by
    filter_upwards [HH] with η hη
    have hp : 0 < actualCenteredTiltedDensity a η (n+13) 0 :=
      (div_pos hm hs).trans_le (hfloor η hη)
    have hnz : H η ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    change f x η / H η - 1 = (f x η - H η)*(H η)⁻¹
    field_simp
  change ‖iteratedDeriv j (fun η => f x η / H η - 1) θ‖ ≤ _
  rw [e.iteratedDeriv_eq]
  refine hC.trans ?_
  calc
    _ ≤ 8*(D*(|x|+x^2)/s^3)*(R^3*s/m) := by
      have hp : (2:ℝ)^j ≤ 8 := by interval_cases j <;> norm_num
      gcongr
    _ = _ := by rw [← hs2]; field_simp

#print axioms R41_actual_density_normalized_eta_bound
end StrongMaximalEndpoint
