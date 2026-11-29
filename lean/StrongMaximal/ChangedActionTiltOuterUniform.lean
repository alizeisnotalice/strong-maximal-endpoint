import StrongMaximal.ChangedActionTiltOuterPhase
import Mathlib.Data.Nat.Choose.Sum

namespace StrongMaximalEndpoint
open Set Filter Complex
open scoped Topology ContDiff

theorem R41_iteratedDeriv_mul_budget {f g : ℝ→ℂ} {x A B : ℝ} (j : ℕ)
    (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x)
    (hA : 0≤A) (_hB : 0≤B)
    (hAf : ∀ k≤j, ‖iteratedDeriv k f x‖≤A)
    (hBg : ∀ k≤j, ‖iteratedDeriv k g x‖≤B) :
    ‖iteratedDeriv j (f*g) x‖≤(2:ℝ)^j*A*B := by
  rw [iteratedDeriv_mul hf hg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*A*B := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i≤j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hAf i hi') (by positivity))
        (hBg (j-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl

theorem R41_outerPole_contDiff {u : ℝ} (hu : u≠0) :
    ContDiff ℝ ⊤ (R41_expPole u) := by
  let Z := fun θ : ℝ => (θ:ℂ)
  have hz : ContDiff ℝ ⊤ Z := Complex.ofRealCLM.contDiff
  have hn : ContDiff ℝ ⊤ (fun θ : ℝ => 1-Z θ) := contDiff_const.sub hz
  have hd : ContDiff ℝ ⊤ (R41_outerDen u) := hn.sub contDiff_const
  have hi := hd.inv (R41_outerDen_ne hu)
  change ContDiff ℝ ⊤ (fun θ => (1-Z θ)/R41_outerDen u θ)
  simp only [div_eq_mul_inv]
  exact hn.mul hi

theorem R41_outerBern_contDiff (a u : ℝ) :
    ContDiff ℝ ⊤ (R41_outerBern a u) := by
  have h := Complex.ofRealCLM.contDiff.comp (R41_tiltedActionP_contDiff a)
  exact contDiff_const.add (h.mul contDiff_const)

theorem R41_outerPhase_contDiffAt (a u θ : ℝ) (hθ : θ<1) :
    ContDiffAt ℝ ⊤ (R41_outerPhase a u) θ := by
  let L := fun t : ℝ => (a,(t,(0:ℝ)))
  have hL : ContDiffAt ℝ ⊤ L θ := by unfold L; fun_prop
  have hv := (R41_joint_spectral_base (a,(θ,0)) hθ).2.2.1
  have hy' : ContDiffAt ℝ ⊤ ((fun v : R41_SpectralPoint => saddleMean v.1 v.2.1) ∘ L) θ :=
    hv.comp θ hL
  have hy : ContDiffAt ℝ ⊤ (saddleMean a) θ := hy'
  have hc : ContDiff ℝ ⊤ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  have hY : ContDiffAt ℝ ⊤ ((fun x : ℝ => (x:ℂ)) ∘ saddleMean a) θ :=
    hc.contDiffAt.comp θ hy
  exact (hY.neg.mul contDiffAt_const).cexp

/-- True single-increment characteristic factor at high frequency:
all required tilt derivatives retain one inverse-frequency factor. -/
theorem R41_trueCenteredFactor_outer_eta_all :
    ∃ C : ℝ, 1≤C ∧ ∀ (a θ u : ℝ) (j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → 1≤|u| → j≤3 →
      ‖iteratedDeriv j (fun η => R41_trueCenteredFactor a η u) θ‖≤C*(1+|u|)^3/|u| := by
  obtain ⟨B,hB,hBern⟩ := R41_outerBern_bound
  obtain ⟨D,hD,hPhase⟩ := R41_outerPhase_bound
  let C := 384*B*D
  have hB0 : 0≤B := by linarith
  have hD0 : 0≤D := by linarith
  have hC : 1≤C := by
    unfold C
    have h := mul_le_mul hB hD zero_le_one hB0
    nlinarith only [h]
  refine ⟨C,hC,?_⟩
  intro a θ u j ha hθ0 hθ1 hu hj
  have hθ : θ<1 := hθ1.trans_lt (by norm_num)
  have hu0 : 0 < |u| := by linarith
  have hun := abs_pos.mp hu0
  let P := R41_expPole u
  let Q := R41_outerBern a u
  let E := R41_outerPhase a u
  let U := 6/|u|
  let V := D*(1+|u|)^3
  have hU0 : 0≤U := by unfold U; positivity
  have hV0 : 0≤V := by unfold V; positivity
  have hP := (R41_outerPole_contDiff hun).contDiffAt (x:=θ)
  have hQ := (R41_outerBern_contDiff a u).contDiffAt (x:=θ)
  have hE := R41_outerPhase_contDiffAt a u θ hθ
  have hU (k : ℕ) (hk : k≤3) : ‖iteratedDeriv k P θ‖≤U := by
    cases k with
    | zero =>
      rw [iteratedDeriv_zero]
      have h := R41_outerPole_value_bound hu hθ0 hθ
      unfold U
      rw [← one_div] at h
      exact h.trans (div_le_div_of_nonneg_right (by norm_num) hu0.le)
    | succ k =>
      have h := R41_outerPole_derivative_bound (θ:=θ) hu k
      have hc : ((k+1).factorial:ℝ)≤6 := by
        have hk' : k≤2 := by omega
        interval_cases k <;> norm_num [Nat.factorial]
      unfold U
      rw [div_eq_mul_inv]
      exact h.trans (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hu0.le))
  have hPE (k : ℕ) (hk : k≤j) : ‖iteratedDeriv k (P*Q) θ‖≤8*U*B := by
    have hc := R41_iteratedDeriv_mul_budget k (hP.of_le le_top) (hQ.of_le le_top) hU0 hB0
      (fun i hi=>hU i (hi.trans (hk.trans hj)))
      (fun i hi=>hBern a θ u i ha hθ0 hθ1 (hi.trans (hk.trans hj)))
    refine hc.trans ?_
    have h2 : (2:ℝ)^k≤8 := (pow_le_pow_right₀ (by norm_num) (hk.trans hj)).trans_eq (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hU0) hB0
  have H := R41_iteratedDeriv_mul_budget j ((hP.mul hQ).of_le le_top) (hE.of_le le_top)
    (by positivity : 0≤8*U*B) hV0 hPE
    (fun k hk=>hPhase a θ u k ha hθ0 hθ1 (hk.trans hj))
  have h2 : (2:ℝ)^j≤8 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
  have h := H.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h2 (by positivity)) hV0)
  have he : (fun η => R41_trueCenteredFactor a η u) =ᶠ[𝓝 θ] (P*Q*E) := by
    filter_upwards [gt_mem_nhds hθ] with t ht
    exact R41_trueCenteredFactor_outer_factors a t u ht
  rw [he.iteratedDeriv_eq j]
  convert h using 1
  unfold C U V
  ring

#print axioms R41_iteratedDeriv_mul_budget
#print axioms R41_trueCenteredFactor_outer_eta_all
end StrongMaximalEndpoint
