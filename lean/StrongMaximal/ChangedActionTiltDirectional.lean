import StrongMaximal.ChangedActionTiltSmooth

namespace StrongMaximalEndpoint
open Set Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def R41_dir (v : E) (f : E → F) (x : E) : F := fderiv ℝ f x v

theorem R41_dir_smooth {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ⊤ f U) (v : E) : ContDiffOn ℝ ⊤ (R41_dir v f) U :=
  (hf.fderiv_of_isOpen hU le_top).clm_apply contDiffOn_const

theorem R41_dir_congr {U : Set E} (hU : IsOpen U) {f g : E → F}
    (h : EqOn f g U) (v : E) : EqOn (R41_dir v f) (R41_dir v g) U := by
  intro x hx
  have hne : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have he : f=ᶠ[𝓝 x]g := hne.mono (fun _ hy => h hy)
  unfold R41_dir
  rw [he.fderiv_eq (𝕜:=ℝ)]

theorem R41_dir_commute {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ⊤ f U) (v w : E) :
    EqOn (R41_dir v (R41_dir w f)) (R41_dir w (R41_dir v f)) U := by
  intro x hx
  have hc : ContDiffAt ℝ ⊤ f x := (hf x hx).contDiffAt (hU.mem_nhds hx)
  have hs := hc.isSymmSndFDerivAt le_top
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((hf.fderiv_of_isOpen hU (m:=⊤) le_top) x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  have he (k j : E) : fderiv ℝ (fun y => fderiv ℝ f y j) x k =
      fderiv ℝ (fderiv ℝ f) x k j := by
    have h := fderiv_clm_apply hd
      (show DifferentiableAt ℝ (fun _ : E=>j) x from differentiableAt_const j)
    rw [h]
    simp
  unfold R41_dir
  rw [he,he,hs v w]

theorem R41_dir_iterate_smooth {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ⊤ f U) (v : E) (j : ℕ) :
    ContDiffOn ℝ ⊤ ((R41_dir v)^[j] f) U := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact R41_dir_smooth hU ih v

theorem R41_dir_iterate_commute {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ⊤ f U) (v w : E) (j : ℕ) :
    EqOn (R41_dir w ((R41_dir v)^[j] f)) ((R41_dir v)^[j] (R41_dir w f)) U := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (R41_dir_commute hU (R41_dir_iterate_smooth hU hf v j) w v).trans
      (R41_dir_congr hU ih v)

theorem R41_affine_line_hasDerivAt (x v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => x+u•v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

theorem R41_dir_iterated_along {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ⊤ f U) (x v : E) (j : ℕ) (t : ℝ) (ht : x+t•v ∈ U) :
    iteratedDeriv j (fun u : ℝ => f (x+u•v)) t =
      ((R41_dir v)^[j] f) (x+t•v) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    let L := fun u : ℝ => x+u•v
    have hL := R41_affine_line_hasDerivAt x v t
    have hN : ∀ᶠ u in 𝓝 t, L u∈U := hL.continuousAt (hU.mem_nhds ht)
    have he : iteratedDeriv j (fun u : ℝ => f (L u)) =ᶠ[𝓝 t]
        (fun u : ℝ => ((R41_dir v)^[j] f) (L u)) :=
      hN.mono (fun u hu => ih u hu)
    have hc : ContDiffAt ℝ ⊤ ((R41_dir v)^[j] f) (L t) :=
      ((R41_dir_iterate_smooth hU hf v j) (L t) ht).contDiffAt (hU.mem_nhds ht)
    have hd := hc.differentiableAt (by simp)
    change iteratedDeriv (j+1) (fun u : ℝ => f (L u)) t = _
    rw [iteratedDeriv_succ,he.deriv_eq,Function.iterate_succ_apply']
    exact (hd.hasFDerivAt.comp_hasDerivAt t hL).deriv

/-- A fixed direction commutes with all iterated derivatives in a second
fixed direction, including order zero. -/
theorem R41_dir_iterates_commute {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ⊤ f U) (v w : E) (j k : ℕ) :
    EqOn ((R41_dir w)^[k] ((R41_dir v)^[j] f))
      ((R41_dir v)^[j] ((R41_dir w)^[k] f)) U := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (R41_dir_congr hU ih w).trans
      (R41_dir_iterate_commute hU (R41_dir_iterate_smooth hU hf w k) v w j)

#print axioms R41_dir_iterated_along
#print axioms R41_dir_iterates_commute
#print axioms R41_dir_iterate_commute
end StrongMaximalEndpoint
