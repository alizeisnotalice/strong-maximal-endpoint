import StrongMaximal.ChangedActionTiltJointAction

namespace StrongMaximalEndpoint
open Complex Set Filter
open scoped ContDiff Topology

def R41_etaDir : R41_SpectralPoint := (0,(1,0))
def R41_freqDir : R41_SpectralPoint := (0,(0,1))
noncomputable def R41_factorDifference (x : R41_SpectralPoint) : ℂ :=
  R41_trueCenteredFactor x.1 x.2.1 x.2.2-R41_gaussianFactor x.1 x.2.1 x.2.2

theorem R41_factorDifference_smooth : ContDiffOn ℝ ⊤ R41_factorDifference R41_jointDomain :=
  R41_trueCenteredFactor_joint_smooth.sub R41_gaussianFactor_joint_smooth

theorem R41_freq_dir_slice {F : R41_SpectralPoint → ℂ}
    (hF : ContDiffOn ℝ ⊤ F R41_jointDomain) (a θ u : ℝ) (hθ : θ<1) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => F (a,(θ,x))) u =
      ((R41_dir R41_freqDir)^[k] F) (a,(θ,u)) := by
  have hx : (a,(θ,0))+u•R41_freqDir ∈ R41_jointDomain := by
    simpa [R41_jointDomain,R41_freqDir] using hθ
  simpa [R41_freqDir] using
    R41_dir_iterated_along R41_jointDomain_open hF (a,(θ,0)) R41_freqDir k u hx

theorem R41_eta_dir_slice {F : R41_SpectralPoint → ℂ}
    (hF : ContDiffOn ℝ ⊤ F R41_jointDomain) (a θ u : ℝ) (hθ : θ<1) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => F (a,(x,u))) θ =
      ((R41_dir R41_etaDir)^[k] F) (a,(θ,u)) := by
  have hx : (a,(0,u))+θ•R41_etaDir ∈ R41_jointDomain := by
    simpa [R41_jointDomain,R41_etaDir] using hθ
  simpa [R41_etaDir] using
    R41_dir_iterated_along R41_jointDomain_open hF (a,(0,u)) R41_etaDir k θ hx

theorem R41_factorDifference_freq_zero (a θ : ℝ) (hθ : θ<1) (k : ℕ) (hk : k≤2) :
    ((R41_dir R41_freqDir)^[k] R41_factorDifference) (a,(θ,0)) = 0 := by
  rw [← R41_freq_dir_slice R41_factorDifference_smooth a θ 0 hθ k]
  let d1 := fun u => R41_trueCenteredFactorD1 a θ u-R41_gaussianFactorD1 a θ u
  let d2 := fun u => R41_trueCenteredFactorD2 a θ u-R41_gaussianFactorD2 a θ u
  have h1 (u : ℝ) : HasDerivAt (fun x : ℝ => R41_factorDifference (a,(θ,x))) (d1 u) u :=
    (R41_trueCenteredFactor_hasDerivAt a θ u).sub (R41_gaussianFactor_hasDerivAt a θ u)
  have h2 (u : ℝ) : HasDerivAt d1 (d2 u) u :=
    (R41_trueCenteredFactorD1_hasDerivAt a θ u).sub (R41_gaussianFactorD1_hasDerivAt a θ u)
  interval_cases k
  · rw [iteratedDeriv_zero]
    unfold R41_factorDifference
    rw [congrFun (R41_frequency_zero_match a).1 θ,sub_self]
  · rw [iteratedDeriv_one,(h1 0).deriv]
    unfold d1
    rw [congrFun (R41_frequency_zero_match a).2.1 θ,sub_self]
  · change iteratedDeriv (1+1) (fun x : ℝ => R41_factorDifference (a,(θ,x))) 0=0
    rw [iteratedDeriv_succ,iteratedDeriv_one,funext fun u => (h1 u).deriv,(h2 0).deriv]
    unfold d2
    rw [congrFun (R41_frequency_zero_match a).2.2 θ,sub_self]

theorem R41_factorDifference_mixed_zero (a θ : ℝ) (hθ : θ<1) (j k : ℕ) (hk : k≤2) :
    ((R41_dir R41_freqDir)^[k] ((R41_dir R41_etaDir)^[j] R41_factorDifference)) (a,(θ,0))=0 := by
  have hx : (a,(θ,0))∈R41_jointDomain := hθ
  rw [R41_dir_iterates_commute R41_jointDomain_open R41_factorDifference_smooth
      R41_etaDir R41_freqDir j k hx]
  rw [← R41_eta_dir_slice (R41_dir_iterate_smooth R41_jointDomain_open
    R41_factorDifference_smooth R41_freqDir k) a θ 0 hθ j]
  have he : (fun η => ((R41_dir R41_freqDir)^[k] R41_factorDifference) (a,(η,0))) =ᶠ[𝓝 θ]
      (0 : ℝ→ℂ) := by
    filter_upwards [gt_mem_nhds hθ] with η hη
    exact R41_factorDifference_freq_zero a η hη k hk
  rw [he.iteratedDeriv_eq j,iteratedDeriv_const_zero]

theorem R41_bound_from_vanishing {f f' : ℝ→ℂ} {M q : ℝ} (hq : 0≤q) (hf0 : f 0=0)
    (hD : ∀ x∈Icc (-q) q, HasDerivAt f (f' x) x) (hB : ∀ x∈Icc (-q) q, ‖f' x‖≤M)
    {x : ℝ} (hx : x∈Icc (-q) q) :
    ‖f x‖ ≤ M*|x| := by
  have h0 : (0:ℝ)∈Icc (-q) q := ⟨by linarith,hq⟩
  have h := (convex_Icc (-q) q).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hD x hx).hasDerivWithinAt) hB h0 hx
  simpa [hf0, Real.norm_eq_abs] using h

theorem R41_bound_from_three_vanishings {f f₁ f₂ f₃ : ℝ→ℂ} {M q : ℝ} (hM : 0≤M) (_hq : 0≤q)
    (h0 : f 0=0) (h1 : f₁ 0=0) (h2 : f₂ 0=0)
    (hd0 : ∀ x∈Icc (-q) q, HasDerivAt f (f₁ x) x)
    (hd1 : ∀ x∈Icc (-q) q, HasDerivAt f₁ (f₂ x) x)
    (hd2 : ∀ x∈Icc (-q) q, HasDerivAt f₂ (f₃ x) x)
    (hB : ∀ x∈Icc (-q) q, ‖f₃ x‖≤M) {u : ℝ} (hu : |u|≤q) :
    ‖f u‖ ≤ M*|u|^3 := by
  let p := |u|
  have hp : 0≤p := abs_nonneg u
  have hsub : Icc (-p) p ⊆ Icc (-q) q := Icc_subset_Icc (by linarith) hu
  have hm (x : ℝ) (hx : x∈Icc (-p) p) : |x|≤p := abs_le.mpr hx
  have hA (x : ℝ) (hx : x∈Icc (-p) p) : ‖f₂ x‖≤M*p :=
    (R41_bound_from_vanishing hp h2 (fun x hx=>hd2 x (hsub hx)) (fun x hx=>hB x (hsub hx)) hx).trans
      (mul_le_mul_of_nonneg_left (hm x hx) hM)
  have hB' (x : ℝ) (hx : x∈Icc (-p) p) : ‖f₁ x‖≤M*p*p :=
    (R41_bound_from_vanishing hp h1 (fun x hx=>hd1 x (hsub hx)) hA hx).trans
      (mul_le_mul_of_nonneg_left (hm x hx) (mul_nonneg hM hp))
  have h := R41_bound_from_vanishing hp h0 (fun x hx=>hd0 x (hsub hx)) hB'
    (show u∈Icc (-p) p from abs_le.mp le_rfl)
  exact h.trans_eq (by unfold p; ring)

/-- Uniform in a compact action interval and a compact tilt interval,
the actual characteristic-minus-Gaussian factor retains its frequency
cubic after any fixed number of tilt derivatives. -/
theorem R41_factorDifference_cubic (j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a θ u : ℝ), |a|≤3 → 0≤θ → θ≤1/12 → |u|≤1 →
      ‖iteratedDeriv j (fun η => R41_trueCenteredFactor a η u - R41_gaussianFactor a η u) θ‖
        ≤ C*|u|^3 := by
  let G := fun k : ℕ => (R41_dir R41_freqDir)^[k] ((R41_dir R41_etaDir)^[j] R41_factorDifference)
  have hG (k : ℕ) : ContDiffOn ℝ ⊤ (G k) R41_jointDomain :=
    R41_dir_iterate_smooth R41_jointDomain_open
      (R41_dir_iterate_smooth R41_jointDomain_open R41_factorDifference_smooth R41_etaDir j)
      R41_freqDir k
  have hstep (k : ℕ) : G (k+1) = R41_dir R41_freqDir (G k) := by
    unfold G
    rw [Function.iterate_succ_apply']
  let K : Set R41_SpectralPoint :=
    (Icc (-3:ℝ) 3) ×ˢ ((Icc (0:ℝ) (1/12)) ×ˢ Icc (-1:ℝ) 1)
  have hK : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : K ⊆ R41_jointDomain := by
    intro x hx
    have hc : x.2.1≤1/12 := hx.2.1.2
    exact hc.trans_lt (by norm_num : (1:ℝ)/12<1)
  have hBound : BddAbove ((fun x => ‖G 3 x‖) '' K) :=
    hK.bddAbove_image (((hG 3).continuousOn.mono hsub).norm)
  obtain ⟨B,hB⟩ := hBound
  let C := max B 0
  have hC : 0≤C := le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro a θ u ha hθ0 hθ1 hu
  have hθ : θ<1 := hθ1.trans_lt (by norm_num)
  let L := fun x : ℝ => (a,(θ,x))
  let f := fun k x => G k (L x)
  have h0 (k : ℕ) (hk : k≤2) : f k 0=0 :=
    R41_factorDifference_mixed_zero a θ hθ j k hk
  have hD (k : ℕ) (x : ℝ) : HasDerivAt (f k) (f (k+1) x) x := by
    have hmem : L x∈R41_jointDomain := hθ
    have hc := ((hG k) (L x) hmem).contDiffAt (R41_jointDomain_open.mem_nhds hmem)
    have hL : HasDerivAt L R41_freqDir x := by
      simpa [L,R41_freqDir] using R41_affine_line_hasDerivAt (a,(θ,0)) R41_freqDir x
    have hF := hc.differentiableAt (by simp)
    rw [show f (k+1) x = fderiv ℝ (G k) (L x) R41_freqDir from by
      unfold f
      rw [hstep]
      rfl]
    exact hF.hasFDerivAt.comp_hasDerivAt x hL
  have h3 (x : ℝ) (hx : x∈Icc (-1) 1) : ‖f 3 x‖≤C := by
    have hm : L x ∈ K := ⟨abs_le.mp ha,⟨hθ0,hθ1⟩,hx⟩
    exact (hB (mem_image_of_mem _ hm)).trans (le_max_left _ _)
  change ‖iteratedDeriv j (fun η => R41_factorDifference (a,(η,u))) θ‖ ≤ _
  rw [R41_eta_dir_slice R41_factorDifference_smooth a θ u hθ j]
  exact R41_bound_from_three_vanishings hC (by norm_num) (h0 0 (by omega))
    (h0 1 (by omega)) (h0 2 (by omega)) (fun x _=>hD 0 x)
    (fun x _=>hD 1 x) (fun x _=>hD 2 x) h3 hu

theorem R41_factor_positive_eta_quadratic {F : R41_SpectralPoint → ℂ}
    (hF : ContDiffOn ℝ ⊤ F R41_jointDomain)
    (hval : ∀ a θ : ℝ, θ<1 → F (a,(θ,0))=1)
    (hslope : ∀ a θ : ℝ, θ<1 → R41_dir R41_freqDir F (a,(θ,0))=0)
    {j : ℕ} (hj : 0<j) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a θ u : ℝ), |a|≤3 → 0≤θ → θ≤1/12 → |u|≤1 →
      ‖iteratedDeriv j (fun η => F (a,(η,u))) θ‖ ≤ C*|u|^2 := by
  let G := (R41_dir R41_etaDir)^[j] F
  let D : (R41_SpectralPoint→ℂ) → R41_SpectralPoint→ℂ := R41_dir R41_freqDir
  have hG : ContDiffOn ℝ ⊤ G R41_jointDomain :=
    R41_dir_iterate_smooth R41_jointDomain_open hF _ _
  have hD : ContDiffOn ℝ ⊤ (D G) R41_jointDomain := R41_dir_smooth R41_jointDomain_open hG _
  have hD2 : ContDiffOn ℝ ⊤ (D (D G)) R41_jointDomain := R41_dir_smooth R41_jointDomain_open hD _
  let K : Set R41_SpectralPoint :=
    (Icc (-3:ℝ) 3) ×ˢ ((Icc (0:ℝ) (1/12)) ×ˢ Icc (-1:ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : K ⊆ R41_jointDomain := fun _ hx =>
    hx.2.1.2.trans_lt (by norm_num : (1:ℝ)/12<1)
  obtain ⟨B,hB⟩ := hK.bddAbove_image (((hD2.continuousOn).mono hsub).norm)
  let C := max B 0
  have hC : 0≤C := le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro a θ u ha hθ0 hθ1 hu
  have hθ : θ<1 := hθ1.trans_lt (by norm_num)
  have h0 : G (a,(θ,0))=0 := by
    unfold G
    rw [← R41_eta_dir_slice hF a θ 0 hθ j]
    have he : (fun η : ℝ => F (a,(η,0))) =ᶠ[𝓝 θ] (fun _=> (1:ℂ)) := by
      filter_upwards [gt_mem_nhds hθ] with η hη
      exact hval a η hη
    rw [he.iteratedDeriv_eq j,iteratedDeriv_const]
    simp [hj.ne']
  have h1 : D G (a,(θ,0))=0 := by
    unfold D G
    rw [R41_dir_iterate_commute R41_jointDomain_open hF R41_etaDir R41_freqDir j hθ,
      ← R41_eta_dir_slice (R41_dir_smooth R41_jointDomain_open hF R41_freqDir) a θ 0 hθ j]
    have he : (fun η : ℝ => R41_dir R41_freqDir F (a,(η,0))) =ᶠ[𝓝 θ] (0 : ℝ→ℂ) := by
      filter_upwards [gt_mem_nhds hθ] with η hη
      exact hslope a η hη
    rw [he.iteratedDeriv_eq j,iteratedDeriv_const_zero]
  let L := fun x : ℝ => (a,(θ,x))
  have hderiv {H : R41_SpectralPoint→ℂ} (hH : ContDiffOn ℝ ⊤ H R41_jointDomain)
      (x : ℝ) : HasDerivAt (fun y => H (L y)) (D H (L x)) x := by
    have hm : L x∈R41_jointDomain := hθ
    have hc := (hH (L x) hm).contDiffAt (R41_jointDomain_open.mem_nhds hm)
    have hL : HasDerivAt L R41_freqDir x := by
      simpa [L,R41_freqDir] using R41_affine_line_hasDerivAt (a,(θ,0)) R41_freqDir x
    exact (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hL
  let p := |u|
  have hp : 0≤p := abs_nonneg u
  have h3 (x : ℝ) (hx : x∈Icc (-p) p) : ‖D (D G) (L x)‖≤C := by
    have hsub' : Icc (-p) p ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc (by linarith) hu
    have hm : L x∈K := ⟨abs_le.mp ha,⟨hθ0,hθ1⟩,hsub' hx⟩
    exact (hB (mem_image_of_mem _ hm)).trans (le_max_left _ _)
  have hSmall (x : ℝ) (hx : x∈Icc (-p) p) : ‖D G (L x)‖ ≤ C*p :=
    (R41_bound_from_vanishing hp h1 (fun x _=>hderiv hD x) h3 hx).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hC)
  rw [R41_eta_dir_slice hF a θ u hθ j]
  have h := R41_bound_from_vanishing hp h0 (fun x _=>hderiv hG x) hSmall
    (show u∈Icc (-p) p from abs_le.mp le_rfl)
  exact h.trans_eq (by unfold p; ring)

theorem R41_trueCenteredFactor_positive_eta_quadratic {j : ℕ} (hj : 0<j) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a θ u : ℝ), |a|≤3 → 0≤θ → θ≤1/12 → |u|≤1 →
      ‖iteratedDeriv j (fun η => R41_trueCenteredFactor a η u) θ‖ ≤ C*|u|^2 := by
  apply R41_factor_positive_eta_quadratic R41_trueCenteredFactor_joint_smooth
    (fun a θ _ => (R41_trueCenteredFactor_zero_jets a θ).1) _ hj
  intro a θ hθ
  have h := R41_freq_dir_slice R41_trueCenteredFactor_joint_smooth a θ 0 hθ 1
  rw [iteratedDeriv_one, (R41_trueCenteredFactor_hasDerivAt a θ 0).deriv] at h
  exact h.symm.trans (R41_trueCenteredFactor_zero_jets a θ).2.1

theorem R41_gaussianFactor_positive_eta_quadratic {j : ℕ} (hj : 0<j) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a θ u : ℝ), |a|≤3 → 0≤θ → θ≤1/12 → |u|≤1 →
      ‖iteratedDeriv j (fun η => R41_gaussianFactor a η u) θ‖ ≤ C*|u|^2 := by
  apply R41_factor_positive_eta_quadratic R41_gaussianFactor_joint_smooth
    (fun a θ _=>by simp [R41_gaussianFactor,R41_gaussianRaw]) _ hj
  intro a θ hθ
  have h := R41_freq_dir_slice R41_gaussianFactor_joint_smooth a θ 0 hθ 1
  rw [iteratedDeriv_one, (R41_gaussianFactor_hasDerivAt a θ 0).deriv] at h
  exact h.symm.trans (by simp [R41_gaussianFactorD1,R41_gaussianRawD1])

#print axioms R41_trueCenteredFactor_positive_eta_quadratic
#print axioms R41_gaussianFactor_positive_eta_quadratic
#print axioms R41_factorDifference_cubic
#print axioms R41_factorDifference_mixed_zero
#print axioms R41_bound_from_three_vanishings
end StrongMaximalEndpoint
