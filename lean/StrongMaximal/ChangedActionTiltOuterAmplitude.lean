import StrongMaximal.ChangedActionTiltOuterPole

namespace StrongMaximalEndpoint
open Filter Set Complex
open scoped Topology ContDiff

theorem R41_compact_eta_jets {F : R41_SpectralPoint → ℂ}
    (hf : ContDiffOn ℝ ⊤ F R41_jointDomain) (m : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ (a θ : ℝ) (j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → j ≤ m →
      ‖iteratedDeriv j (fun t => F (a,(t,0))) θ‖ ≤ C := by
  let D := fun j : ℕ => (R41_dir (F:=ℂ) R41_etaDir)^[j] F
  let K : Set R41_SpectralPoint :=
    (Icc (-3:ℝ) 3) ×ˢ ((Icc (0:ℝ) (1/12)) ×ˢ ({0}:Set ℝ))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hS : K⊆R41_jointDomain := fun v hv =>
    hv.2.1.2.trans_lt (by norm_num : (1:ℝ)/12<1)
  have hB (j : ℕ) : ∃ c : ℝ, 0≤c ∧ ∀ v∈K, ‖D j v‖≤c := by
    have hc := (R41_dir_iterate_smooth R41_jointDomain_open hf R41_etaDir j).continuousOn
    obtain ⟨b,hb⟩ := hK.bddAbove_image ((hc.mono hS).norm)
    exact ⟨max b 0, le_max_right _ _,fun v hv => (hb (mem_image_of_mem _ hv)).trans (le_max_left _ _)⟩
  choose c hc using hB
  let C := 1+∑ j ∈ Finset.range (m+1),c j
  have hc0 : 0≤∑ j ∈ Finset.range (m+1),c j :=
    Finset.sum_nonneg (fun j _ => (hc j).1)
  refine ⟨C,by unfold C; linarith,?_⟩
  intro a θ j ha h0 h1 hj
  have hm : (a,(θ,0))∈K := ⟨abs_le.mp ha,⟨h0,h1⟩,Set.mem_singleton _⟩
  have hθ : θ<1 := h1.trans_lt (by norm_num)
  rw [R41_eta_dir_slice hf a θ 0 hθ j]
  have hsum := Finset.single_le_sum (f:=c) (s:=Finset.range (m+1))
    (fun j _ => (hc j).1) (a:=j) (Finset.mem_range.mpr (by omega))
  exact ((hc j).2 _ hm).trans (by unfold C; linarith)

theorem R41_outerMean_posterior_bounds :
    ∃ C : ℝ, 1≤C ∧ ∀ (a θ : ℝ) (j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → j≤3 →
      ‖iteratedDeriv j (fun t => (saddleMean a t:ℂ)) θ‖≤C ∧
      ‖iteratedDeriv j (fun t => (tiltedActionP a t:ℂ)) θ‖≤C := by
  have hY : ContDiffOn ℝ ⊤ (fun v : R41_SpectralPoint => (saddleMean v.1 v.2.1:ℂ)) R41_jointDomain := by
    intro v hv
    have hy := (R41_joint_spectral_base v hv).2.2.1
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp v hy).contDiffWithinAt
  have hP : ContDiffOn ℝ ⊤ (fun v : R41_SpectralPoint => (tiltedActionP v.1 v.2.1:ℂ)) R41_jointDomain := by
    exact (Complex.ofRealCLM.contDiff.comp R41_joint_posterior_smooth).contDiffOn
  obtain ⟨Y,hY1,hy⟩ := R41_compact_eta_jets hY 3
  obtain ⟨P,hP1,hp⟩ := R41_compact_eta_jets hP 3
  refine ⟨max Y P,hY1.trans (le_max_left _ _),?_⟩
  intro a θ j ha h0 h1 hj
  exact ⟨(hy a θ j ha h0 h1 hj).trans (le_max_left _ _),
    (hp a θ j ha h0 h1 hj).trans (le_max_right _ _)⟩

theorem R41_outerBern_bound :
    ∃ C : ℝ, 1≤C ∧ ∀ (a θ u : ℝ) (j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → j≤3 →
      ‖iteratedDeriv j (R41_outerBern a u) θ‖≤C := by
  obtain ⟨K,hK,hB⟩ := R41_outerMean_posterior_bounds
  refine ⟨1+2*K,by linarith,?_⟩
  intro a θ u j ha h0 h1 hj
  let U := fun t => (tiltedActionP a t:ℂ)
  let Z := Complex.exp ((a:ℂ)*((u:ℂ)*Complex.I))-1
  have he : ‖Complex.exp ((a:ℂ)*((u:ℂ)*Complex.I))‖=1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hz : ‖Z‖≤2 := by
    unfold Z
    have hh := norm_sub_le (Complex.exp ((a:ℂ)*((u:ℂ)*Complex.I))) (1:ℂ)
    rw [he,norm_one] at hh
    exact hh.trans_eq (by norm_num)
  have h := (hB a θ j ha h0 h1 hj).2
  change ‖iteratedDeriv j U θ‖≤K at h
  change ‖iteratedDeriv j (fun t => 1+U t*Z) θ‖≤_
  by_cases hj1 : 0 < j
  · rw [iteratedDeriv_const_add hj1, iteratedDeriv_mul_const_field,norm_mul]
    have hh := mul_le_mul h hz (norm_nonneg _) (by linarith : 0≤K)
    linarith
  · have hh : j=0 := by omega
    subst j
    simp only [iteratedDeriv_zero] at h ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul]
    have hh := mul_le_mul h hz (norm_nonneg _) (by linarith : 0≤K)
    linarith

#print axioms R41_compact_eta_jets
#print axioms R41_outerBern_bound
end StrongMaximalEndpoint
