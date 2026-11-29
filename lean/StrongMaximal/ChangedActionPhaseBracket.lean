import StrongMaximal.ChangedActionPhaseMillsJet

namespace StrongMaximalEndpoint
open Set Filter Complex
open scoped Topology ContDiff

theorem R41_real_const_iterated (c x : ℝ) {j : ℕ} (h0 : j≠0) (hj : j≤3) :
    iteratedDeriv j (fun _ : ℝ => c) x=0 := by
  interval_cases j <;> simp_all [iteratedDeriv_succ]

theorem R41_saddleMean_real_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (a θ : ℝ) (j : ℕ), |a|≤3 → 0≤θ → θ≤1/12 → j≤3 →
      ContDiffAt ℝ ⊤ (saddleMean a) θ ∧ |iteratedDeriv j (saddleMean a) θ|≤C := by
  obtain ⟨C,hC,hJ⟩ := R41_outerMean_posterior_bounds
  refine ⟨C,by linarith,?_⟩
  intro a θ j ha h0 h1 hj
  have hθ : θ<1 := by linarith
  let F : ℝ→ℝ := saddleMean a
  let G : ℝ→ℂ := Complex.ofRealCLM ∘ F
  let L := fun q : ℝ => (a,(q,(0:ℝ)))
  have hy : ContDiffAt ℝ ⊤ (fun v : R41_SpectralPoint => saddleMean v.1 v.2.1) (L θ) :=
    (R41_joint_spectral_base (L θ) hθ).2.2.1
  have hf : ContDiffAt ℝ ⊤ F θ := hy.comp θ (by unfold L; fun_prop)
  have hg : ContDiffAt ℝ ⊤ G θ := Complex.ofRealCLM.contDiff.contDiffAt.comp θ hf
  have h := (hJ a θ j ha h0 h1 hj).1
  change ‖iteratedDeriv j G θ‖≤C at h
  have eq : iteratedDeriv j F θ = (iteratedDeriv j G θ).re := by
    have e : F = Complex.reCLM ∘ G := by funext q; exact (Complex.ofReal_re _).symm
    conv_lhs => rw [e]
    unfold iteratedDeriv
    rw [Complex.reCLM.iteratedFDeriv_comp_left hg (by simp)]
    rfl
  exact ⟨hf,by rw [eq]; exact (Complex.abs_re_le_norm _).trans h⟩

noncomputable def R41_saddleBracket (a ℓ α : ℝ) (s : ℕ→ℝ) (n : ℕ) (η : ℝ) : ℝ :=
  α*(actionP a/8)*((((n+16:ℕ):ℝ)*(saddleMean a η-ℓ)^2) +
    R41_actualAuxiliaryRatio a n η*(R36_harmonic (n+16)-1))+s (n+16)

theorem R41_saddleBracket_weighted (α S K : ℝ) (hα : 0≤α) (hS : 0≤S) (hK : 0≤K) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a ℓ θ : ℝ) (s : ℕ→ℝ) (n j : ℕ),
      0≤a → |a|≤3 → 0<θ → θ<1/12 → 0<n → j≤3 → |s (n+16)|≤S →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      |saddleMean a 0-ℓ|≤K*θ →
      1+Real.log ((n+16:ℕ):ℝ)≤((n+16:ℕ):ℝ)*θ^2 →
      ContDiffAt ℝ 3 (R41_saddleBracket a ℓ α s n) θ ∧
      θ^j*|iteratedDeriv j (R41_saddleBracket a ℓ α s n) θ|≤C*((n+16:ℕ):ℝ)*θ^2 := by
  obtain ⟨A,hA,hY⟩ := R41_saddleMean_real_bound
  obtain ⟨B,hB,hV⟩ := R41_actualAuxiliaryRatio_jet_bound
  let D := A+K+13
  have hD : 0≤D := by unfold D; positivity
  refine ⟨α*(8*D^2+B)+S,by positivity,?_⟩
  intro a ℓ θ s n j ha0 ha h0 h1 hn hj hs hCut hSkew hErr hm hgate
  let T := ((n+16:ℕ):ℝ)
  let H := R36_harmonic (n+16)-1
  let Q := R41_actualAuxiliaryRatio a n
  let y := fun η => saddleMean a η-ℓ
  let E := α*(actionP a/8)
  let I := fun η => T*(y η)^2
  let J := fun η => Q η*H
  let F := fun η => E*(I η+J η)
  have hT : 0<T := by unfold T; positivity
  have hlog : 0≤Real.log T := Real.log_nonneg (by unfold T; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have htθ : 1≤T*θ^2 := by linarith
  have hθa : θ≤1 := by linarith
  have hE : 0≤E := mul_nonneg hα (div_nonneg (actionP_pos a).le (by norm_num))
  have hEα : E≤α := by unfold E; nlinarith only [mul_le_mul_of_nonneg_left (actionP_le_one a) hα,hα]
  obtain ⟨hH0,hH⟩ := R41_R36_harmonic_bounds (n+16) (by omega)
  have hHD : H≤T*θ^2 := hH.trans (by linarith)
  have c (k : ℕ) (hk : k≤3) := (hY a θ k ha h0.le h1.le hk).1
  have hYc : ContDiffAt ℝ 3 y θ := ((c 0 (by decide)).of_le le_top).sub contDiffAt_const
  have hQ : ContDiffAt ℝ 3 Q θ := (hV a θ n 0 ha0 ha h0 h1 hn (by decide) hCut hSkew hErr).1
  have hjc : (j:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have hYJ (k : ℕ) (hk : k≤3) : θ^k*|iteratedDeriv k y θ| ≤ D*θ := by
    by_cases he : k=0
    · subst k
      simp only [iteratedDeriv_zero,pow_zero,one_mul,y]
      have H := R41_saddleMean_window a 0 θ ha le_rfl h0.le h1.le
      rw [show saddleMean a θ-ℓ=(saddleMean a θ-saddleMean a 0)+(saddleMean a 0-ℓ) by ring]
      refine (abs_add_le _ _).trans ?_
      have hp : 0 ≤ saddleMean a θ-saddleMean a 0 := by linarith only [H.1,h0]
      rw [abs_of_nonneg hp]
      unfold D
      nlinarith only [H.2,hm,mul_nonneg hA h0.le]
    · have hkc : (k:WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
      have e : iteratedDeriv k y θ=iteratedDeriv k (saddleMean a) θ := by
        change iteratedDeriv k (saddleMean a-(fun _ : ℝ => ℓ)) θ=_
        rw [iteratedDeriv_sub ((c k hk).of_le le_top) contDiffAt_const,
          R41_real_const_iterated ℓ θ he hk,sub_zero]
      rw [e]
      have T := (hY a θ k ha h0.le h1.le hk).2
      have hp : θ^k≤θ := by
        simpa only [pow_one] using pow_le_pow_of_le_one h0.le hθa (show 1≤k by omega)
      refine (mul_le_mul hp T (abs_nonneg _) h0.le).trans ?_
      unfold D
      nlinarith only [mul_nonneg hK h0.le,h0]
  have hQJ : θ^j*|iteratedDeriv j Q θ|≤B := by
    have hp : θ^j≤1 := by simpa only [pow_zero] using pow_le_pow_of_le_one h0.le hθa (Nat.zero_le j)
    exact (mul_le_mul hp (hV a θ n j ha0 ha h0 h1 hn hj hCut hSkew hErr).2
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hP := R41_weighted_jet_mul_budget j (hYc.of_le hjc) (hYc.of_le hjc) h0.le
    (by positivity : 0≤D*θ) (by positivity : 0≤D*θ)
    (fun i hi => hYJ i (hi.trans hj)) (fun i hi => hYJ i (hi.trans hj))
  have h8 : (2:ℝ)^j≤8 := by interval_cases j <;> norm_num
  have hI : θ^j*|iteratedDeriv j I θ|≤(8*D^2)*(T*θ^2) := by
    unfold I
    rw [show (fun η => T*y η^2) = (fun η => T*(y*y) η) by funext η; simp only [Pi.mul_apply,pow_two]]
    rw [iteratedDeriv_const_mul_field,abs_mul,abs_of_pos hT]
    have h := hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (by positivity : 0≤D*θ))
      (by positivity : 0≤D*θ))
    have h' := mul_le_mul_of_nonneg_left h hT.le
    convert h' using 1 <;> ring
  have hJ : θ^j*|iteratedDeriv j J θ|≤B*(T*θ^2) := by
    unfold J
    rw [iteratedDeriv_mul_const_field,abs_mul,abs_of_nonneg hH0]
    exact (le_of_eq (by ring)).trans (mul_le_mul hQJ hHD hH0 hB)
  have hi : ContDiffAt ℝ 3 I θ := (contDiffAt_const (c:=T)).mul (hYc.pow 2)
  have hq : ContDiffAt ℝ 3 J θ := hQ.mul contDiffAt_const
  have hfc : ContDiffAt ℝ 3 F θ := (contDiffAt_const (c:=E)).mul (hi.add hq)
  have hF : θ^j*|iteratedDeriv j F θ|≤α*(8*D^2+B)*(T*θ^2) := by
    unfold F
    rw [iteratedDeriv_const_mul_field,abs_mul,abs_of_nonneg hE]
    change θ^j*(E*|iteratedDeriv j (I+J) θ|)≤_
    rw [iteratedDeriv_add (hi.of_le hjc) (hq.of_le hjc)]
    have hb := mul_le_mul_of_nonneg_left (abs_add_le (iteratedDeriv j I θ) (iteratedDeriv j J θ))
      (pow_nonneg h0.le j)
    rw [mul_add] at hb
    have HB : θ^j*|iteratedDeriv j I θ + iteratedDeriv j J θ| ≤ (8*D^2+B)*(T*θ^2) :=
      hb.trans ((add_le_add hI hJ).trans_eq (by ring))
    refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left HB hE).trans ?_)
    exact (mul_le_mul_of_nonneg_right hEα (by positivity)).trans_eq (by ring)
  have hconst : θ^j*|iteratedDeriv j (fun _ : ℝ => s (n+16)) θ|≤S*(T*θ^2) := by
    by_cases hj0 : j=0
    · subst j
      simp only [iteratedDeriv_zero,pow_zero,one_mul]
      exact hs.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left htθ hS)
    · rw [R41_real_const_iterated _ _ hj0 hj,abs_zero,mul_zero]
      positivity
  refine ⟨hfc.add contDiffAt_const,?_⟩
  change θ^j*|iteratedDeriv j (F+(fun _ : ℝ => s (n+16))) θ| ≤ _
  rw [iteratedDeriv_add (hfc.of_le hjc) contDiffAt_const]
  have h := mul_le_mul_of_nonneg_left
    (abs_add_le (iteratedDeriv j F θ) (iteratedDeriv j (fun _ : ℝ => s (n+16)) θ)) (pow_nonneg h0.le j)
  rw [mul_add] at h
  exact h.trans ((add_le_add hF hconst).trans_eq (by ring))

#print axioms R41_saddleBracket_weighted
end StrongMaximalEndpoint
