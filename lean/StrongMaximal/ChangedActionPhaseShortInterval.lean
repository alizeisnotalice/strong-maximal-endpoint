import StrongMaximal.ChangedActionPhasePhysicalEq13

namespace StrongMaximalEndpoint
open Set Filter
open scoped Topology ContDiff

theorem R41_short_predecessor_saddle (a θ c₀ r : ℝ) (n : ℕ)
    (ha0 : 0≤a) (ha : |a|≤3) (hθ : 0<θ) (h2 : 2*θ<1/12)
    (hc₀ : c₀≤1/2) (hsc : 10≤((n+16:ℕ):ℝ)*θ) :
    let T := ((n+16:ℕ):ℝ)
    let r₀ := ((n+17:ℕ):ℝ)*saddleMean a θ
    r∈Icc (r₀-max (c₀*T*θ) 5) r₀ →
    ∃ η∈Icc (θ/2) (2*θ), r=T*saddleMean a η := by
  intro T r₀ hr
  have hT : 0<T := by dsimp [T]; positivity
  have ha3 : a≤3 := (le_abs_self _).trans ha
  have hθ1 : θ<1/12 := by linarith
  have m : 0 ≤ saddleMean a θ := (R41_saddleMean_positive a θ ha0 (by linarith)).le
  have hL : max (c₀*T*θ) 5≤T*θ/2 := by
    apply max_le
    · have h := mul_le_mul_of_nonneg_right hc₀ (show 0≤T*θ by positivity)
      nlinarith only [h]
    · linarith
  have hr₀ : r₀=(T+1)*saddleMean a θ := by
    dsimp [r₀,T]
    rw [show n+17=n+16+1 by omega,Nat.cast_add,Nat.cast_one]
  have hLeft := (R41_saddleMean_window a (θ/2) θ ha (by positivity) (by linarith) hθ1.le).1
  have hLeft' := mul_le_mul_of_nonneg_left hLeft hT.le
  have hBoundL : T*saddleMean a (θ/2)≤r := by
    have h := hr.1
    rw [hr₀] at h
    nlinarith only [h,hLeft',m,hL]
  have hRight := (R41_saddleMean_window a θ (2*θ) ha hθ.le (by linarith) h2.le).1
  have hRight' := mul_le_mul_of_nonneg_left hRight hT.le
  have hy : saddleMean a θ≤5 := (le_abs_self _).trans (saddleMean_abs_le_five a θ ha0 ha3 hθ1.le)
  have hBoundR : r≤T*saddleMean a (2*θ) := by
    have h := hr.2
    rw [hr₀] at h
    nlinarith only [h,hRight',hy,hsc]
  let f := fun η => T*saddleMean a η
  have hf : ContinuousOn f (Icc (θ/2) (2*θ)) := by
    intro η hη
    exact ((R41_saddleMean_hasDerivAt_variance a η (hη.2.trans_lt
      (h2.trans (by norm_num)))).const_mul T).continuousAt.continuousWithinAt
  obtain ⟨η,hη,he⟩ := intermediate_value_Icc (by linarith : θ/2≤2*θ) hf ⟨hBoundL,hBoundR⟩
  exact ⟨η,hη,he.symm⟩

/-- Actual physical (13), uniformly over the entire short-predecessor
interval used by R41 (14), including both endpoints. -/
theorem R41_actualPhase_equation13_short_interval (α S K : ℝ)
    (hα : 0≤α) (hS : 0≤S) (hK : 0≤K) :
    ∃ G : ℝ, 0≤G ∧ ∃ C : ℝ, 0≤C ∧ ∀ (a ℓ θ c₀ : ℝ) (s : ℕ→ℝ) (N n : ℕ),
      0<N → 0≤a → |a|≤3 → 0<θ → 2*θ<1/12 → 0<n → c₀≤1/2 →
      10≤((n+16:ℕ):ℝ)*θ → |s (n+16)|≤S →
      (16:ℝ)^6 ≤ ((n+16:ℕ):ℝ) → (43:ℝ)^2 ≤ ((n+16:ℕ):ℝ) →
      R41_zeroConst ≤ (Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ) →
      |saddleMean a 0-ℓ|≤K*θ →
      4*(1+Real.log ((n+16:ℕ):ℝ))≤((n+16:ℕ):ℝ)*θ^2 →
      G≤((n+16:ℕ):ℝ)*θ^2 →
      let t := n+16
      let T := (t:ℝ)
      let r₀ := ((n+17:ℕ):ℝ)*saddleMean a θ
      let w := R41_actualPhase a ℓ α s N t
      ∀ r∈Icc (r₀-max (c₀*T*θ) 5) r₀,
        ContDiffAt ℝ 3 w r ∧ |deriv w r|≤C*θ^2 ∧
        |iteratedDeriv 2 w r|≤C*θ/T ∧ |iteratedDeriv 3 w r|≤C/T^2 := by
  obtain ⟨G,hG,C,hC,hB⟩ := R41_actualPhase_equation13_at_saddle α S (2*K) hα hS (by positivity)
  refine ⟨4*G,by positivity,4*C,by positivity,?_⟩
  intro a ℓ θ c₀ s N n hN ha0 ha hθ h2 hn hc₀ hscale hs hCut hSkew hErr hMatch hWidth hGate t T r₀ w r hr
  obtain ⟨η,hη,he⟩ := R41_short_predecessor_saddle a θ c₀ r n ha0 ha hθ h2 hc₀ hscale hr
  have hη0 : 0<η := (by linarith : 0<θ/2).trans_le hη.1
  have hη1 : η<1/12 := hη.2.trans_lt h2
  have hSquare := pow_le_pow_left₀ (show 0≤θ/2 by positivity) hη.1 2
  have hT : 0≤T := by dsimp [T,t]; positivity
  have hSquare' := mul_le_mul_of_nonneg_left hSquare hT
  have hG' : G≤T*η^2 := by nlinarith only [hGate,hSquare']
  have hW' : 1+Real.log T≤T*η^2 := by nlinarith only [hWidth,hSquare']
  have hK' : |saddleMean a 0-ℓ|≤(2*K)*η := by
    have H := mul_le_mul_of_nonneg_left hη.1 (show 0≤2*K by positivity)
    nlinarith only [H,hMatch]
  obtain ⟨h,p₁,p₂,p₃⟩ := hB a ℓ η s N n hN ha0 ha hη0 hη1 hn hs hCut hSkew hErr hK' hW' hG'
  rw [he]
  refine ⟨h,p₁.trans ?_,p₂.trans ?_,p₃.trans ?_⟩
  · have H := pow_le_pow_left₀ hη0.le hη.2 2
    have P := mul_le_mul_of_nonneg_left H hC
    nlinarith only [P]
  · apply div_le_div_of_nonneg_right _ hT
    have H := mul_le_mul_of_nonneg_left hη.2 hC
    nlinarith only [H,mul_nonneg hC hθ.le]
  · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

#print axioms R41_actualPhase_equation13_short_interval
end StrongMaximalEndpoint
