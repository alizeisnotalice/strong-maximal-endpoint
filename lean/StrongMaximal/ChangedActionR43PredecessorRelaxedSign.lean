import StrongMaximal.ChangedActionR43UniformContactBuffers

namespace StrongMaximalEndpoint

/-- The previous time layer need not be active. Replacing a slightly
negative 1-Q by its positive part costs only the overshoot times d. -/
theorem R43_predecessor_relaxed_buffer_numeric (σ d η δ a₀ a₁ a₂ a₃ b₁ b₂ b₃ X Y Z : ℝ)
    (hd : 0≤ d) (hη : 0≤η) (hη' : η≤1) (hδ : 0≤δ) (hσ : -(δ*d)≤σ)
    (ha₀ : |a₀-1|≤η) (ha₁ : |a₁-1|≤η) (ha₂ : |a₂-1|≤η) (ha₃ : |a₃-1|≤η)
    (hb₁ : |b₁-3*d|≤η*d) (hb₂ : |b₂|≤η*d) (hb₃ : |b₃|≤149*d)
    (hX : X=σ*a₁+b₁*a₀) (hY : Y=σ*a₂+2*b₁*a₁+b₂*a₀)
    (hZ : Z=σ*a₃+3*b₁*a₂+3*b₂*a₁+b₃*a₀) :
    let s := max σ 0
    |X-(s+3*d)|≤(η+2*δ)*(s+5*d) ∧
    |Y-(s+6*d)|≤(η+2*δ)*(s+12*d) ∧
    |Z|≤2*s+(460+2*δ)*d := by
  intro s
  have hs : 0≤ s := le_max_right _ _
  have hS : |σ-s|≤δ*d := by
    unfold s
    by_cases h : 0≤σ
    · rw [max_eq_left h,sub_self,abs_zero]; positivity
    · have h' := le_of_not_ge h
      rw [max_eq_right h',sub_zero,abs_of_nonpos h']
      linarith only [hσ]
  have hA (a : ℝ) (ha : |a-1|≤η) : |a|≤2 := by
    rw [show a=a-1+1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [ha,hη'])
  have H (a : ℝ) (ha : |a-1|≤η) : |(σ-s)*a|≤2*δ*d := by
    rw [abs_mul]
    have E := mul_le_mul hS (hA a ha) (abs_nonneg _) (by positivity)
    linarith only [E]
  have H₁₂ := R43_contact_buffer_numeric s d η a₀ a₁ a₂ b₁ b₂ hs hd hη hη' ha₀ ha₁ ha₂ hb₁ hb₂
  have hB₁ : |b₁|≤5*d := by
    rw [show b₁=b₁-3*d+3*d by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0≤3*d)]
    have E := mul_le_mul_of_nonneg_right hη' hd
    linarith only [E,hb₁,hd]
  have hB₂ : |b₂|≤22*d := by
    have E := mul_le_mul_of_nonneg_right hη' hd
    linarith only [E,hb₂,hd]
  have mA (b a C L : ℝ) (hb : |b|≤ L) (ha : |a-1|≤η) (hC : 0≤ C) (hL : 0≤ L) :
      |C*b*a|≤2*C*L := by
    rw [abs_mul,abs_mul,abs_of_nonneg hC]
    have E := mul_le_mul (mul_le_mul_of_nonneg_left hb hC) (hA a ha) (abs_nonneg _) (by positivity)
    linarith only [E]
  have hZ₀ : |s*a₃+3*b₁*a₂+3*b₂*a₁+b₃*a₀|≤2*s+460*d := by
    have g₀ : |s*a₃|≤2*s := by
      rw [abs_mul,abs_of_nonneg hs,mul_comm s]
      exact mul_le_mul_of_nonneg_right (hA a₃ ha₃) hs
    have g₁ := mA b₁ a₂ 3 (5*d) hB₁ ha₂ (by norm_num) (by positivity)
    have g₂ := mA b₂ a₁ 3 (22*d) hB₂ ha₁ (by norm_num) (by positivity)
    have g₃ := mA b₃ a₀ 1 (149*d) hb₃ ha₀ (by norm_num) (by positivity)
    simp only [one_mul,mul_one] at g₃
    have E := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add g₀ g₁)) g₂)) g₃)
    linarith only [E]
  refine ⟨?_,?_,?_⟩
  · rw [hX,show σ*a₁+b₁*a₀-(s+3*d)=((s*a₁+b₁*a₀)-(s+3*d))+(σ-s)*a₁ by ring]
    have E := (abs_add_le _ _).trans (add_le_add H₁₂.1 (H a₁ ha₁))
    have J := mul_nonneg hδ hs
    nlinarith only [E,J,mul_nonneg hδ hd]
  · rw [hY,show σ*a₂+2*b₁*a₁+b₂*a₀-(s+6*d)=((s*a₂+2*b₁*a₁+b₂*a₀)-(s+6*d))+(σ-s)*a₂ by ring]
    have E := (abs_add_le _ _).trans (add_le_add H₁₂.2 (H a₂ ha₂))
    nlinarith only [E,mul_nonneg hδ hs,mul_nonneg hδ hd]
  · rw [hZ,show σ*a₃+3*b₁*a₂+3*b₂*a₁+b₃*a₀=(s*a₃+3*b₁*a₂+3*b₂*a₁+b₃*a₀)+(σ-s)*a₃ by ring]
    have E := (abs_add_le _ _).trans (add_le_add hZ₀ (H a₃ ha₃))
    linarith only [E]

#print axioms R43_predecessor_relaxed_buffer_numeric
end StrongMaximalEndpoint
