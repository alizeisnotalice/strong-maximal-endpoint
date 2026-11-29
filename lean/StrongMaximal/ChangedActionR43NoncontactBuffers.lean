import StrongMaximal.ChangedActionR43LinearGapJetProduct

namespace StrongMaximalEndpoint

/-- Noncontact does not divide by the potential. The upper threshold Q≤1/2
leaves an absolute slope margin; these are the normalized product bounds
needed after the true B budgets are verified on the active-left band. -/
theorem R43_noncontact_buffers_numeric (Q e a₀ a₁ a₂ a₃ f₁ f₂ f₃ b₁ b₂ b₃ X Y Z : ℝ)
    (hQ : 0≤Q) (hQ' : Q≤1/2) (he : 0≤e) (he' : e≤1)
    (ha₀ : |a₀-1|≤e) (ha₁ : |a₁-1|≤e) (ha₂ : |a₂-1|≤e) (ha₃ : |a₃-1|≤e)
    (hf₁ : |f₁-1|≤e) (hf₂ : |f₂-1|≤e) (hf₃ : |f₃-1|≤e)
    (hb₁ : |b₁|≤e) (hb₂ : |b₂|≤e) (hb₃ : |b₃|≤e)
    (hX : X=a₁-Q*a₀*f₁-b₁)
    (hY : Y=a₂-Q*a₀*f₂-2*f₁*b₁-b₂)
    (hZ : Z=a₃-Q*a₀*f₃-3*f₂*b₁-3*f₁*b₂-b₃) :
    |X-(1-Q)|≤4*e ∧ |Y-(1-Q)|≤8*e ∧ |Z|≤17 := by
  have hA (v : ℝ) (hv : |v-1|≤e) : |v|≤2 := by
    rw [show v=v-1+1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hv,he'])
  have hp (v : ℝ) (hv : |v-1|≤e) : |Q*a₀*v-Q|≤(3/2)*e := by
    rw [show Q*a₀*v-Q=Q*((a₀-1)*v+(v-1)) by ring,abs_mul,abs_of_nonneg hQ]
    have h := abs_add_le ((a₀-1)*v) (v-1)
    rw [abs_mul] at h
    have h' := mul_le_mul ha₀ (hA v hv) (abs_nonneg _) he
    have ht : |(a₀-1)*v+(v-1)|≤3*e := by linarith only [h,h',hv]
    have H := mul_le_mul hQ' ht (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)
    linarith only [H]
  have h₂ : |2*f₁*b₁|≤4*e := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have H := mul_le_mul (hA f₁ hf₁) hb₁ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    linarith only [H]
  have h₃ (v b : ℝ) (hv : |v-1|≤e) (hb : |b|≤e) : |3*v*b|≤6*e := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    have H := mul_le_mul (hA v hv) hb (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    linarith only [H]
  have hZ₀ : |Q*a₀*f₃|≤2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hQ]
    have H := mul_le_mul hQ' (hA a₀ ha₀) (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)
    have H' := mul_le_mul H (hA f₃ hf₃) (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2*2)
    norm_num at H' ⊢
    exact H'
  refine ⟨?_,?_,?_⟩
  · rw [hX,show a₁-Q*a₀*f₁-b₁-(1-Q)=(a₁-1)-(Q*a₀*f₁-Q)-b₁ by ring]
    have H := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha₁ (hp f₁ hf₁))) hb₁)
    linarith only [H,he]
  · rw [hY,show a₂-Q*a₀*f₂-2*f₁*b₁-b₂-(1-Q)=(a₂-1)-(Q*a₀*f₂-Q)-2*f₁*b₁-b₂ by ring]
    have H := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ha₂ (hp f₂ hf₂))) h₂)) hb₂)
    linarith only [H,he]
  · rw [hZ]
    have H := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hA a₃ ha₃) hZ₀))
        (h₃ f₂ b₁ hf₂ hb₁))) (h₃ f₁ b₂ hf₁ hb₂))) hb₃)
    linarith only [H,he']

#print axioms R43_noncontact_buffers_numeric
end StrongMaximalEndpoint
