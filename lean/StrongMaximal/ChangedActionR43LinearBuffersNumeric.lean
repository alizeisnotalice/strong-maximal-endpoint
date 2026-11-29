import StrongMaximal.ChangedActionR43ActualGapJetProduct

namespace StrongMaximalEndpoint

theorem R43_linear_buffers_combined_numeric
    (Q K e η x y X Y X₃ Y₃ a₀ a₁ a₂ a₃ b₁ b₂ b₃ XG YG ZG : ℝ)
    (hQ : 0≤ Q) (hQ' : Q≤1) (hK : 1≤ K) (he : 0≤ e) (he' : e≤1)
    (hη : 0≤η) (hη' : η≤1) (hηK : 2*e+20/K≤η)
    (hX₁ : |x-1|≤ e) (hY₁ : |y+2|≤ e) (hX₂ : |X|≤ e) (hY₂ : |Y|≤ e)
    (hX₃ : |X₃|≤ e) (hY₃ : |Y₃|≤ e)
    (ha₀ : |a₀-1|≤η) (ha₁ : |a₁-1|≤η) (ha₂ : |a₂-1|≤η) (ha₃ : |a₃-1|≤η)
    (hb₁ : b₁=(Q/K)*(x-y)) (hb₂ : b₂=(Q/K)*(X-Y-2*(x-y)*x/K))
    (hb₃ : b₃=(Q/K)*(X₃-Y₃)-3*b₁*X/K-3*b₂*x/K)
    (hG₁ : XG=(1-Q)*a₁+b₁*a₀) (hG₂ : YG=(1-Q)*a₂+2*b₁*a₁+b₂*a₀)
    (hG₃ : ZG=(1-Q)*a₃+3*b₁*a₂+3*b₂*a₁+b₃*a₀) :
    let s := 1-Q
    let d := Q/K
    |XG-(s+3*d)|≤η*(s+5*d) ∧ |YG-(s+6*d)|≤η*(s+12*d) ∧
    |ZG|≤2*s+460*d := by
  intro s d
  have hs : 0≤ s := sub_nonneg.mpr hQ'
  have hK₀ : 0< K := by linarith only [hK]
  have hd : 0≤ d := div_nonneg hQ hK₀.le
  obtain ⟨h1,h2⟩ := R43_contact_quotient_buffer_numeric Q K e x y X Y b₁ b₂
    hQ hK₀ he he' hX₁ hY₁ hX₂ hY₂ hb₁ hb₂
  have hηE : 2*e≤η := by linarith only [hηK,show 0≤20/K by positivity]
  have h1' : |b₁-3*d|≤η*d := h1.trans (mul_le_mul_of_nonneg_right hηE hd)
  have h2' : |b₂|≤η*d := h2.trans (mul_le_mul_of_nonneg_right hηK hd)
  have absTwo (z a : ℝ) (h : |z-1|≤ a) (ha : a≤1) : |z|≤2 := by
    rw [show z=z-1+1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [h,ha])
  have hB₁ : |b₁|≤5*d := by
    rw [show b₁=b₁-3*d+3*d by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0≤3*d)]
    have h := mul_le_mul_of_nonneg_right hη' hd
    linarith only [h,h1',hd]
  have hB₂ : |b₂|≤22*d := by
    have h := mul_le_mul_of_nonneg_right hη' hd
    linarith only [h,h2',hd]
  have hB₃ := R43_contact_third_buffer_numeric d K x X X₃ Y₃ b₁ b₂ b₃ hd hK
    (absTwo x e hX₁ he') (hX₂.trans he') (hX₃.trans he') (hY₃.trans he') hB₁ hB₂ hb₃
  have h₁₂ := R43_contact_buffer_numeric s d η a₀ a₁ a₂ b₁ b₂ hs hd hη hη' ha₀ ha₁ ha₂ h1' h2'
  change XG=s*a₁+b₁*a₀ at hG₁
  change YG=s*a₂+2*b₁*a₁+b₂*a₀ at hG₂
  change ZG=s*a₃+3*b₁*a₂+3*b₂*a₁+b₃*a₀ at hG₃
  rw [hG₁,hG₂,hG₃]
  refine ⟨h₁₂.1,h₁₂.2,?_⟩
  have H₀ : |s*a₃|≤2*s := by
    rw [abs_mul,abs_of_nonneg hs,mul_comm s]
    exact mul_le_mul_of_nonneg_right (absTwo a₃ η ha₃ hη') hs
  have hMul (b a L : ℝ) (hb : |b|≤ L) (ha : |a|≤2) (hL : 0≤ L) :
      |3*b*a|≤3*L*2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) ha (abs_nonneg _) (by positivity)
  have H₁ := hMul b₁ a₂ (5*d) hB₁ (absTwo a₂ η ha₂ hη') (by positivity)
  have H₂ := hMul b₂ a₁ (22*d) hB₂ (absTwo a₁ η ha₁ hη') (by positivity)
  have H₃ : |b₃*a₀|≤(149*d)*2 := by
    rw [abs_mul]
    exact mul_le_mul hB₃ (absTwo a₀ η ha₀ hη') (abs_nonneg _) (by positivity)
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add H₀ H₁)) H₂)) H₃).trans_eq (by ring))

#print axioms R43_linear_buffers_combined_numeric
end StrongMaximalEndpoint
