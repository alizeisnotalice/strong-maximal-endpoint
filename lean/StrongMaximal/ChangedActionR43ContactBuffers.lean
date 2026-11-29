import StrongMaximal.ChangedActionR43ContactHigherError
import StrongMaximal.ChangedActionR43ContactSlopeNormalize

namespace StrongMaximalEndpoint

/-- Normalized product-rule transfer. For F₀ = s A and s = 1 - Q,
the aᵢ are the jets of A in units f q^(i-1); bᵢ are the positive
orders of s in units q^i. Keep s, d and both lower-order buffers
separate. This does not establish the input jet estimates for Q. -/
theorem R43_contact_buffer_numeric (s d e a₀ a₁ a₂ b₁ b₂ : ℝ)
    (hs : 0≤ s) (hd : 0≤d) (he : 0≤ e) (he₁ : e≤1)
    (ha₀ : |a₀-1|≤ e) (ha₁ : |a₁-1|≤ e) (ha₂ : |a₂-1|≤ e)
    (hb₁ : |b₁-3*d|≤ e*d) (hb₂ : |b₂|≤ e*d) :
    |s*a₁+b₁*a₀-(s+3*d)|≤ e*(s+5*d) ∧
    |s*a₂+2*b₁*a₁+b₂*a₀-(s+6*d)|≤ e*(s+12*d) := by
  have hA (a : ℝ) (h : |a-1|≤ e) : |a|≤2 := by
    rw [show a=a-1+1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [h,he₁])
  have hb (a : ℝ) (ha : |a-1|≤ e) : |b₁*a-3*d|≤5*(e*d) := by
    have eq : b₁*a-3*d=(b₁-3*d)*a+(3*d)*(a-1) := by ring
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤3*d)]
    have hA' := mul_le_mul hb₁ (hA a ha) (abs_nonneg _) (by positivity)
    have hB' := mul_le_mul_of_nonneg_left ha (by positivity : 0≤3*d)
    linarith only [hA',hB']
  have hB₂ : |b₂*a₀|≤2*(e*d) := by
    rw [abs_mul]
    have h := mul_le_mul hb₂ (hA a₀ ha₀) (abs_nonneg _) (by positivity)
    linarith only [h]
  constructor
  · rw [show s*a₁+b₁*a₀-(s+3*d)=s*(a₁-1)+(b₁*a₀-3*d) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hs]
    have hS := mul_le_mul_of_nonneg_left ha₁ hs
    have hB := hb a₀ ha₀
    linarith only [hS,hB]
  · rw [show s*a₂+2*b₁*a₁+b₂*a₀-(s+6*d)=s*(a₂-1)+2*(b₁*a₁-3*d)+b₂*a₀ by ring]
    refine (abs_add_le _ _).trans ?_
    have H := abs_add_le (s*(a₂-1)) (2*(b₁*a₁-3*d))
    rw [abs_mul,abs_of_nonneg hs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
    have hB := hb a₁ ha₁
    have hS := mul_le_mul_of_nonneg_left ha₂ hs
    linarith only [H,hB,hS,hB₂]

/-- Quotient reduction in scaled coordinates K = T ν q². x and y
are the first logarithmic slopes of the relative deficit and of B=U/f,
in units q/K. The bᵢ are the jets of 1-Q in units q^i.
The last error is quadratic in the contact scale K⁻¹. -/
theorem R43_contact_quotient_buffer_numeric (Q K e x y X Y b₁ b₂ : ℝ)
    (hQ : 0≤Q) (hK : 0<K) (he : 0≤e) (he₁ : e≤ 1)
    (hx : |x-1|≤ e) (hy : |y+2|≤ e)
    (hX : |X|≤ e) (hY : |Y|≤ e)
    (hb₁ : b₁=(Q/K)*(x-y))
    (hb₂ : b₂=(Q/K)*(X-Y-2*(x-y)*x/K)) :
    |b₁-3*(Q/K)|≤(2*e)*(Q/K) ∧
    |b₂|≤(2*e+20/K)*(Q/K) := by
  have hq : 0≤Q/K := by positivity
  have hxy : |x-y-3|≤ 2*e := by
    rw [show x-y-3=(x-1)-(y+2) by ring]
    exact (abs_sub _ _).trans (by linarith only [hx,hy])
  have hxy' : |x-y|≤ 5 := by
    rw [show x-y=x-y-3+3 by ring]
    exact (abs_add_le _ _).trans (by norm_num; linarith only [hxy,he₁])
  have hx' : |x|≤ 2 := by
    rw [show x=x-1+1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hx,he₁])
  constructor
  · rw [hb₁,show Q/K*(x-y)-3*(Q/K)=Q/K*(x-y-3) by ring,abs_mul,abs_of_nonneg hq,mul_comm (2*e)]
    exact mul_le_mul_of_nonneg_left hxy hq
  · rw [hb₂,abs_mul,abs_of_nonneg hq,mul_comm (2*e+20/K)]
    apply mul_le_mul_of_nonneg_left _ hq
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos hK,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤ 2)]
    have h := mul_le_mul hxy' hx' (abs_nonneg x) (by norm_num : (0:ℝ)≤ 5)
    have h' : 2* |x-y| * |x|≤ 20 := by linarith only [h]
    have hI : |X-Y|≤ 2*e := (abs_sub _ _).trans (by linarith only [hX,hY])
    exact add_le_add hI (div_le_div_of_nonneg_right h' hK.le)

#print axioms R43_contact_buffer_numeric
#print axioms R43_contact_quotient_buffer_numeric
end StrongMaximalEndpoint
