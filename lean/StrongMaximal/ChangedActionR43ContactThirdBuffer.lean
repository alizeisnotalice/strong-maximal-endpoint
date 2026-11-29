import StrongMaximal.ChangedActionR43PhysicalQuotientTransfer

namespace StrongMaximalEndpoint

/-- One more uniform normalized derivative bound for the all-action
Taylor step. Lower-order rates and the third-jet identity suffice. -/
theorem R43_contact_third_buffer_numeric (d K x X X₃ Y₃ b₁ b₂ b₃ : ℝ)
    (hd : 0≤d) (hK : 1≤K) (hx : |x|≤2) (hX : |X|≤1)
    (hX₃ : |X₃|≤1) (hY₃ : |Y₃|≤1)
    (h₁ : |b₁|≤5*d) (h₂ : |b₂|≤22*d)
    (he : b₃=d*(X₃-Y₃)-3*b₁*X/K-3*b₂*x/K) :
    |b₃|≤149*d := by
  have hp : 0<K := by linarith only [hK]
  have hD : |X₃-Y₃|≤2 := (abs_sub _ _).trans (by linarith only [hX₃,hY₃])
  have hz : |d*(X₃-Y₃)|≤2*d := by
    rw [abs_mul,abs_of_nonneg hd,mul_comm d]
    exact mul_le_mul_of_nonneg_right hD hd
  have hA (b a L M : ℝ) (hb : |b|≤ L) (ha : |a|≤ M) (hL : 0≤ L) :
      |3*b*a/K|≤3*L*M := by
    rw [abs_div,abs_of_pos hp,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤3)) ha
      (abs_nonneg _) (by positivity)
    apply (div_le_iff₀ hp).2
    have hM := (abs_nonneg a).trans ha
    exact h.trans (by
      have H := mul_le_mul_of_nonneg_left hK (show 0≤3*L*M by positivity)
      linarith only [H])
  have H₁ := hA b₁ X (5*d) 1 h₁ hX (by positivity)
  have H₂ := hA b₂ x (22*d) 2 h₂ hx (by positivity)
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hz H₁)) H₂).trans_eq (by ring))

#print axioms R43_contact_third_buffer_numeric
end StrongMaximalEndpoint
