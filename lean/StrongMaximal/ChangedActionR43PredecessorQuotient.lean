import StrongMaximal.ChangedActionR43PredecessorRelaxedSign

namespace StrongMaximalEndpoint

/-- Convert adjacent-layer h and B estimates to the actual Q comparison.
The actual predecessor h stays strictly positive; B need not be positive. -/
theorem R43_predecessor_ratio_numeric (h h' B B' c q ε E C : ℝ)
    (hc : 0< c) (hq : 0< q) (hh : c/q≤ h) (hC : 0≤ C)
    (hε : ε≤1/2) (hRat : |h'/h-1|≤ε)
    (hE : |B'-B|≤ E) (hQ : |B/h|≤ C) :
    0< h' ∧ |B'/h'-B/h|≤2*(q*E/c+C*ε) := by
  have hh₀ : 0< h := (by positivity : 0< c/q).trans_le hh
  have hE₀ : 0≤ E := (abs_nonneg _).trans hE
  have hε₀ : 0≤ε := (abs_nonneg _).trans hRat
  have hHalf : (1/2:ℝ)*h≤ h' := by
    apply (le_div_iff₀ hh₀).1
    linarith only [(abs_le.mp hRat).1,hε]
  have hh' : 0< h' := (by positivity : 0<(1/2:ℝ)*h).trans_le hHalf
  have hH : |h'-h|≤ε*h := by
    have e : (h'/h-1)*h=h'-h := by field_simp [hh₀.ne'] <;> ring
    rw [← e,abs_mul,abs_of_pos hh₀]
    exact mul_le_mul_of_nonneg_right hRat hh₀.le
  have he : B'/h'-B/h=((B'-B)-(B/h)*(h'-h))/h' := by
    field_simp [hh₀.ne',hh'.ne'] <;> ring
  refine ⟨hh',?_⟩
  rw [he,abs_div,abs_of_pos hh']
  have H : |B'-B-(B/h)*(h'-h)|≤ E+C*(ε*h) := by
    refine (abs_sub _ _).trans (add_le_add hE ?_)
    rw [abs_mul]
    exact mul_le_mul hQ hH (abs_nonneg _) hC
  refine (div_le_div_of_nonneg_right H hh'.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<(1/2:ℝ)*h) hHalf).trans ?_
  have e : (E+C*(ε*h))/((1/2:ℝ)*h)=2*(E/h+C*ε) := by
    field_simp [hh₀.ne'] <;> ring
  rw [e]
  have H := div_le_div_of_nonneg_left hE₀ (show 0< c/q by positivity) hh
  have e : E/(c/q)=q*E/c := by field_simp [hq.ne',hc.ne'] <;> ring
  rw [e] at H
  linarith only [H]

/-- If a current state is active and the adjacent Q difference is at most
δd, then the predecessor is in the relaxed-sign regime even when Q'>1. -/
theorem R43_predecessor_sign_from_ratio (Q Q' d δ : ℝ)
    (hQ : Q≤1) (h : |Q'-Q|≤δ*d) : -(δ*d)≤1-Q' := by
  have H := (abs_le.mp h).2
  linarith only [hQ,H]

#print axioms R43_predecessor_ratio_numeric
#print axioms R43_predecessor_sign_from_ratio
end StrongMaximalEndpoint
