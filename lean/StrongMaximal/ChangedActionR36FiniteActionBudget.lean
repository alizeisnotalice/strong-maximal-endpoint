import StrongMaximal.ChangedActionR36ActionGainBridge
import StrongMaximal.ChangedActionR36SignedLaplace

namespace StrongMaximalEndpoint

theorem R36_three_term_young {δ x y z : ℝ} (hδ : 0 < δ) :
    (x+y+z)^2≤(1+δ)*x^2+(2*(1+1/δ))*(y^2+z^2) := by
  have h := sq_nonneg (δ*x-(y+z))
  have h' : 2*x*(y+z)≤δ*x^2+(y+z)^2/δ := by
    have Q := (div_nonneg h hδ.le : 0≤(δ*x-(y+z))^2/δ)
    have e : (δ*x-(y+z))^2/δ=δ*x^2+(y+z)^2/δ-2*x*(y+z) := by
      field_simp [hδ.ne']
      <;> ring
    rw [e] at Q
    linarith only [Q]
  have hY : (y+z)^2≤2*(y^2+z^2) := by nlinarith only [sq_nonneg (y-z)]
  have hYY := mul_le_mul_of_nonneg_left hY (show 0≤1+1/δ by positivity)
  simp only [div_eq_mul_inv,one_mul] at h' hYY ⊢
  nlinarith only [h',hYY]

/-- The finite survival correction is paid at b²/N, without replacing
the actual slope by the density before completing the square. -/
theorem R36_finite_action_square_budget {p f d Q b N x err E ε δ : ℝ}
    (hp : 0 < p) (hf : 0 < f) (hN : 0 < N) (hε : ε<1) (hδ : 0 < δ)
    (hQ₀ : 0 ≤ Q) (hQ₁ : Q≤1) (hdQ : Q/N≤d) (hdf : (1-ε)*f≤d)
    (hE : 0 ≤ E) (herr : |err|≤f*E) :
    (p*(f*x/2+b*Q/N+err))^2/(2*((1-ε)*p*d))≤
      ((1+δ)/(1-ε)^2)*(p/8)*f*x^2+
      (p*(1+1/δ)/(1-ε))*(b^2/N+f*E^2/(1-ε)) := by
  let s := 1-ε
  let X := f*x/2
  let Y := b*Q/N
  let Z := err
  have hs : 0 < s := sub_pos.mpr hε
  have hd : 0 < d := (mul_pos hs hf).trans_le hdf
  have hsD : 0 < 2*s*d := by positivity
  have hY : Y^2/d≤b^2/N := by
    have hQQ : Q/N≤1/N := div_le_div_of_nonneg_right hQ₁ hN.le
    have hq : 0 ≤ Q/N := div_nonneg hQ₀ hN.le
    have H := mul_le_mul hdQ hQQ hq hd.le
    have hH := mul_le_mul_of_nonneg_left H (sq_nonneg b)
    apply (div_le_iff₀ hd).mpr
    unfold Y
    simp only [div_eq_mul_inv,one_mul] at hH ⊢
    nlinarith only [hH]
  have hZ : Z^2/d≤f*E^2/s := by
    have HH := pow_le_pow_left₀ (abs_nonneg err) herr 2
    rw [sq_abs,mul_pow] at HH
    exact ((div_le_div_of_nonneg_right HH hd.le).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hs hf) hdf)).trans_eq (by
        field_simp [hf.ne',hs.ne'] <;> ring)
  have hX : X^2/d≤f*x^2/(4*s) := by
    exact (div_le_div_of_nonneg_left (sq_nonneg X) (mul_pos hs hf) hdf).trans_eq (by
      unfold X
      field_simp [hf.ne',hs.ne']
      <;> ring)
  have H := R36_three_term_young (δ:=δ) (x:=X) (y:=Y) (z:=Z) hδ
  have hAll : (X+Y+Z)^2/d≤(1+δ)*(X^2/d)+(2*(1+1/δ))*(Y^2/d+Z^2/d) := by
    exact (div_le_div_of_nonneg_right H hd.le).trans_eq (by ring)
  have hFinal := hAll.trans (add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hY hZ) (by positivity)))
  change (p*(X+Y+Z))^2/(2*(s*p*d))≤_
  have e : (p*(X+Y+Z))^2/(2*(s*p*d)) = (p/(2*s))*((X+Y+Z)^2/d) := by
    field_simp [hp.ne',hs.ne',hd.ne']
  rw [e]
  refine (mul_le_mul_of_nonneg_left hFinal (by positivity)).trans_eq ?_
  change _ = ((1+δ)/s^2)*(p/8)*f*x^2+(p*(1+1/δ)/s)*(b^2/N+f*E^2/s)
  field_simp [hs.ne',hδ.ne',hN.ne']
  <;> ring

#print axioms R36_finite_action_square_budget
end StrongMaximalEndpoint
