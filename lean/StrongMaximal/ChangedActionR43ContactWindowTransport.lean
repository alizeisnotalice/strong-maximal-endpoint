import StrongMaximal.ChangedActionR43AdjacentDensityTransfer
import StrongMaximal.ChangedActionR43ActualRelaxedContact

namespace StrongMaximalEndpoint

/-- The relaxed contact gap and the positive contact buffer transport on
the finer d scale, including a varying variance and tilt denominator. -/
theorem R43_contact_transport_numeric (Q Q' K K' δ : ℝ)
    (hQ : 0<Q) (hQ' : Q ≤ 1) (hK : 1 ≤ K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hQi : |Q'-Q| ≤ δ*(Q/K)) (hKi : |K'/K-1| ≤ δ) :
    let d := Q/K
    let d' := Q'/K'
    let s := 1-Q
    let s' := max (1-Q') 0
    0<K' ∧ |s'-s| ≤ δ*d ∧ |d'-d| ≤ 4*δ*d := by
  intro d d' s s'
  have hK₀ : 0<K := by linarith only [hK]
  have hd : 0<d := by unfold d; positivity
  have hKL : K/2 ≤ K' := by
    have H := (abs_le.mp hKi).1
    have H' : (1/2:ℝ) ≤ K'/K := by linarith only [H,hδ']
    calc
      _ = (1/2:ℝ)*K := by ring
      _ ≤ _ := (le_div_iff₀ hK₀).1 H'
  have hK' : 0<K' := (by positivity : 0<K/2).trans_le hKL
  have hD : |d'-d| ≤ 4*δ*d := by
    have Eq : d'-d=((Q'-Q)-d*(K'-K))/K' := by
      unfold d d'
      field_simp [hK₀.ne',hK'.ne'] <;> ring
    have hΔ : |K'-K| ≤ δ*K := by
      have e : K'/K-1=(K'-K)/K := by rw [sub_div,div_self hK₀.ne']
      rw [e,abs_div,abs_of_pos hK₀] at hKi
      exact (div_le_iff₀ hK₀).1 hKi
    have HH : |(Q'-Q)-d*(K'-K)| ≤ δ*d+δ*d*K := by
      refine (abs_sub _ _).trans (add_le_add hQi ?_)
      rw [abs_mul,abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left hΔ hd.le).trans_eq (by ring)
    rw [Eq,abs_div,abs_of_pos hK']
    apply (div_le_iff₀ hK').2
    have H := mul_le_mul_of_nonneg_left hKL (show 0 ≤ 4*δ*d by positivity)
    have hm := mul_le_mul_of_nonneg_left hK (show 0 ≤ δ*d by positivity)
    nlinarith only [HH,H,hm]
  have hs : 0 ≤ s := sub_nonneg.mpr hQ'
  have hS : |s'-s| ≤ δ*d := by
    unfold s'
    by_cases h : 0 ≤ 1-Q'
    · rw [max_eq_left h]
      change |1-Q'-(1-Q)| ≤ _
      rw [show 1-Q'-(1-Q)= -(Q'-Q) by ring,abs_neg]
      exact hQi
    · rw [max_eq_right (le_of_not_ge h),zero_sub,abs_neg,abs_of_nonneg hs]
      have HH := (abs_le.mp hQi).2
      change 1-Q ≤ _
      linarith only [HH,lt_of_not_ge h]
  exact ⟨hK',hS,hD⟩

/-- Compare all three normalized jets against a current-layer scalar
anchor. The large d-error factor is still multiplied by the small
time-shift coefficient, never paid out of a vanishing s alone. -/
theorem R43_contact_jet_current_transport
    (s d s' d' δ e X Y Z : ℝ)
    (hs : 0 ≤ s) (hd : 0<d) (hs' : 0 ≤ s') (hd' : 0 ≤ d')
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/8) (he : 0 ≤ e) (he' : e ≤ 1/8)
    (hS : |s'-s| ≤ δ*d) (hD : |d'-d| ≤ 4*δ*d)
    (hX : |X-(s'+3*d')| ≤ e*(s'+5*d'))
    (hY : |Y-(s'+6*d')| ≤ e*(s'+12*d'))
    (hZ : |Z| ≤ 2*s'+461*d') :
    |X-(s+3*d)| ≤ (8*e+13*δ)*(s+d) ∧
    |Y-(s+6*d)| ≤ (19*e+25*δ)*(s+d) ∧
    |Z| ≤ 700*(s+d) := by
  have hA : s' ≤ s+δ*d := by linarith only [(abs_le.mp hS).2]
  have hB : d' ≤ (3/2)*d := by
    have H := mul_le_mul_of_nonneg_right hδ' hd.le
    linarith only [(abs_le.mp hD).2,H]
  have hAx : s'+5*d' ≤ 8*(s+d) := by
    have H := mul_le_mul_of_nonneg_right hδ' hd.le
    nlinarith only [hA,hB,H,hs,hd]
  have hAy : s'+12*d' ≤ 19*(s+d) := by
    have H := mul_le_mul_of_nonneg_right hδ' hd.le
    nlinarith only [hA,hB,H,hs,hd]
  have hdiff (k : ℝ) (hk : 0 ≤ k) : |(s'+k*d')-(s+k*d)| ≤ (1+4*k)*δ*d := by
    have e : (s'+k*d')-(s+k*d)=(s'-s)+k*(d'-d) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hk]
    exact (add_le_add hS (mul_le_mul_of_nonneg_left hD hk)).trans_eq (by ring)
  have heX := mul_le_mul_of_nonneg_left hAx he
  have heY := mul_le_mul_of_nonneg_left hAy he
  have eX : X-(s+3*d)=(X-(s'+3*d'))+((s'+3*d')-(s+3*d)) := by ring
  have eY : Y-(s+6*d)=(Y-(s'+6*d'))+((s'+6*d')-(s+6*d)) := by ring
  refine ⟨?_,?_,?_⟩
  · rw [eX]
    have H := (abs_add_le _ _).trans (add_le_add hX (hdiff 3 (by norm_num)))
    nlinarith only [H,heX,mul_nonneg hδ hs]
  · rw [eY]
    have H := (abs_add_le _ _).trans (add_le_add hY (hdiff 6 (by norm_num)))
    nlinarith only [H,heY,mul_nonneg hδ hs]
  · have H := mul_le_mul_of_nonneg_right hδ' hd.le
    nlinarith only [hZ,hA,hB,H,hs,hd]

#print axioms R43_contact_transport_numeric
#print axioms R43_contact_jet_current_transport
end StrongMaximalEndpoint
