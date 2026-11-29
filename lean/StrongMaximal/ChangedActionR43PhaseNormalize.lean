import StrongMaximal.ChangedActionR43PotentialPhaseJets

namespace StrongMaximalEndpoint

/-- Normalized phase jet. The reference point has z/(T ν q) close to -1.
The lower bound for the normalized potential allows the same estimates even
for a signed lower-order correction. -/
theorem R43_normalized_phase_jet (u δ e E₁ E₂ E₃ : ℝ)
    (he : 0≤ e) (he' : e≤1/8)
    (hu : |u+1|≤ e) (hδ : |δ|≤ e)
    (h₁ : |E₁|≤ e) (h₂ : |E₂|≤ e) (h₃ : |E₃|≤ e) :
    let d := u^2+δ
    (1/2:ℝ)≤ d ∧ |(2*u+E₁)/d+2|≤12*e ∧
      |E₂/d|≤2*e ∧ |E₃/d|≤2*e := by
  intro d
  have hu' : |u|≤9/8 := by
    rw [show u=(u+1)-1 by ring]
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith only [hu,he'])
  have hd : (1/2:ℝ)≤ d := by
    have hx := (abs_le.mp hu).2
    have hδ' := (abs_le.mp hδ).1
    unfold d
    nlinarith only [hx,hδ',he',sq_nonneg (u+7/8)]
  have hd' : 0<d := (by norm_num : (0:ℝ)<1/2).trans_le hd
  have hBound (z B : ℝ) (hz : |z|≤ B) : |z/d|≤2*B := by
    rw [abs_div,abs_of_pos hd']
    apply (div_le_iff₀ hd').2
    have H := mul_le_mul_of_nonneg_left hd (show 0≤2*B by linarith only [hz,abs_nonneg z])
    exact hz.trans (by linarith only [H])
  refine ⟨hd,?_,hBound _ _ h₂,hBound _ _ h₃⟩
  have hE : (2*u+E₁)/d+2=(2*u*(u+1)+E₁+2*δ)/d := by
    unfold d at *
    field_simp [hd'.ne'] <;> ring
  rw [hE]
  refine (hBound _ (6*e) ?_).trans_eq (by ring)
  have hU : |2*u*(u+1)|≤(9/4)*e := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hb := mul_le_mul hu' hu (abs_nonneg _) (by norm_num : (0:ℝ)≤9/8)
    linarith only [hb]
  have hD : |2*δ|≤2*e := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left hδ (by norm_num)
  have h := add_le_add ((abs_add_le _ _).trans (add_le_add hU h₁)) hD
  exact (abs_add_le _ _).trans (h.trans (by linarith only [he]))

#print axioms R43_normalized_phase_jet
end StrongMaximalEndpoint
