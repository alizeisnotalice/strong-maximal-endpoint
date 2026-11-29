import StrongMaximal.ChangedActionR43ActualAdjacentAuxRatio

namespace StrongMaximalEndpoint

private theorem R43_potential_ratio_reduce_numeric (α p T phase f J H src : ℝ) (hf : f≠0) :
    (α*(p*(T*(f*phase)+J*H))+src*f)/f=
      (α*p)*(T*phase)+(α*p)*H*(J/f)+src := by
  field_simp [hf] <;> ring

set_option maxHeartbeats 3200000 in
/-- Pointwise closed relative potential, away from zeros of the base density. -/
theorem R43_potential_ratio_pointwise (a ℓ α : ℝ) (s : ℕ→ℝ) (n : ℕ) (r : ℝ)
    (ha : 0≤ a) (hf : R41_referenceDensity a (n+3) r≠0) :
    let t := n+3
    let P := α*(actionP a/8)
    let J := R36_actualPairFullDensity a n r/R41_referenceDensity a t r
    R41_poissonPotential a ℓ α s t r/R41_referenceDensity a t r=
      P*((t:ℝ)*(r/(t:ℝ)-ℓ)^2)+(P*(R36_harmonic t-1))*J+s t := by
  intro t P J
  have e := R36_poisson_closed_pointwise ha ℓ n r
  change R41_poisson a ℓ t r=R36_closedPoisson a ℓ n r at e
  unfold R41_poissonPotential
  rw [e]
  let f := R41_referenceDensity a t r
  let L := R36_actualPairFullDensity a n r
  let H := R36_harmonic t-1
  let phase := (r/(t:ℝ)-ℓ)^2
  change (α*((actionP a/8)*((t:ℝ)*(f*phase)+L*H))+s t*f)/f=
    (α*(actionP a/8))*((t:ℝ)*phase)+(α*(actionP a/8))*H*(L/f)+s t
  exact R43_potential_ratio_reduce_numeric α (actionP a/8) (t:ℝ) phase f L H (s t) hf

private theorem R43_adjacent_potential_scalar (T P y ℓ x H J J' s s' B B' : ℝ)
    (hT : 0< T) (hP : 0≤ P) (hH : 0≤ H) (hL : H≤ Real.log T)
    (he : B=P*(T*((T*y+x)/T-ℓ)^2)+P*H*J+s)
    (he' : B'=P*((T+1)*((T+1)*y/(T+1)-ℓ)^2)+P*(H+1/(T+1))*J'+s') :
    |B-B'|≤ P*(2* |y-ℓ| * |x|+x^2/T+(y-ℓ)^2)+P*Real.log T* |J-J'|+
      P* |J'| /(T+1)+ |s-s'| := by
  have hT' : 0< T+1 := by linarith only [hT]
  have E : B-B'=P*(2*(y-ℓ)*x+x^2/T-(y-ℓ)^2)+P*H*(J-J')-
      P*J'/(T+1)+(s-s') := by
    rw [he,he']
    field_simp [hT.ne',hT'.ne'] <;> ring
  have q : |2*(y-ℓ)*x+x^2/T-(y-ℓ)^2|≤2* |y-ℓ| * |x|+x^2/T+(y-ℓ)^2 := by
    refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),
      abs_of_nonneg (by positivity : 0≤ x^2/T),abs_of_nonneg (sq_nonneg (y-ℓ))]
  have h₁ : |P*(2*(y-ℓ)*x+x^2/T-(y-ℓ)^2)|≤ P*(2* |y-ℓ| * |x|+x^2/T+(y-ℓ)^2) := by
    rw [abs_mul,abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_left q hP
  have h₂ : |P*H*(J-J')|≤ P*Real.log T* |J-J'| := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hP hH)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hP) (abs_nonneg _)
  have h₃ : |P*J'/(T+1)|≤ P* |J'| /(T+1) := by
    rw [abs_div,abs_mul,abs_of_pos hT',abs_of_nonneg hP]
  rw [E]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) le_rfl)

set_option maxHeartbeats 5600000 in
/-- Exact Poisson quadratic and harmonic one-step comparison at the actual
previous state r+x and the actual successor saddle. -/
theorem R43_actual_adjacent_potential_shift (a ℓ α y x : ℝ) (n : ℕ) (s : ℕ→ℝ)
    (ha : 0≤ a) (hP : 0≤α*(actionP a/8)) :
    let t := n+3
    let T := (t:ℝ)
    let r := T*y+x
    let R := ((t+1:ℕ):ℝ)*y
    let P := α*(actionP a/8)
    let f := R41_referenceDensity a t r
    let f' := R41_referenceDensity a (t+1) R
    let J := R36_actualPairFullDensity a n r/f
    let J' := R36_actualPairFullDensity a (n+1) R/f'
    let B := R41_poissonPotential a ℓ α s t r/f
    let B' := R41_poissonPotential a ℓ α s (t+1) R/f'
    f≠0 → f'≠0 →
    |B-B'|≤ P*(2* |y-ℓ| * |x|+x^2/T+(y-ℓ)^2)+P*Real.log T* |J-J'|+
      P* |J'| /(T+1)+ |s t-s (t+1)| := by
  intro t T r R P f f' J J' B B' hf hf'
  have hT : 0< T := by unfold T t; positivity
  obtain ⟨hH,hL⟩ := R41_R36_harmonic_bounds t (by unfold t; omega)
  have ht : n+1+3=t+1 := by unfold t; omega
  have hR : ((t+1:ℕ):ℝ)=T+1 := by unfold T; push_cast; rfl
  have e : B=P*(T*((T*y+x)/T-ℓ)^2)+P*(R36_harmonic t-1)*J+s t :=
    R43_potential_ratio_pointwise a ℓ α s n r ha hf
  have e' := R43_potential_ratio_pointwise a ℓ α s (n+1) R ha (by simpa only [ht] using hf')
  simp only [ht] at e'
  change B'=P*(((t+1:ℕ):ℝ)*(R/((t+1:ℕ):ℝ)-ℓ)^2)+P*(R36_harmonic (t+1)-1)*J'+s (t+1) at e'
  have hstep : R36_harmonic (t+1)-1=(R36_harmonic t-1)+1/(T+1) := by
    unfold R36_harmonic T
    rw [Finset.sum_range_succ]
    ring
  unfold R at e'
  rw [hR,hstep] at e'
  exact R43_adjacent_potential_scalar T P y ℓ x (R36_harmonic t-1) J J' (s t) (s (t+1)) B B'
    hT hP hH hL e e'

#print axioms R43_potential_ratio_pointwise
#print axioms R43_actual_adjacent_potential_shift
end StrongMaximalEndpoint
