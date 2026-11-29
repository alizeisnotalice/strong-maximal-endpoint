import StrongMaximal.ChangedActionR43DeficitNormJets

namespace StrongMaximalEndpoint
open scoped ContDiff

private theorem R43_normalized_exponential_sum (q F g h L : ℝ) (w : ℕ→ℝ) (j : ℕ)
    (hq : q≠0) (hg : g≠0) (hh : h≠0)
    (eq : L/F=(∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*q^(j-i)*w i)/g) :
    q*L/(q^j*F)=(q*h)*
      ∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*(w i/(q^i*(g*h))) := by
  have e : q*L/(q^j*F)=(q/(q^j))*(L/F) := by rw [div_mul_div_comm]
  rw [e,eq,Finset.sum_div,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i≤ j := by have H := Finset.mem_range.mp hi; omega
  have eq : q^j=q^i*q^(j-i) := by rw [← pow_add]; congr 1; omega
  rw [eq]
  field_simp [hq,hg,hh,pow_ne_zero i hq,pow_ne_zero (j-i) hq] <;> ring

set_option maxHeartbeats 6100000 in
theorem R43_actual_deficit_normalized_jets (a μ q e : ℝ) (N n : ℕ)
    (hN : 0< N) (ha : 0≤ a) (hμ : μ=1+Real.exp (-μ)) (hq : 0< q) (hq' : q≤1/12)
    (hscaled : |(1+q)*a|≤3)
    (hCut : (16:ℝ)^6≤((n+16:ℕ):ℝ)) (hSkew : (43:ℝ)^2≤((n+16:ℕ):ℝ))
    (hErr : R41_zeroConst≤(Real.pi*halfNormalFloor)*((n+16:ℕ):ℝ)) (he : 0≤ e) (he₁ : e≤1) :
    let t := n+16
    let r := (t:ℝ)*saddleMean a (-q)
    let f := R41_referenceDensity a t
    let A := fun u => R43_trueDeficit a N t (r+u)
    let h := fun u => A u/f (r+u)
    let g := actualCenteredTiltedDensity a (-q) (n+15)
    0< h 0 → |q*h 0-1|≤ e →
    (∀ i, 0< i → i≤3 → |iteratedDeriv i h 0/(q^i*h 0)|≤ e) →
    (∀ i, 0< i → i≤3 → |iteratedDeriv i g 0/(q^i*g 0)|≤ e) →
    ∀ j≤3, |q*iteratedDeriv j A 0/(q^j*f r)-1|≤129*e := by
  intro t r f A h g hh ha₀ hb hg j hj
  let u := fun i : ℕ => iteratedDeriv i g 0/(q^i*g 0)
  let v := fun i : ℕ => iteratedDeriv i h 0/(q^i*h 0)
  let w := fun i : ℕ => iteratedDeriv i (g*h) 0/(q^i*(g 0*h 0))
  have hg₀ : 0< g 0 := (by positivity [halfNormalFloor_pos] :
    0< halfNormalFloor/28/Real.sqrt ((n+16:ℕ):ℝ)).trans_le
      (R43_signed_centered_bounds a q n hq hq' hscaled hCut hSkew hErr).2.1
  have hu₀ : u 0=1 := by unfold u; simp [hg₀.ne']
  have hv₀ : v 0=1 := by unfold v; simp [hh.ne']
  have hw₀ : w 0=1 := by unfold w; simp [hh.ne',hg₀.ne']
  have hG : ContDiffAt ℝ 3 g 0 :=
    ((R43_signed_spatial_density_jets a q n hq.le hq' hscaled).1.of_le (by norm_num : (3:ℕ∞ω)≤4)).contDiffAt
  have hH : ContDiffAt ℝ 3 h 0 := (R43_contact_relative_deficit_spatial_recurrence a μ q N n
    hN ha hμ hq hq' hscaled hCut hSkew hErr).1
  have hWe (i : ℕ) (hi₀ : 0< i) (hi : i≤3) : |w i|≤8*e := by
    have eq := R43_normalized_product_jets g h q hG hH hg₀.ne' hh.ne' hq.ne' i hi
    change w i=∑ k ∈ Finset.range (i+1),(i.choose k:ℝ)*u k*v (i-k) at eq
    rw [eq]
    exact R43_small_product_jet_numeric u v e he he₁ hu₀ hv₀ hg hb i hi₀ hi
  have ha := (R43_actual_deficit_exponential_jets a μ q N n hN ha hμ hq hq' hscaled hCut hSkew hErr).2 j hj
  have hEq : q*iteratedDeriv j A 0/(q^j*f r)=(q*h 0)*∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*w i :=
    R43_normalized_exponential_sum q (f r) (g 0) (h 0) (iteratedDeriv j A 0)
      (fun i => iteratedDeriv i (g*h) 0) j hq.ne' hg₀.ne' hh.ne' ha
  exact R43_normalized_affine_jet_numeric (q*h 0) _ e w j hj he he₁ ha₀ hw₀ hWe hEq

#print axioms R43_actual_deficit_normalized_jets
end StrongMaximalEndpoint
