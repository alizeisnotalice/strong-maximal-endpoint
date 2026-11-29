import StrongMaximal.ChangedActionR43DeficitPhysicalJets
import StrongMaximal.ChangedActionR43DeficitNormalizedValue

namespace StrongMaximalEndpoint
open scoped ContDiff

theorem R43_normalized_product_jets (f g : ℝ→ℝ) (q : ℝ)
    (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0)
    (hf₀ : f 0≠0) (hg₀ : g 0≠0) (hq : q≠0) :
    let u := fun i : ℕ => iteratedDeriv i f 0/(q^i*f 0)
    let v := fun i : ℕ => iteratedDeriv i g 0/(q^i*g 0)
    ∀ j≤3, iteratedDeriv j (f*g) 0/(q^j*(f 0*g 0))=
      ∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*u i*v (j-i) := by
  intro u v j hj
  have H : (j:ℕ∞ω)≤3 := by exact_mod_cast hj
  rw [iteratedDeriv_mul (hf.of_le H) (hg.of_le H),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i≤ j := by have H := Finset.mem_range.mp hi; omega
  unfold u v
  have eq : q^j=q^i*q^(j-i) := by rw [← pow_add]; congr 1; omega
  rw [eq]
  field_simp [hf₀,hg₀,pow_ne_zero i hq,pow_ne_zero (j-i) hq] <;> ring

/-- Bounds for the normalized product derivatives through order three,
with the two zeroth-order terms exactly one. -/
theorem R43_small_product_jet_numeric (u v : ℕ→ℝ) (e : ℝ)
    (he : 0≤ e) (he₁ : e≤1) (hu₀ : u 0=1) (hv₀ : v 0=1)
    (hu : ∀ i, 0< i → i≤3 → |u i|≤ e) (hv : ∀ i, 0< i → i≤3 → |v i|≤ e) :
    ∀ j, 0< j → j≤3 →
      |∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*u i*v (j-i)|≤8*e := by
  intro j hj₀ hj
  have hterm (i : ℕ) (hi : i∈Finset.range (j+1)) : |u i*v (j-i)|≤ e := by
    have h : i≤ j := by have H := Finset.mem_range.mp hi; omega
    by_cases h0 : i=0
    · subst i
      simpa only [hu₀,one_mul,Nat.sub_zero] using hv j hj₀ hj
    by_cases h1 : i=j
    · subst i
      simpa only [hv₀,mul_one,Nat.sub_self] using hu j hj₀ hj
    have a := hu i (by omega) (by omega)
    have b := hv (j-i) (by omega) (by omega)
    rw [abs_mul]
    exact (mul_le_mul a (b.trans he₁) (abs_nonneg _) he).trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*e := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hterm i hi) (Nat.cast_nonneg _)
    _ = (2:ℝ)^j*e := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      have h := pow_le_pow_right₀ (show 1≤(2:ℝ) by norm_num) hj
      exact h.trans_eq (by norm_num)) he

theorem R43_normalized_affine_jet_numeric (a₀ a e : ℝ) (w : ℕ→ℝ) (j : ℕ)
    (hj : j≤3) (he : 0≤ e) (he₁ : e≤1) (ha₀ : |a₀-1|≤ e)
    (hw₀ : w 0=1) (hw : ∀ i, 0< i → i≤3 → |w i|≤8*e)
    (eq : a=a₀*∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*w i) :
    |a-1|≤129*e := by
  let S := ∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*w i
  have hS : |S-1|≤64*e := by
    have E : S-1 = ∑ i ∈ Finset.range (j+1),
        (j.choose i:ℝ)*(if i=0 then 0 else w i) := by
      have e0 : S = (∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*(if i=0 then 0 else w i))+
          (∑ i ∈ Finset.range (j+1),if i=0 then (1:ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        unfold S
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i=0
        · subst i; simp [hw₀]
        · simp [h]
      rw [e0]
      simp [Finset.mem_range]
    rw [E]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1),(j.choose i:ℝ)*(8*e) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        by_cases hi₀ : i=0
        · simp [hi₀,he]
        · have h := Finset.mem_range.mp hi
          simpa only [if_neg hi₀] using hw i (by omega) (by omega)
      _ = (2:ℝ)^j*(8*e) := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose j
      _ ≤ _ := by
        have hA : (2:ℝ)^j≤8 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
        have h := mul_le_mul_of_nonneg_right hA (show 0≤8*e by positivity)
        linarith only [h]
  have hA : |a₀|≤2 := by
    rw [show a₀=a₀-1+1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [ha₀,he₁])
  rw [show a-1=a₀*(S-1)+(a₀-1) by change a=a₀*S at eq; rw [eq]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have H := mul_le_mul hA hS (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  linarith only [H,ha₀]

#print axioms R43_normalized_product_jets
#print axioms R43_small_product_jet_numeric
#print axioms R43_normalized_affine_jet_numeric
end StrongMaximalEndpoint
