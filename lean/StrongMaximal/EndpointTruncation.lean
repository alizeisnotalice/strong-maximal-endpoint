import StrongMaximal.Basic
import Mathlib

namespace StrongMaximalEndpoint
open Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 1200000

def profileBox (n k : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, |x i|≤(k:ℝ)}

theorem measurableSet_profileBox (n k : ℕ) : MeasurableSet (profileBox n k) := by
  have he : profileBox n k=⋂ i : Fin n, {x : Fin n →ℝ | |x i|≤(k:ℝ)} := by ext x; simp [profileBox]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const

theorem profileBox_mono (n : ℕ) : Monotone (profileBox n) := by
  intro k l h x hx i
  exact (hx i).trans (by exact_mod_cast h)

noncomputable def boundedCut {n : ℕ} (f : (Fin n → ℝ) → ℝ) (k : ℕ) (x : Fin n → ℝ) : ℝ := by
  classical
  exact if x∈profileBox n k then min |f x| (k:ℝ) else 0

theorem measurable_boundedCut {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (boundedCut f k) := by
  unfold boundedCut
  exact Measurable.ite (measurableSet_profileBox n k) ((continuous_abs.measurable.comp hf).min measurable_const) measurable_const

theorem boundedCut_range {n : ℕ} (f : (Fin n → ℝ) → ℝ) (k : ℕ) (x : Fin n → ℝ) :
    0≤boundedCut f k x ∧ boundedCut f k x≤(k:ℝ) ∧ boundedCut f k x≤|f x| := by
  unfold boundedCut
  split_ifs with h
  · exact ⟨le_min (abs_nonneg _) (by positivity),min_le_right _ _,min_le_left _ _⟩
  · exact ⟨le_rfl,by positivity,abs_nonneg _⟩

theorem boundedCut_mono {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Monotone (boundedCut f) := by
  intro k l h x
  by_cases hx : x∈profileBox n k
  · have hxl := profileBox_mono n h hx
    unfold boundedCut
    rw [if_pos hx,if_pos hxl]
    exact min_le_min le_rfl (by exact_mod_cast h)
  · simp only [boundedCut,if_neg hx]
    exact (boundedCut_range f l x).1

theorem boundedCut_iSup {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (⨆ k : ℕ, ENNReal.ofReal (boundedCut f k x)) = ENNReal.ofReal |f x| := by
  let k : ℕ := ⌈|f x|⌉₊ + ∑ i : Fin n, ⌈|x i|⌉₊
  have hk0 : |f x|≤(k:ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.le_add_right (⌈|f x|⌉₊) _))
  have hbox : x∈profileBox n k := by
    intro i
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈|x i|⌉₊≤k from
      (Finset.single_le_sum (f := fun j : Fin n => ⌈|x j|⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  apply le_antisymm
  · exact iSup_le fun j => ENNReal.ofReal_le_ofReal (boundedCut_range f j x).2.2
  · have h : boundedCut f k x=|f x| := by unfold boundedCut; rw [if_pos hbox,min_eq_left hk0]
    rw [←h]
    exact le_iSup (fun j => ENNReal.ofReal (boundedCut f j x)) k

theorem strongMax_boundedCut_iSup {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (x : Fin n → ℝ) : strongMax n f x = ⨆ k : ℕ, strongMax n (boundedCut f k) x := by
  unfold strongMax
  have H (S : RectsAt n x) :
      (∫⁻ y in Icc S.1.lo S.1.hi, ENNReal.ofReal |f y|) =
        ⨆ k, ∫⁻ y in Icc S.1.lo S.1.hi, ENNReal.ofReal |boundedCut f k y| := by
    let F (k : ℕ) (y : Fin n → ℝ) := ENNReal.ofReal |boundedCut f k y|
    have hF : ∀ k, Measurable (F k) := fun k =>
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_boundedCut hf k))
    have hmon : Monotone F := by
      intro k l h y
      unfold F
      rw [abs_of_nonneg (boundedCut_range f k y).1,abs_of_nonneg (boundedCut_range f l y).1]
      exact ENNReal.ofReal_le_ofReal (boundedCut_mono f h y)
    change _ = ⨆ k, ∫⁻ y in Icc S.1.lo S.1.hi, F k y
    rw [←lintegral_iSup hF hmon]
    apply lintegral_congr
    intro y
    have hy : (⨆ k, F k y)=⨆ k, ENNReal.ofReal (boundedCut f k y) := by
      apply iSup_congr
      intro k
      unfold F
      rw [abs_of_nonneg (boundedCut_range f k y).1]
    rw [hy,boundedCut_iSup]
  simp_rw [H,ENNReal.iSup_div]
  rw [iSup_comm]

theorem strongMax_boundedCut_mono {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Monotone (fun k => strongMax n (boundedCut f k) x) := by
  intro k l h
  unfold strongMax
  apply iSup_mono
  intro S
  have H :
      (∫⁻ y in Icc S.1.lo S.1.hi, ENNReal.ofReal |boundedCut f k y|) ≤
        ∫⁻ y in Icc S.1.lo S.1.hi, ENNReal.ofReal |boundedCut f l y| := by
    apply lintegral_mono
    intro y
    change ENNReal.ofReal |boundedCut f k y| ≤ ENNReal.ofReal |boundedCut f l y|
    rw [abs_of_nonneg (boundedCut_range f k y).1,abs_of_nonneg (boundedCut_range f l y).1]
    exact ENNReal.ofReal_le_ofReal (boundedCut_mono f h y)
  gcongr

/-- From estimates for bounded profiles supported in finite coordinate boxes
to the actual paper endpoint constant over all admissible inputs. -/
theorem endpointConst_le_of_bounded_box {n : ℕ} (K : ℝ≥0∞)
    (h : ∀ (g : (Fin n → ℝ) → ℝ), Measurable g → (∀ x, 0≤g x) →
      (∃ B : ℝ, ∀ x, g x≤B) →
      (∃ k : ℕ, ∀ x∉profileBox n k, g x=0) →
      volume {x | 1 < strongMax n g x} ≤
        K*(∫⁻ x, ENNReal.ofReal (Phi n (g x)))) :
    endpointConst n ≤ K := by
  unfold endpointConst
  apply iSup_le
  intro f
  apply iSup_le
  intro hf
  let I := ∫⁻ x, ENNReal.ofReal (Phi n |f x|)
  have hI : I ≠ 0 := hf.2.1.ne'
  have hI' : I ≠ ∞ := hf.2.2
  have hU : {x | 1 < strongMax n f x} = ⋃ k : ℕ, {x | 1 < strongMax n (boundedCut f k) x} := by
    ext x
    simp [strongMax_boundedCut_iSup hf.1 x,lt_iSup_iff]
  have hmono : Monotone (fun k : ℕ => {x | 1 < strongMax n (boundedCut f k) x}) :=
    fun _ _ hk x hx => hx.trans_le (strongMax_boundedCut_mono f x hk)
  apply (ENNReal.div_le_iff hI hI').2
  rw [hU,hmono.measure_iUnion]
  apply iSup_le
  intro k
  have hcut := h (boundedCut f k) (measurable_boundedCut hf.1 k)
    (fun x => (boundedCut_range f k x).1)
    ⟨(k:ℝ),fun x => (boundedCut_range f k x).2.1⟩
    ⟨k,fun x hx => by unfold boundedCut; rw [if_neg hx]⟩
  have hbudget : (∫⁻ x, ENNReal.ofReal (Phi n (boundedCut f k x))) ≤ I := by
    apply lintegral_mono
    intro x
    have hh := boundedCut_range f k x
    exact ENNReal.ofReal_le_ofReal
      ((Phi_strictMonoOn n).monotoneOn (mem_Ici.2 hh.1) (mem_Ici.2 (abs_nonneg _)) hh.2.2)
  exact hcut.trans (by gcongr)

#print axioms boundedCut_iSup
#print axioms strongMax_boundedCut_iSup
#print axioms endpointConst_le_of_bounded_box
end StrongMaximalEndpoint
