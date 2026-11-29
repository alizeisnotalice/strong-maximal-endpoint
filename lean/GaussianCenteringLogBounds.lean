import GaussianPaperCentering

namespace StrongMaximalEndpoint
open Filter
open scoped Topology
set_option maxHeartbeats 1500000

theorem paperNormal_mills_bounds {z : ℝ} (hz : 0<z) :
    z*paperNormalPdf z/(1+z^2) ≤ paperNormalTail z ∧ paperNormalTail z ≤ paperNormalPdf z/z := by
  let d := Real.sqrt (2*Real.pi)
  have hd : 0<d := Real.sqrt_pos.2 (by positivity)
  obtain ⟨hlo,hhi⟩ := sharp_mills_bounds hz
  unfold paperNormalPdf paperNormalTail
  change z*(millsDensity z/d)/(1+z^2) ≤ millsTail z/d ∧
    millsTail z/d ≤ (millsDensity z/d)/z
  constructor
  · have he : z*(millsDensity z/d)/(1+z^2) = (z*millsDensity z/(1+z^2))/d := by ring
    rw [he]
    exact (div_le_div_iff_of_pos_right hd).2 hlo
  · have he : (millsDensity z/d)/z = (millsDensity z/z)/d := by ring
    rw [he]
    exact (div_le_div_iff_of_pos_right hd).2 hhi

noncomputable def paperCenterOffset (μ : ℝ) : ℝ :=
  -2*Real.log (Real.sqrt (2*Real.pi)) - Real.log μ

theorem paper_z_log_bounds {μ : ℝ} (hμ : 0<μ) {n : ℕ} (hn : 0<n)
    (hZ : 1≤paperZ μ n) :
    let L := Real.log (n:ℝ)
    let d := paperCenterOffset μ
    L+d - 2*Real.log (1+L+d) ≤ (paperZ μ n)^2 ∧ (paperZ μ n)^2 ≤ L+d := by
  intro L d
  let z := paperZ μ n
  let a := Real.sqrt (μ/(n:ℝ))
  let D := Real.sqrt (2*Real.pi)
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have ha : 0<a := Real.sqrt_pos.2 (div_pos hμ hnR)
  have hD : 0<D := Real.sqrt_pos.2 (by positivity)
  obtain ⟨hz,hE⟩ := paperZ_spec hμ hn
  have hTail : paperNormalTail z=a*z := hE
  obtain ⟨hlo,hhi⟩ := paperNormal_mills_bounds hz
  change z*paperNormalPdf z/(1+z^2) ≤ paperNormalTail z at hlo
  change paperNormalTail z≤paperNormalPdf z/z at hhi
  have h1 : a*z^2 ≤ paperNormalPdf z := by
    rw [hTail] at hhi
    have H := (le_div_iff₀ hz).1 hhi
    rwa [pow_two,←mul_assoc]
  have h2 : paperNormalPdf z≤a*(1+z^2) := by
    rw [hTail] at hlo
    have H := (div_le_iff₀ (by positivity : 0<1+z^2)).1 hlo
    have H' : z*paperNormalPdf z ≤ z*(a*(1+z^2)) := H.trans_eq (by ring)
    exact (mul_le_mul_iff_right₀ hz).1 H'
  have hloga : Real.log a=(Real.log μ-L)/2 := by
    unfold a L
    rw [Real.log_sqrt (div_nonneg hμ.le hnR.le),Real.log_div hμ.ne' hnR.ne']
  have hlogpdf : Real.log (paperNormalPdf z) = -(z^2/2)-Real.log D := by
    unfold paperNormalPdf millsDensity D
    rw [Real.log_div (Real.exp_pos _).ne' hD.ne',Real.log_exp]
  have hbase : a≤paperNormalPdf z := by
    apply le_trans _ h1
    have hs : 1≤z^2 := by nlinarith only [hZ,mul_nonneg (sub_nonneg.2 hZ) (show 0≤z+1 by positivity)]
    exact (by simpa using mul_le_mul_of_nonneg_left hs ha.le)
  have hU : z^2≤L+d := by
    have hL := Real.log_le_log ha hbase
    rw [hloga,hlogpdf] at hL
    dsimp only [d,paperCenterOffset,D] at hL ⊢
    linarith only [hL]
  refine ⟨?_,hU⟩
  have hp : 0 < paperNormalPdf z := div_pos (millsDensity_pos _) hD
  have hpU : paperNormalPdf z ≤ a*(1+L+d) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith only [hU]) ha.le)
  have hLa : 0<1+L+d := by nlinarith only [hU,sq_nonneg z]
  have hL' := Real.log_le_log hp hpU
  rw [hlogpdf,Real.log_mul ha.ne' hLa.ne',hloga] at hL'
  dsimp only [d,paperCenterOffset,D] at hL' ⊢
  linarith only [hL']
  
#print axioms paperNormal_mills_bounds
#print axioms paper_z_log_bounds
end StrongMaximalEndpoint
