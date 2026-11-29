import StrongMaximal.ChangedActionR44EndpointLimsup
import StrongMaximal.Main
import GaussianPaperCentering
import StrongMaximal.Mills
namespace StrongMaximalEndpoint
open MeasureTheory
private theorem tails_eq (z : ℝ) : paperNormalTail z = gaussTail z := by
  rw [gaussTail_eq_setIntegral]
  simp only [paperNormalTail, millsTail, div_eq_mul_inv]
  rw [mul_comm, ← integral_const_mul]
  congr 1
  funext x
  unfold gaussPhi millsDensity
  congr 2
  ring
theorem paperZ_eq_zOf {n : ℕ} (hn : 2 ≤ n) : paperZ mu n = zOf n := by
  obtain ⟨z, _, hu⟩ := existsUnique_zOf n hn
  have hn' : 0 < n := by omega
  obtain ⟨hp, he⟩ := paperZ_spec (lt_trans zero_lt_one one_lt_mu) hn'
  rw [tails_eq] at he
  exact (hu _ ⟨hp, he⟩).trans (hu _ ⟨zOf_pos hn, zOf_spec hn⟩).symm
#print axioms paperZ_eq_zOf

/-- Upper half of the manuscript's logarithmic bracket, expressed in the
same `Eexp`, `dOf`, and `cHi` used by the rest of the Lean development. -/
theorem endpointConst_log_coefficient_upper :
    Filter.limsup (fun n : ℕ => (Eexp (fun k => (endpointConst k).toReal) n : EReal))
      Filter.atTop ≤ (cHi : EReal) := by
  have h := (R44_actual_endpoint_upper_limsup mu mu_eq).2
  have heq : (fun n : ℕ => (Eexp (fun k => (endpointConst k).toReal) n : EReal))
      =ᶠ[Filter.atTop] (fun n : ℕ => (R44_endpoint_normalized_log mu endpointConst n : EReal)) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    simp only [Eexp, dOf, R44_endpoint_normalized_log, paperZ_eq_zOf hn]
  rw [Filter.limsup_congr heq]
  simpa only [cHi] using h

#print axioms endpointConst_log_coefficient_upper
end StrongMaximalEndpoint
