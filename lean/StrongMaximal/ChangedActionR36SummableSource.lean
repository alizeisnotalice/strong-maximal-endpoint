import StrongMaximal.ChangedActionR36SourceLedger
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace StrongMaximalEndpoint
open Filter Finset Asymptotics
open scoped BigOperators

noncomputable def R36_logCubeSource (t : ℕ) : ℝ :=
  (Real.log (t:ℝ))^6/(t:ℝ)^(3/2:ℝ)

theorem R36_logCubeSource_nonneg (t : ℕ) : 0≤R36_logCubeSource t := by
  unfold R36_logCubeSource
  positivity

theorem R36_logCubeSource_summable : Summable R36_logCubeSource := by
  have h := (isLittleO_log_rpow_rpow_atTop (6:ℝ) (s:=1/4) (by norm_num)).isBigO
  have hg : (fun x : ℝ => (Real.log x)^(6:ℝ)*x^(-(3/2:ℝ))) =O[atTop]
        (fun x => x^(1/4:ℝ)*x^(-(3/2:ℝ))) := h.mul (isBigO_refl _ _)
  have hg' : (fun x : ℝ => (Real.log x)^6/x^(3/2:ℝ)) =O[atTop]
        (fun x => x^(-(5/4:ℝ))) := by
    refine hg.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      have hx' : 0≤Real.log x := Real.log_nonneg hx.le
      rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_neg (by positivity : 0≤x)]
      exact (div_eq_mul_inv _ _).symm
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [← Real.rpow_add hx,show (1/4:ℝ)+(-(3/2:ℝ))= -(5/4:ℝ) by norm_num]
  apply summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num : -(5/4:ℝ)< -1))
  exact hg'.comp_tendsto tendsto_natCast_atTop_atTop

noncomputable def R36_calibratedSource (B : ℝ) (t : ℕ) : ℝ :=
  B*∑ j∈range t,R36_logCubeSource j

theorem R36_calibratedSource_step (B : ℝ) (t : ℕ) :
    R36_calibratedSource B (t+1)-R36_calibratedSource B t=B*R36_logCubeSource t := by
  unfold R36_calibratedSource
  rw [sum_range_succ]
  ring

theorem R36_calibratedSource_bounds (B : ℝ) (hB : 0≤B) (t : ℕ) :
    0≤R36_calibratedSource B t ∧ R36_calibratedSource B t≤B*∑' j,R36_logCubeSource j ∧
      R36_calibratedSource B t≤R36_calibratedSource B (t+1) := by
  refine ⟨mul_nonneg hB (sum_nonneg (fun i _ => R36_logCubeSource_nonneg i)),?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ hB
    exact R36_logCubeSource_summable.sum_le_tsum _ (fun i _ => R36_logCubeSource_nonneg i)
  · rw [← sub_nonneg,R36_calibratedSource_step]
    exact mul_nonneg hB (R36_logCubeSource_nonneg t)

#print axioms R36_logCubeSource_summable
#print axioms R36_calibratedSource_bounds
end StrongMaximalEndpoint
