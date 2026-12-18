import MMT.Comparison
import MMT.ExamplePower
import MMT.Optimal
import MMT.Grouped

/-!
# Four actual summands with unbounded separation

The family below always has exactly four summands. Each step takes a
Cartesian power of every set, with no change of the starting set before
optimizing. Fractional covers have nonnegative real weights. The grouped
optimization ranges over partitions and layer sizes.
-/
namespace MMT
open Finset Filter
noncomputable section

section Powers
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
variable {A : Finset G} {B : ι → Finset G}

omit [DecidableEq ι] in
private theorem cost_pow (n : ℕ) (w : Finset ι → ℝ) :
    cost (logRate (boxPow n A) (fun i => boxPow n (B i))) w =
    (n : ℝ) * cost (logRate A B) w := by
  simp only [cost, logRate, rate_boxPow, Real.log_pow, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype ι] in
private theorem layer_pow (n : ℕ) (P : Finset (Finset ι)) (l : ℕ) :
    layerCost (logRate (boxPow n A) (fun i => boxPow n (B i))) P l =
    (n : ℝ) * layerCost (logRate A B) P l := by
  simp only [layerCost, logRate, rate_boxPow, Real.log_pow, ← mul_sum, mul_div_assoc]

/-- Optimization commutes with taking Cartesian powers, for both bounds. -/
theorem bounds_boxPow [Nonempty ι] (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) (n : ℕ) :
    fractionalBound (boxPow n A) (fun i => boxPow n (B i)) = fractionalBound A B ^ n ∧
    groupedBound (boxPow n A) (fun i => boxPow n (B i)) = groupedBound A B ^ n := by
  obtain ⟨⟨w, hw, he⟩, hm⟩ := fracLog_min (logRate_nonneg ha hb)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  constructor
  · unfold fractionalBound
    rw [← Real.exp_nat_mul, ← he, ← cost_pow]
    apply congrArg Real.exp
    apply fracLog_eq hw
    intro v hv
    rw [cost_pow, cost_pow, he]
    exact mul_le_mul_of_nonneg_left (hm v hv) hn
  · obtain ⟨⟨P, l, hp, hl, hle, heq⟩, hmin⟩ := groupLog_min (logRate A B)
    obtain ⟨⟨Q, m, hq, h, h', hpow⟩, hmin'⟩ :=
      groupLog_min (logRate (boxPow n A) (fun i => boxPow n (B i)))
    unfold groupedBound
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    apply le_antisymm
    · rw [← heq, ← layer_pow]
      exact hmin' P l hp hl hle
    · rw [← hpow, layer_pow]
      exact mul_le_mul_of_nonneg_left (hmin Q m hq h h') hn
end Powers

namespace Example
set_option synthInstance.maxSize 512

theorem logRate_eq : logRate A B = logTable := by
  funext I
  rw [logRate, rate_eq, logTable]

theorem log_optima :
    fracLog (logRate A B) = cost logTable star ∧
    groupLog (logRate A B) = Real.log (15 * (625 / 63)) := by
  rw [logRate_eq]
  refine ⟨fracLog_eq star_cover star_min, ?_⟩
  have h : logTable univ = Real.log (15 * (625 / 63)) := by simp [logTable, table]
  refine (groupLog_eq ?_).trans h
  intro P l hp hl hle
  exact h.le.trans (grouped_lower hp hl hle)

/-- Both optimal upper bounds and the true growth for the very same sets. -/
theorem exact_values :
    mu A B = 5 ∧
    fractionalBound A B = (625 / 63) * (5 * (625 / 63) : ℝ) ^ (2 / 3 : ℝ) ∧
    groupedBound A B = 15 * (625 / 63) := by
  refine ⟨mu_eq, ?_, ?_⟩
  · rw [fractionalBound, log_optima.1, star_cost, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 625 / 63),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5 * (625 / 63)), mul_comm (2/3 : ℝ)]
  · rw [groupedBound, log_optima.2, Real.exp_log (by norm_num)]

/-- Equality in the optimal product holds exactly at the stated four weights. -/
theorem unique_optimum (w : Finset (Fin 4) → ℝ) (hw : IsCover w) :
    (∏ I, rate A B I ^ w I) = fractionalBound A B ↔ w = star := by
  rw [← exp_cost hA hB, fractionalBound, log_optima.1, logRate_eq, Real.exp_injective.eq_iff]
  exact ⟨star_unique w hw, fun h => by rw [h]⟩

theorem strict : fractionalBound A B < groupedBound A B := by
  rw [fractionalBound, groupedBound, log_optima.1, log_optima.2]
  exact Real.exp_lt_exp.mpr star_strict

theorem ratio_gt_one : 1 < groupedBound A B / fractionalBound A B :=
  (one_lt_div (Real.exp_pos _)).mpr strict

/-- The separation tends to infinity along the explicit finite-group family. -/
theorem ratio_tendsto :
    Tendsto (fun n : ℕ => groupedBound (boxPow n A) (fun i => boxPow n (B i)) /
      fractionalBound (boxPow n A) (fun i => boxPow n (B i))) atTop atTop := by
  simp only [(bounds_boxPow hA hB _).1, (bounds_boxPow hA hB _).2, ← div_pow]
  exact tendsto_pow_atTop_atTop_of_one_lt ratio_gt_one

end Example

set_option synthInstance.maxSize 512 in
/-- Proposition 2, final assertion. The threshold is arbitrary, and no
assumption on a hypothetical table of sumset cardinalities is needed. -/
theorem comparison_four (M : ℝ) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : DecidableEq H) (_ : Fintype H)
      (U : Finset H) (V : Fin 4 → Finset H),
      U.Nonempty ∧ (∀ i, (V i).Nonempty) ∧ M < groupedBound U V / fractionalBound U V := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M Example.ratio_gt_one
  refine ⟨Fin n → Example.Ambient, inferInstance, inferInstance, inferInstance,
    boxPow n Example.A, fun i => boxPow n (Example.B i), boxPow_nonempty Example.hA n,
    fun i => boxPow_nonempty (Example.hB i) n, ?_⟩
  rw [(bounds_boxPow Example.hA Example.hB n).1, (bounds_boxPow Example.hA Example.hB n).2,
    ← div_pow]
  exact hn

end
end MMT
