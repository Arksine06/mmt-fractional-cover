import MMT.Comparison

/-!
# Convex combinations of complete layers

In logarithmic coordinates the cost of the average weight vector equals
the average cost. In particular, mixing grouped layers cannot improve the
best grouped bound on the original starting set.
-/

namespace MMT
open Finset

variable {ι κ G : Type*} [Fintype ι] [DecidableEq ι]
variable {J : Finset κ} {a : κ → ℝ} {w : κ → Finset ι → ℝ}

/-- Fractional covers are closed under finite convex combinations. -/
theorem cover_mixture (ha : ∀ j ∈ J, 0 ≤ a j) (hs : ∑ j ∈ J, a j = 1)
    (hw : ∀ j ∈ J, IsCover (w j)) :
    IsCover (fun I => ∑ j ∈ J, a j * w j I) := by
  refine ⟨sum_eq_zero fun j hj => by rw [(hw j hj).1, mul_zero], ?_, ?_⟩
  · exact fun I => sum_nonneg fun j hj => mul_nonneg (ha j hj) ((hw j hj).2.1 I)
  · intro i
    rw [sum_comm]
    refine hs.ge.trans (sum_le_sum fun j hj => ?_)
    rw [← mul_sum]
    exact le_mul_of_one_le_right (ha j hj) ((hw j hj).2.2 i)

omit [DecidableEq ι] in
theorem cost_mixture (c : Finset ι → ℝ) :
    cost c (fun I => ∑ j ∈ J, a j * w j I) = ∑ j ∈ J, a j * cost c (w j) := by
  simp only [cost, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

variable [Nonempty ι]

/-- Every weight vector representing a grouped layer has cost at least the
grouped optimum. This also holds for any convex combination of these vectors.
The existence of weight vectors for every legal layer is layer_partition. -/
theorem groupLog_le_mixture (c : Finset ι → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j) (hs : ∑ j ∈ J, a j = 1)
    (hw : ∀ j ∈ J, ∃ P l, IsGrouping P ∧ 1 ≤ l ∧ l ≤ P.card ∧
      cost c (w j) = layerCost c P l) :
    groupLog c ≤ cost c (fun I => ∑ j ∈ J, a j * w j I) := by
  rw [cost_mixture]
  calc
    _ = ∑ j ∈ J, a j * groupLog c := by rw [← sum_mul, hs, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      obtain ⟨P, l, hp, hl, hle, he⟩ := hw j hj
      rw [he]
      exact mul_le_mul_of_nonneg_left ((groupLog_min c).2 P l hp hl hle) (ha j hj)

variable [AddCommGroup G] [DecidableEq G] {A : Finset G} {B : ι → Finset G}

/-- The comparison in §3 in product form. The mixed weights still give
a fractional cover and their product is at least the grouped minimum. -/
theorem grouped_mixture (hA : A.Nonempty) (hB : ∀ i, (B i).Nonempty)
    (ha : ∀ j ∈ J, 0 ≤ a j) (hs : ∑ j ∈ J, a j = 1)
    (hw : ∀ j ∈ J, IsCover (w j))
    (hl : ∀ j ∈ J, ∃ P l, IsGrouping P ∧ 1 ≤ l ∧ l ≤ P.card ∧
      cost (logRate A B) (w j) = layerCost (logRate A B) P l) :
    IsCover (fun I => ∑ j ∈ J, a j * w j I) ∧
      groupedBound A B ≤ ∏ I, rate A B I ^ (∑ j ∈ J, a j * w j I) := by
  refine ⟨cover_mixture ha hs hw, ?_⟩
  rw [← exp_cost hA hB]
  exact Real.exp_le_exp.mpr (groupLog_le_mixture _ ha hs hl)

end MMT
