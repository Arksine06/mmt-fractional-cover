import MMT.Theorem
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A fractional-cover inequality for sumsets

The statement of Conjecture 3.8 of Madiman, Marcus and Tetali
(arXiv:0901.0055v3, p. 17), allowing even repeated blocks and empty summands.
-/

namespace MMT
open Finset
open scoped Pointwise

variable {ι G κ : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
variable {A : Finset G} {B : ι → Finset G}

/-- The original fractional-cover bound. The right side uses all of A. -/
theorem conjecture_3_8 (hA : A.Nonempty)
    {J : Finset κ} {block : κ → Finset ι} {w : κ → ℝ}
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (hc : ∀ i, 1 ≤ ∑ j ∈ J with i ∈ block j, w j) :
    ∃ T : Finset G, T.Nonempty ∧ T ⊆ A ∧
      ((T + ∑ i, B i).card : ℝ) / T.card ≤
        ∏ j ∈ J, (((A + ∑ i ∈ block j, B i).card : ℝ) / A.card) ^ w j := by
  by_cases hB : ∀ i, (B i).Nonempty
  · obtain ⟨T, hn, ht, h⟩ := conjecture_3_8_exp hA hB hw hc
    refine ⟨T, hn, ht, h.trans_eq ?_⟩
    refine prod_congr rfl ?_
    intro j _
    have hpos : 0 < ((A + ∑ i ∈ block j, B i).card : ℝ) / A.card :=
      div_pos (Nat.cast_pos.mpr (card_pos.mpr (sumset_nonempty hA hB (block j))))
        (Nat.cast_pos.mpr (card_pos.mpr hA))
    rw [Real.rpow_def_of_pos hpos, mul_comm (w j)]
  · have he : A + ∑ i, B i = ∅ := by
      change sumset A B univ = ∅
      rw [sumset_image B (Subset.refl A)]
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨v, -, -⟩ := mem_image.mp hz
      exact hB (fun i => ⟨_, (v.2 i).property⟩)
    refine ⟨A, hA, Subset.rfl, ?_⟩
    rw [he, card_empty, Nat.cast_zero, zero_div]
    exact prod_nonneg (fun j _ => Real.rpow_nonneg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)

/-- A single minimizer works simultaneously for every cover. -/
theorem common_witness (hA : A.Nonempty) (B : ι → Finset G) :
    ∃ T : Finset G, T.Nonempty ∧ T ⊆ A ∧
      ∀ (J : Finset κ) (block : κ → Finset ι) (w : κ → ℝ),
      (∀ j ∈ J, 0 ≤ w j) → (∀ i, 1 ≤ ∑ j ∈ J with i ∈ block j, w j) →
      ((T + ∑ i, B i).card : ℝ) / T.card ≤
        ∏ j ∈ J, (((A + ∑ i ∈ block j, B i).card : ℝ) / A.card) ^ w j := by
  classical
  let C := A.powerset.filter Finset.Nonempty
  have hC : C.Nonempty := ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hA⟩⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image C
    (fun U => ((U + ∑ i, B i).card : ℝ) / U.card) hC
  refine ⟨T, (mem_filter.mp hT).2, mem_powerset.mp (mem_filter.mp hT).1, ?_⟩
  intro J block w hw hc
  obtain ⟨U, hn, hs, hu⟩ := conjecture_3_8 (B := B) hA hw hc
  exact (hmin U (mem_filter.mpr ⟨mem_powerset.mpr hs, hn⟩)).trans hu

end MMT
