import MMT.Defs
import MMT.SmallDual

/-!
# The comparison for one, two and three summands

We give a dual proof of the small cases in §3, valid also for
fractional covers with coverage greater than one. The finite sets
below exhibit the complete layers attaining each candidate.
-/
namespace MMT
open Finset

namespace Small

variable {ι : Type*} [DecidableEq ι]

private lemma first_layer (c : Finset ι → ℝ) (P : Finset (Finset ι)) :
    layerCost c P 1 = ∑ I ∈ P, c I := by
  simp [layerCost, Finset.powersetCard_one]

omit [DecidableEq ι] in
private lemma nonneg {c : Finset ι → ℝ} (hc : Monotone c) (hz : c ∅ = 0)
    (I : Finset ι) : 0 ≤ c I :=
  hz ▸ hc (show ∅ ≤ I from empty_subset _)

private lemma triangle (c : Finset (Fin 3) → ℝ) :
    layerCost c {{0}, {1}, {2}} 2 = (c {0,1} + c {0,2} + c {1,2}) / 2 := by
  unfold layerCost
  rw [show (({{0}, {1}, {2}} : Finset (Finset (Fin 3))).powersetCard 2) =
    {{{0},{1}},{{0},{2}},{{1},{2}}} by decide]
  simp (disch := decide) only [sum_insert, sum_singleton]
  simp [add_assoc]

private lemma one (c : Finset (Fin 1) → ℝ) (hc : Monotone c) (hz : c ∅ = 0)
    (w : Finset (Fin 1) → ℝ) (hw : IsCover w) :
    ∃ P l, IsGrouping P ∧ 1 ≤ l ∧ l ≤ P.card ∧ layerCost c P l ≤ cost c w := by
  refine ⟨{{0}}, 1, by unfold IsGrouping; decide, by decide, by decide, ?_⟩
  rw [first_layer, sum_singleton]
  have cov := hw.2.2 0
  rw [show (univ.filter (fun I : Finset (Fin 1) => 0 ∈ I)) = {{0}} by decide,
    sum_singleton] at cov
  unfold cost
  rw [show (univ : Finset (Finset (Fin 1))) = {∅,{0}} by decide,
    sum_pair (by decide), hz, mul_zero, zero_add]
  exact le_mul_of_one_le_left (nonneg hc hz _) cov

private lemma two (c : Finset (Fin 2) → ℝ) (hc : Monotone c) (hz : c ∅ = 0)
    (w : Finset (Fin 2) → ℝ) (hw : IsCover w) :
    ∃ P l, IsGrouping P ∧ 1 ≤ l ∧ l ≤ P.card ∧ layerCost c P l ≤ cost c w := by
  have bound : min (c {0,1}) (c {0}+c {1}) ≤ cost c w := by
    refine lower_two (nonneg hc hz _) (nonneg hc hz _) (nonneg hc hz _)
      (hw.2.1 {0}) (hw.2.1 {1}) (hw.2.1 {0,1}) ?_ ?_ ?_
    · have h := hw.2.2 0
      rw [show (univ.filter (fun I : Finset (Fin 2) => 0 ∈ I)) = {{0},{0,1}} by decide,
        sum_pair (by decide)] at h
      exact h
    · have h := hw.2.2 1
      rw [show (univ.filter (fun I : Finset (Fin 2) => 1 ∈ I)) = {{1},{0,1}} by decide,
        sum_pair (by decide)] at h
      exact h
    · unfold cost
      rw [show (univ : Finset (Finset (Fin 2))) = {∅,{0},{1},{0,1}} by decide]
      simp (disch := decide) only [sum_insert, sum_singleton, add_assoc, hz, mul_zero, zero_add]
  rcases min_le_iff.mp bound with h | h
  · refine ⟨{{0,1}}, 1, by unfold IsGrouping; decide, by decide, by decide, ?_⟩
    rwa [first_layer, sum_singleton]
  · refine ⟨{{0},{1}}, 1, by unfold IsGrouping; decide, by decide, by decide, ?_⟩
    rwa [first_layer, sum_pair (by decide)]

private lemma three (c : Finset (Fin 3) → ℝ) (hc : Monotone c) (hz : c ∅ = 0)
    (w : Finset (Fin 3) → ℝ) (hw : IsCover w) :
    ∃ P l, IsGrouping P ∧ 1 ≤ l ∧ l ≤ P.card ∧ layerCost c P l ≤ cost c w := by
  have bound : min (c {0,1,2}) (min (c {0} + c {1} + c {2})
      (min (c {0}+c {1,2}) (min (c {1}+c {0,2})
      (min (c {2}+c {0,1}) ((c {0,1}+c {0,2}+c {1,2})/2))))) ≤ cost c w := by
    refine lower_three (nonneg hc hz _) (nonneg hc hz _) (nonneg hc hz _)
      (hc ?_) (hc ?_) (hc ?_) (hc ?_) (nonneg hc hz _)
      (hw.2.1 {0}) (hw.2.1 {1}) (hw.2.1 {2}) (hw.2.1 {0,1}) (hw.2.1 {0,2})
      (hw.2.1 {1,2}) (hw.2.1 {0,1,2}) ?_ ?_ ?_ ?_
    · decide
    · decide
    · decide
    · decide
    · have h := hw.2.2 0
      rw [show (univ.filter (fun I : Finset (Fin 3) => 0 ∈ I)) =
        {{0},{0,1},{0,2},{0,1,2}} by decide] at h
      simpa (disch := decide) only [sum_insert, sum_singleton, add_assoc] using h
    · have h := hw.2.2 1
      rw [show (univ.filter (fun I : Finset (Fin 3) => 1 ∈ I)) =
        {{1},{0,1},{1,2},{0,1,2}} by decide] at h
      simpa (disch := decide) only [sum_insert, sum_singleton, add_assoc] using h
    · have h := hw.2.2 2
      rw [show (univ.filter (fun I : Finset (Fin 3) => 2 ∈ I)) =
        {{2},{0,2},{1,2},{0,1,2}} by decide] at h
      simpa (disch := decide) only [sum_insert, sum_singleton, add_assoc] using h
    · unfold cost
      rw [show (univ : Finset (Finset (Fin 3))) =
        {∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} by decide]
      simp (disch := decide) only [sum_insert, sum_singleton, add_assoc, hz, mul_zero, zero_add]
  simp only [min_le_iff] at bound
  rcases bound with h | h | h | h | h | h
  · refine ⟨{{0,1,2}}, 1, by unfold IsGrouping; decide, by decide, by decide, ?_⟩
    rwa [first_layer, sum_singleton]
  · refine ⟨{{0},{1},{2}}, 1, by unfold IsGrouping; decide, by decide, by decide, ?_⟩
    rw [first_layer, sum_insert (by decide), sum_pair (by decide), ← add_assoc]
    exact h
  · refine ⟨{{0},{1,2}}, 1, by unfold IsGrouping; decide, by decide, by decide, ?_⟩
    rwa [first_layer, sum_pair (by decide)]
  · refine ⟨{{1},{0,2}}, 1, by unfold IsGrouping; decide, by decide, by decide, ?_⟩
    rwa [first_layer, sum_pair (by decide)]
  · refine ⟨{{2},{0,1}}, 1, by unfold IsGrouping; decide, by decide, by decide, ?_⟩
    rwa [first_layer, sum_pair (by decide)]
  · refine ⟨{{0},{1},{2}}, 2, by unfold IsGrouping; decide, by decide, by decide, ?_⟩
    rwa [triangle]

end Small

/-- For at most three summands, one grouped complete layer matches or improves
on any proposed fractional cover for a normalized monotone log cost. -/
theorem small_bound {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3)
    (c : Finset (Fin k) → ℝ) (hc : Monotone c) (hz : c ∅ = 0)
    (w : Finset (Fin k) → ℝ) (hw : IsCover w) :
    ∃ P l, IsGrouping P ∧ 1 ≤ l ∧ l ≤ P.card ∧ layerCost c P l ≤ cost c w := by
  have limits : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases limits with rfl | rfl | rfl
  · exact Small.one c hc hz w hw
  · exact Small.two c hc hz w hw
  · exact Small.three c hc hz w hw

end MMT
