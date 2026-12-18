import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MMT.Greedy
open Finset

variable {ι κ : Type*} [DecidableEq ι]
variable {S : Finset ι} {F : Finset ι → ℝ}

/-- Submodularity for pairs of subsets of a fixed finite ground set. -/
def SubmodularOn (S : Finset ι) (F : Finset ι → ℝ) : Prop :=
  ∀ A B : Finset ι, A ⊆ S → B ⊆ S →
    F (A ∪ B) + F (A ∩ B) ≤ F A + F B

/-- Marginal gains in a smaller set dominate those in a larger set. -/
def DiminishingOn (S : Finset ι) (F : Finset ι → ℝ) : Prop :=
  ∀ A B : Finset ι, A ⊆ B → B ⊆ S → ∀ i ∈ S, i ∉ B →
    F (insert i B) - F B ≤ F (insert i A) - F A

theorem SubmodularOn.diminishing (h : SubmodularOn S F) : DiminishingOn S F := by
  intro A B hab hbs i hi hib
  have h₁ : insert i A ⊆ S := insert_subset hi (Subset.trans hab hbs)
  have t := h (insert i A) B h₁ hbs
  rw [insert_inter_of_notMem hib, inter_eq_left.mpr hab, insert_union,
      union_eq_right.mpr hab] at t
  linarith

/-- A greedy modular lower bound which is tight on the ground set. -/
theorem tight_minorant (h : DiminishingOn S F) (hz : F ∅ = 0) :
    ∃ c : ι → ℝ, (∑ i ∈ S, c i) = F S ∧
      ∀ T : Finset ι, T ⊆ S → (∑ i ∈ T, c i) ≤ F T := by
  suffices ∀ B : Finset ι, B ⊆ S →
      ∃ c : ι → ℝ, (∑ i ∈ B, c i) = F B ∧
        ∀ T : Finset ι, T ⊆ B → (∑ i ∈ T, c i) ≤ F T from this S Subset.rfl
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => 0, by simp [hz], ?_⟩
    intro T ht
    have he : T = ∅ := subset_empty.mp ht
    simp [he, hz]
  | @insert i B hi ih =>
    intro hbs
    have bs := Subset.trans (subset_insert i B) hbs
    obtain ⟨c, hc, hc'⟩ := ih bs
    let d : ι → ℝ := fun j => if j = i then F (insert i B) - F B else c j
    have di : d i = F (insert i B) - F B := by simp [d]
    have same : ∀ T : Finset ι, T ⊆ B → (∑ j ∈ T, d j) = ∑ j ∈ T, c j := by
      intro T ht
      apply sum_congr rfl
      intro j hj
      have hji : j ≠ i := fun eq => hi (eq ▸ ht hj)
      exact if_neg hji
    refine ⟨d, ?_, ?_⟩
    · rw [sum_insert hi, di, same B Subset.rfl, hc]
      linarith
    · intro T ht
      by_cases hit : i ∈ T
      · have htb : T.erase i ⊆ B := subset_insert_iff.mp ht
        have mar := h (T.erase i) B htb bs i (hbs (mem_insert_self i B)) hi
        rw [insert_erase hit] at mar
        rw [← sum_erase_add T d hit, di, same _ htb]
        linarith [hc' _ htb]
      · have htb := (subset_insert_iff_of_notMem hit).mp ht
        rw [same _ htb]
        exact hc' _ htb

variable {J : Finset κ} {block : κ → Finset ι} {w : κ → ℝ}

/-- Interchange blocks and coordinates, keeping the exact coverage weight. -/
theorem sum_by_coordinate (hs : ∀ j ∈ J, block j ⊆ S) (c : ι → ℝ) :
    (∑ j ∈ J, w j * (∑ i ∈ block j, c i)) =
      ∑ i ∈ S, (∑ j ∈ J with i ∈ block j, w j) * c i := by
  calc
    _ = ∑ j ∈ J, ∑ i ∈ S, if i ∈ block j then w j * c i else 0 := by
      refine sum_congr rfl ?_
      intro j hj
      have hf : S.filter (fun i => i ∈ block j) = block j := by
        ext i
        simp only [mem_filter]
        exact ⟨And.right, fun hi => ⟨hs j hj hi, hi⟩⟩
      rw [mul_sum, ← sum_filter, hf]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i _
      rw [sum_mul, sum_filter]

end MMT.Greedy
