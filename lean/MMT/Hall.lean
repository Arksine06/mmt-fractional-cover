import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic

/-!
# A path distribution from a uniform expansion bound

Replace each start by l copies and each endpoint by r copies. Hall's theorem
matches all start copies. Choose one realising path for each matched pair,
then push forward the uniform probability measure on the start copies.
-/
namespace MMT
open Finset

/-- For a finite system of paths with starts in A and ends in B, a lower
expansion bound l/r gives uniform initial weights and bounded final weights. -/
theorem hall_weights {Ω G : Type*} [Fintype Ω] [DecidableEq G]
    (a y : Ω → G) (A B : Finset G)
    (hA : A.Nonempty) (_ha : ∀ i, a i ∈ A) (_hy : ∀ i, y i ∈ B)
    (l r : ℕ) (hl : 0 < l) (_hr : 0 < r)
    (hall : ∀ T : Finset G, T ⊆ A →
      l * T.card ≤ r * ((univ.filter fun i : Ω => a i ∈ T).image y).card) :
    ∃ p : Ω → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ x ∈ A, (∑ i : Ω with a i = x, p i) = 1 / (A.card : ℝ)) ∧
      (∀ z ∈ B, (∑ i : Ω with y i = z, p i) ≤ (r : ℝ) / ((l : ℝ) * A.card)) := by
  classical
  -- The matching only uses paths starting in A, and bounds every endpoint.
  -- These application-side support assumptions are not needed for this step.
  let proj : A × Fin l → G := fun j => j.1.val
  let targets : A × Fin l → Finset (G × Fin r) := fun j =>
    ((univ.filter fun i : Ω => a i = proj j).image y) ×ˢ univ
  have cond : ∀ s : Finset (A × Fin l), s.card ≤ (s.biUnion targets).card := by
    intro s
    let T := s.image proj
    have hT : T ⊆ A := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact j.1.property
    let N := (univ.filter fun i : Ω => a i ∈ T).image y
    have hleft : s.card ≤ (T ×ˢ (univ : Finset (Fin l))).card := by
      apply card_le_card_of_injOn (fun j => (proj j, j.2))
      · intro j hj
        exact mem_product.mpr ⟨mem_image_of_mem _ hj, mem_univ _⟩
      · intro j _ k _ h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd G (Fin l)) h)
    have hright : (N ×ˢ (univ : Finset (Fin r))) ⊆ s.biUnion targets := by
      intro b hb
      obtain ⟨h, _⟩ := mem_product.mp hb
      obtain ⟨i, hi, eq⟩ := mem_image.mp h
      obtain ⟨j, hj, hj'⟩ := mem_image.mp (mem_filter.mp hi).2
      exact mem_biUnion.mpr ⟨j, hj, mem_product.mpr
        ⟨mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hj'.symm⟩, eq⟩, mem_univ _⟩⟩
    rw [card_product, card_univ, Fintype.card_fin, Nat.mul_comm] at hleft
    have hrgt := card_le_card hright
    rw [card_product, card_univ, Fintype.card_fin, Nat.mul_comm] at hrgt
    exact hleft.trans ((hall T hT).trans hrgt)
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' targets).mp cond
  have lift : ∀ j, ∃ i, a i = proj j ∧ y i = (f j).1 := by
    intro j
    obtain ⟨i, hi, hyi⟩ := mem_image.mp (mem_product.mp (hf j)).1
    exact ⟨i, (mem_filter.mp hi).2, hyi⟩
  choose g hg using lift
  have hstart : ∀ x ∈ A, (univ.filter fun j => a (g j) = x).card = l := by
    intro x hx
    have heq : (univ.filter fun j => a (g j) = x) =
        ({⟨x, hx⟩} : Finset A) ×ˢ (univ : Finset (Fin l)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton,
        and_true, Subtype.ext_iff, (hg j).1, proj]
    rw [heq, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]
  have hend : ∀ z : G, (univ.filter fun j => y (g j) = z).card ≤ r := by
    intro z
    have inc : (univ.filter fun j => y (g j) = z).image f ⊆
        ({z} : Finset G) ×ˢ (univ : Finset (Fin r)) := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      exact mem_product.mpr
        ⟨mem_singleton.mpr ((hg j).2.symm.trans (mem_filter.mp hj).2), mem_univ _⟩
    have bound := card_le_card inc
    rwa [card_image_of_injective _ inj, card_product, card_singleton, one_mul,
      card_univ, Fintype.card_fin] at bound
  let den : ℝ := (l : ℝ) * A.card
  have lp : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have ap : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hA)
  have dp : 0 < den := mul_pos lp ap
  let p : Ω → ℝ := fun i => ((univ.filter fun j => g j = i).card : ℝ) / den
  have push : ∀ t : Finset Ω,
      ∑ i ∈ t, p i = ((univ.filter fun j => g j ∈ t).card : ℝ) / den := by
    intro t
    simp only [p, ← sum_div, ← Nat.cast_sum]
    rw [sum_card_fiberwise_eq_card_filter univ t g]
  refine ⟨p, fun i => div_nonneg (Nat.cast_nonneg _) dp.le, ?_, ?_, ?_⟩
  · rw [push]
    simp only [mem_univ, filter_true, card_univ, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, Nat.cast_mul]
    rw [mul_comm, div_self dp.ne']
  · intro x hx
    rw [push]
    simp only [mem_filter, mem_univ, true_and, hstart x hx]
    exact (div_eq_div_iff dp.ne' ap.ne').mpr (by rw [one_mul])
  · intro z hz
    rw [push]
    simp only [mem_filter, mem_univ, true_and]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hend z)) dp.le

end MMT
