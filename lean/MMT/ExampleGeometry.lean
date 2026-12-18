import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The geometric factors of the four-summand example

All coordinates are explicit. The four axes are handled as boxes. The
two-dimensional lines are handled by proving that any distinct pair of the
three lines spans the plane. The full ambient sumset is never enumerated.
-/

namespace MMT.Example
open Finset
open scoped Pointwise

abbrev F := ZMod 5
abbrev L := ZMod 6
abbrev Plane := F × F
abbrev Space := F × F × F × F

section Products

variable {α β ι : Type*} [AddCommGroup α] [AddCommGroup β] [DecidableEq α] [DecidableEq β]

theorem sum_box (s : Finset ι) (f : ι → Finset α) (g : ι → Finset β) :
    ∑ i ∈ s, f i ×ˢ g i = (∑ i ∈ s, f i) ×ˢ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, sum_insert ha, ih,
      product_add_product_comm]

theorem zero_mem_sum (s : Finset ι) {f : ι → Finset α} (h : ∀ i, 0 ∈ f i) :
    (0 : α) ∈ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    simpa only [add_zero] using add_mem_add (h a) ih

variable [Fintype α]

/-- A full slice at zero, with a copy of V on each of the five other labels. -/
def slices (V : Finset α) : Finset (α × L) :=
  (univ ×ˢ 0) ∪ (V ×ˢ (univ.erase 0))

omit [AddCommGroup α] in
theorem card_slices (V : Finset α) :
    (slices V).card = Fintype.card α + 5 * V.card := by
  have disj : Disjoint ((univ : Finset α) ×ˢ (0 : Finset L)) (V ×ˢ (univ.erase 0)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have h := (mem_product.mp hx).2
    exact (mem_erase.mp (mem_product.mp hy).2).1 (mem_zero.mp h)
  unfold slices
  rw [card_union_of_disjoint disj, card_product, card_product, card_univ,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card, mul_comm V.card]
  simp

theorem add_slices {V : Finset α} (hV : 0 ∈ V) :
    slices (0 : Finset α) + (V ×ˢ (0 : Finset L)) = slices V := by
  unfold slices
  rw [union_add, product_add_product_comm, product_add_product_comm,
    univ_add_of_zero_mem hV, zero_add V, zero_add, add_zero]

end Products

def diagonal : Finset Plane := (univ : Finset F).image (fun x => (x, x))

def D (i : Fin 4) : Finset Plane :=
  if i = 0 then 0 else if i = 1 then univ ×ˢ 0 else if i = 2 then 0 ×ˢ univ else diagonal

theorem zero_D (i : Fin 4) : 0 ∈ D i := by
  have h : (0 : Plane) ∈ diagonal := mem_image.mpr ⟨0, mem_univ _, rfl⟩
  unfold D
  split_ifs <;> simp [h]

theorem card_D (i : Fin 4) (hi : i ≠ 0) : (D i).card = 5 := by
  have h : diagonal.card = 5 := by
    rw [diagonal, card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1), card_univ,
      ZMod.card]
  unfold D
  split_ifs <;> simp_all [card_product, ZMod.card, F]

set_option maxHeartbeats 600000 in
theorem span_D (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    D i + D j = univ := by
  have h12 : D 1 + D 2 = univ := by
    change ((univ : Finset F) ×ˢ (0 : Finset F)) + (0 ×ˢ univ) = _
    rw [product_add_product_comm, add_zero, zero_add]
    ext; simp
  have h13 : D 1 + D 3 = univ := by
    change ((univ : Finset F) ×ˢ (0 : Finset F)) + diagonal = _
    apply eq_univ_iff_forall.mpr
    rintro ⟨x, y⟩
    exact mem_add.mpr ⟨(x-y,0), by simp, (y,y), mem_image.mpr ⟨y, mem_univ _, rfl⟩,
      Prod.ext (sub_add_cancel _ _) (zero_add _)⟩
  have h23 : D 2 + D 3 = univ := by
    change ((0 : Finset F) ×ˢ (univ : Finset F)) + diagonal = _
    apply eq_univ_iff_forall.mpr
    rintro ⟨x, y⟩
    exact mem_add.mpr ⟨(0,y-x), by simp, (x,x), mem_image.mpr ⟨x, mem_univ _, rfl⟩,
      Prod.ext (zero_add _) (sub_add_cancel _ _)⟩
  rcases show i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl
  · rcases show j = 2 ∨ j = 3 by omega with rfl | rfl
    · exact h12
    · exact h13
  · rcases show j = 1 ∨ j = 3 by omega with rfl | rfl
    · exact (add_comm _ _).trans h12
    · exact h23
  · rcases show j = 1 ∨ j = 2 by omega with rfl | rfl
    · exact (add_comm _ _).trans h13
    · exact (add_comm _ _).trans h23

theorem card_sum_D (I : Finset (Fin 4)) :
    (∑ i ∈ I, D i).card = 5 ^ min 2 (I.erase 0).card := by
  have er : ∑ i ∈ I, D i = ∑ i ∈ I.erase 0, D i := by
    by_cases h : 0 ∈ I
    · have hd : D 0 = 0 := by simp [D]
      simpa only [hd, add_zero] using (sum_erase_add _ D h).symm
    · rw [erase_eq_of_notMem h]
  rw [er]
  by_cases h0 : (I.erase 0).card = 0
  · rw [card_eq_zero.mp h0]
    simp
  by_cases h1 : (I.erase 0).card = 1
  · obtain ⟨a, ha⟩ := card_eq_one.mp h1
    have hi : a ≠ 0 := (mem_erase.mp (show a ∈ I.erase 0 by rw [ha]; simp)).1
    rw [h1, ha, sum_singleton, card_D a hi]
    rfl
  have h2 : 1 < (I.erase 0).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
  have sub : ({a,b} : Finset (Fin 4)) ⊆ I.erase 0 :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have hp : ∑ i ∈ ({a,b} : Finset (Fin 4)), D i = univ := by
    rw [sum_pair hab, span_D _ _ (mem_erase.mp ha).1 (mem_erase.mp hb).1 hab]
  have hh := sum_sdiff sub (f := D)
  rw [hp, add_univ_of_zero_mem (zero_mem_sum _ zero_D)] at hh
  rw [← hh, min_eq_left h2, card_univ, Fintype.card_prod, ZMod.card]
  rfl

def coord (a i : Fin 4) : Finset F := if a = i then univ else 0

def axis (i : Fin 4) : Finset Space :=
  coord 0 i ×ˢ (coord 1 i ×ˢ (coord 2 i ×ˢ coord 3 i))

theorem zero_axis (i : Fin 4) : 0 ∈ axis i := by
  have h (a : Fin 4) : (0 : F) ∈ coord a i := by unfold coord; split <;> simp
  exact mem_product.mpr ⟨h 0, mem_product.mpr ⟨h 1, mem_product.mpr ⟨h 2, h 3⟩⟩⟩

theorem card_sum_coord (I : Finset (Fin 4)) (a : Fin 4) :
    (∑ i ∈ I, coord a i).card = if a ∈ I then 5 else 1 := by
  simp only [coord, sum_ite_eq]
  split <;> simp [F, ZMod.card]

theorem card_sum_axis (I : Finset (Fin 4)) :
    (∑ i ∈ I, axis i).card = 5 ^ I.card := by
  simp only [axis, sum_box, card_product, card_sum_coord]
  revert I
  decide +kernel

end MMT.Example
