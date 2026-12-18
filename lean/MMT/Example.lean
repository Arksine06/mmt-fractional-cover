import MMT.Defs
import MMT.ExampleGeometry

/-!
# A concrete four-summand example

The special index is 0. We compute every partial growth rate using the
geometric factors, then prove that the true magnification ratio is 5.
-/

namespace MMT.Example
open Finset
open scoped Pointwise

set_option synthInstance.maxSize 256

abbrev Ambient := F × (Plane × L) × (Space × L)

def A : Finset Ambient :=
  0 ×ˢ (slices (0 : Finset Plane) ×ˢ slices (0 : Finset Space))

def B (i : Fin 4) : Finset Ambient :=
  univ ×ˢ ((D i ×ˢ (0 : Finset L)) ×ˢ (axis i ×ˢ (0 : Finset L)))

theorem hA : A.Nonempty := ⟨0, by simp [A, slices]⟩

theorem hB (i : Fin 4) : (B i).Nonempty := ⟨0, by simp [B, zero_D, zero_axis]⟩

theorem box_sum (I : Finset (Fin 4)) (hI : I.Nonempty) :
    ∑ i ∈ I, B i = (univ : Finset F) ×ˢ
      (((∑ i ∈ I, D i) ×ˢ (0 : Finset L)) ×ˢ ((∑ i ∈ I, axis i) ×ˢ (0 : Finset L))) := by
  simp only [B, sum_box, sum_const, nsmul_univ (card_ne_zero.mpr hI), smul_zero]

theorem growth (I : Finset (Fin 4)) (hI : I.Nonempty) :
    A + ∑ i ∈ I, B i = (univ : Finset F) ×ˢ
      (slices (∑ i ∈ I, D i) ×ˢ slices (∑ i ∈ I, axis i)) := by
  rw [box_sum I hI, A, product_add_product_comm, product_add_product_comm, zero_add,
    add_slices (zero_mem_sum _ zero_D), add_slices (zero_mem_sum _ zero_axis)]

theorem card_A : A.card = 30 * 630 := by
  simp only [A, card_product, card_slices, card_zero, Plane, Space, Fintype.card_prod,
    F, ZMod.card]

theorem card_growth (I : Finset (Fin 4)) (hI : I.Nonempty) :
    (A + ∑ i ∈ I, B i).card =
      5 * ((25 + 5 * 5 ^ min 2 (I.erase 0).card) * (625 + 5 * 5 ^ I.card)) := by
  rw [growth I hI, card_product, card_product, card_univ, card_slices, card_slices,
    card_sum_D, card_sum_axis]
  simp only [Plane, Space, Fintype.card_prod, F, ZMod.card]

theorem rate_eq : rate A B = table := by
  funext I
  rcases I.eq_empty_or_nonempty with rfl | hi
  · norm_num [rate, table, card_A]
  rw [rate, card_growth I hi, card_A]
  have hp := card_pos.mpr hi
  by_cases h : 0 ∈ I
  · rw [card_erase_of_mem h]
    have hu : I.card ≤ 4 := by simpa using card_le_univ I
    rcases show I.card = 1 ∨ I.card = 2 ∨ I.card = 3 ∨ I.card = 4 by omega with
      hh | hh | hh | hh <;> norm_num [table, hh, h]
  · rw [erase_eq_of_notMem h]
    have hu : I.card < 4 := by simpa using card_lt_univ_of_notMem h
    rcases show I.card = 1 ∨ I.card = 2 ∨ I.card = 3 by omega with
      hh | hh | hh <;> norm_num [table, hh, h]

/-- Taking both zero labels leaves two full vector spaces. -/
def core : Finset Ambient :=
  0 ×ˢ ((univ ×ˢ (0 : Finset L)) ×ˢ (univ ×ˢ (0 : Finset L)))

theorem core_nonempty : core.Nonempty := ⟨0, by simp [core]⟩

theorem core_subset : core ⊆ A := by
  unfold core A slices
  exact product_subset_product_right (product_subset_product subset_union_left subset_union_left)

theorem rate_core : rate core B univ = 5 := by
  rw [rate, box_sum _ univ_nonempty, core, product_add_product_comm,
    product_add_product_comm, product_add_product_comm, product_add_product_comm,
    zero_add, univ_add_of_zero_mem (zero_mem_sum _ zero_D),
    univ_add_of_zero_mem (zero_mem_sum _ zero_axis)]
  norm_num [card_product, Plane, Space, F, Fintype.card_prod, ZMod.card]

/-- Translation in the first coordinate gives disjoint copies of any subset
of the zero fiber. -/
theorem fiber_bound {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [Fintype α] [DecidableEq α] [DecidableEq β]
    {T U : Finset (α × β)} {W : Finset β} (ht : T ⊆ (0 : Finset α) ×ˢ W)
    (hU : ∀ x : α, (x, 0) ∈ U) :
    Fintype.card α * T.card ≤ (T + U).card := by
  have hzero (z : α × β) (hz : z ∈ T) : z.1 = 0 := mem_zero.mp (mem_product.mp (ht hz)).1
  rw [← card_univ, ← card_product]
  apply card_le_card_of_injOn (fun p : α × (α × β) => p.2 + (p.1, 0))
  · intro p hp
    exact add_mem_add (mem_product.mp hp).2 (hU p.1)
  · intro p hp q hq e
    have h := congrArg Prod.fst e
    change p.2.1 + p.1 = q.2.1 + q.1 at h
    rw [hzero _ (mem_product.mp hp).2, hzero _ (mem_product.mp hq).2,
      zero_add, zero_add] at h
    change p.2 + (p.1, 0) = q.2 + (q.1, 0) at e
    rw [h] at e
    exact Prod.ext h (add_right_cancel e)

theorem card_lower (T : Finset Ambient) (ht : T ⊆ A) :
    5 * T.card ≤ (T + ∑ i, B i).card := by
  unfold A at ht
  have hf : Fintype.card F = 5 := ZMod.card _
  conv_lhs => rw [← hf]
  apply fiber_bound ht
  intro x
  rw [box_sum _ univ_nonempty]
  simp [zero_mem_sum _ zero_D, zero_mem_sum _ zero_axis]

theorem mu_eq : mu A B = 5 := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨core, core_nonempty, core_subset, rate_core⟩
  · rintro _ ⟨T, hn, ht, rfl⟩
    rw [rate, le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn))]
    exact_mod_cast card_lower T ht

end MMT.Example
