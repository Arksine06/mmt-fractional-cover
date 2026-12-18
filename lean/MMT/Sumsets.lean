import MMT.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Paths and partial sumsets in an abelian group

All paths record the starting vertex and a choice of increment at each
coordinate. The endpoint image identity works with any subset of starts.
-/

namespace MMT

open Finset
open scoped Pointwise

variable {ι G : Type*}

/-- A starting point together with all chosen increments. -/
abbrev Path (A : Finset G) (B : ι → Finset G) := A × ((i : ι) → B i)

variable {A T : Finset G} {B : ι → Finset G} {I J : Finset ι}

/-- Projection to the initial vertex. -/
def start (w : Path A B) : G := w.1.val

variable [AddCommGroup G]

/-- Vertex reached after using exactly the increments indexed by I. -/
def pos (I : Finset ι) (w : Path A B) : G := start w + ∑ i ∈ I, (w.2 i).val

variable [DecidableEq G]

/-- Ordinary pointwise sumset, with empty incremental sum equal to {0}. -/
def sumset (T : Finset G) (B : ι → Finset G) (I : Finset ι) : Finset G :=
  T + ∑ i ∈ I, B i

private theorem increment_mem (I : Finset ι) (u : ∀ i, B i) :
    (∑ i ∈ I, (u i).val) ∈ ∑ i ∈ I, B i := by
  rw [← mem_coe, Finset.coe_sum, Set.mem_finsetSum]
  exact ⟨fun i => (u i).val, fun {i} _ => (u i).property, rfl⟩

theorem pos_mem_sumset (I : Finset ι) (w : Path A B) :
    pos I w ∈ sumset A B I :=
  add_mem_add w.1.property (increment_mem I w.2)

omit [AddCommGroup G] [DecidableEq G] in
theorem start_full (A : Finset G) (hB : ∀ i, (B i).Nonempty) :
    ∀ x ∈ A, ∃ w : Path A B, start w = x := by
  intro x hx
  exact ⟨(⟨x, hx⟩, fun i => ⟨(hB i).choose, (hB i).choose_spec⟩), rfl⟩

theorem sumset_nonempty (hA : A.Nonempty) (hB : ∀ i, (B i).Nonempty) (I : Finset ι) :
    (sumset A B I).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨w, _⟩ := start_full A hB x hx
  exact ⟨_, pos_mem_sumset I w⟩

variable [DecidableEq ι]

theorem sumset_card_mono (A : Finset G) (hB : ∀ i, (B i).Nonempty) (hJI : J ⊆ I) :
    (sumset A B J).card ≤ (sumset A B I).card := by
  let u : ∀ i, B i := fun i => ⟨(hB i).choose, (hB i).choose_spec⟩
  have nonempty : (∑ i ∈ I \ J, B i).Nonempty := ⟨_, increment_mem _ u⟩
  unfold sumset
  rw [← sum_sdiff hJI, add_comm (∑ i ∈ I \ J, B i), ← add_assoc]
  exact card_le_card_add_right nonempty

variable [Fintype ι]

theorem sumset_image (B : ι → Finset G) (hT : T ⊆ A) :
    sumset T B univ =
      (univ.filter fun w : Path A B => start w ∈ T).image (pos univ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, u, hu, rfl⟩ := mem_add.mp hz
    rw [← mem_coe, Finset.coe_sum, Set.mem_fintype_sum] at hu
    obtain ⟨g, hg, rfl⟩ := hu
    let w : Path A B := (⟨x, hT hx⟩, fun i => ⟨g i, hg i⟩)
    exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    exact add_mem_add (mem_filter.mp hw).2 (increment_mem univ w.2)

end MMT
