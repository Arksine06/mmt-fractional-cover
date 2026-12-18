import MMT.Example
import Mathlib.Data.Fintype.BigOperators

/-! A realization of every natural Cartesian power, including exponent zero. -/
namespace MMT
open Finset
open scoped Pointwise

variable {ι G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Cartesian powers preserve Minkowski addition. -/
def boxPow (n : ℕ) : Finset G →+ Finset (Fin n → G) where
  toFun S := Fintype.piFinset fun _ => S
  map_zero' := by
    ext f
    simp [Fintype.mem_piFinset, funext_iff]
  map_add' S T := Fintype.piFinset_add (fun _ : Fin n => S) (fun _ : Fin n => T)

theorem boxPow_nonempty {S : Finset G} (hS : S.Nonempty) (n : ℕ) :
    (boxPow n S).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ => hS

theorem card_boxPow (n : ℕ) (S : Finset G) :
    (boxPow n S).card = S.card ^ n := Fintype.card_piFinset_const S n

theorem rate_boxPow (n : ℕ) (A : Finset G) (B : ι → Finset G) (I : Finset ι) :
    rate (boxPow n A) (fun i => boxPow n (B i)) I = rate A B I ^ n := by
  rw [rate, ← map_sum, ← map_add, card_boxPow, card_boxPow, rate, div_pow,
    Nat.cast_pow, Nat.cast_pow]

namespace Example
set_option synthInstance.maxSize 512

/-- The number of summands remains four at every exponent. -/
theorem power (n : ℕ) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : DecidableEq H) (_ : Fintype H)
      (U : Finset H) (V : Fin 4 → Finset H),
      U.Nonempty ∧ (∀ i, (V i).Nonempty) ∧ ∀ I, rate U V I = table I ^ n := by
  refine ⟨Fin n → Ambient, inferInstance, inferInstance, inferInstance,
    boxPow n A, fun i => boxPow n (B i), boxPow_nonempty hA n,
    fun i => boxPow_nonempty (hB i) n, ?_⟩
  intro I
  rw [rate_boxPow, rate_eq]

end Example
end MMT
