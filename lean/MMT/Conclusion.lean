import MMT.Hall
import MMT.Basic
import Mathlib.Data.Finset.Max

/-!
# Transfer from entropy to cardinality

The input distribution supplied to the entropy estimate is uniform on
all starts. The subset attaining the least expansion is used only in
Hall's condition and in the numerical value of that expansion.
-/
namespace MMT

open Finset
open scoped Classical

variable {Ω G : Type*} [Fintype Ω] [DecidableEq G]

private theorem mass_as_filter (p : Ω → ℝ) (a : Ω → G) (i : Ω) :
    mass p a i = ∑ j : Ω with a j = a i, p j := by
  rw [sum_filter]
  unfold mass
  refine sum_congr rfl ?_
  intro j _
  by_cases h : a j = a i <;> simp [h]

private theorem ent_ge_of_mass_le {p : Ω → ℝ} (hp : IsProb p) (a : Ω → G)
    {M : ℝ} (hM : ∀ i, mass p a i ≤ M) :
    -Real.log M ≤ ent p a := by
  have h : ∀ i, p i * Real.log (mass p a i) ≤ p i * Real.log M := by
    intro i
    rcases (hp.1 i).eq_or_lt with hi | hi
    · simp [← hi]
    have pos : 0 < mass p a i := by
      rw [mass_as_filter]
      exact hi.trans_le (single_le_sum (f := p) (fun j _ => hp.1 j)
        (mem_filter.mpr ⟨mem_univ i, rfl⟩))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log pos (hM i)) hi.le
  have hsum := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← sum_mul, hp.2, one_mul] at hsum
  exact neg_le_neg hsum

theorem ent_of_uniform {p : Ω → ℝ} (hp : IsProb p) (a : Ω → G)
    (A : Finset G) (ha : ∀ i, a i ∈ A)
    (uniform : ∀ x ∈ A, (∑ i : Ω with a i = x, p i) = 1 / (A.card : ℝ)) :
    ent p a = Real.log A.card := by
  have h : ∀ i, mass p a i = 1 / (A.card : ℝ) := fun i =>
    (mass_as_filter p a i).trans (uniform (a i) (ha i))
  unfold ent
  simp only [h, ← sum_mul, hp.2, one_mul, one_div, Real.log_inv, neg_neg]

/-- The Hall construction gives one law with entropy gain at least
the log expansion of a nonempty subset. -/
theorem hall_gain (a y : Ω → G) (A : Finset G)
    (hA : A.Nonempty) (ha : ∀ i, a i ∈ A) (full : ∀ x ∈ A, ∃ i, a i = x)
    (Y : Finset G → Finset G)
    (hY : ∀ T, Y T = (univ.filter fun i : Ω => a i ∈ T).image y) :
    ∃ (T : Finset G) (p : Ω → ℝ), T.Nonempty ∧ T ⊆ A ∧ IsProb p ∧
      (∀ x ∈ A, (∑ i : Ω with a i = x, p i) = 1 / (A.card : ℝ)) ∧
      Real.log ((Y T).card / (T.card : ℝ)) ≤ ent p y - ent p a := by
  classical
  let C := A.powerset.filter Finset.Nonempty
  have hC : C.Nonempty := ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hA⟩⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image C
    (fun U => ((Y U).card : ℝ) / (U.card : ℝ)) hC
  have tne := (mem_filter.mp hT).2
  have tsub := mem_powerset.mp (mem_filter.mp hT).1
  have yne : (Y T).Nonempty := by
    obtain ⟨x, hx⟩ := tne
    obtain ⟨i, hi⟩ := full x (tsub hx)
    rw [hY T]
    exact ⟨y i, mem_image_of_mem y (mem_filter.mpr ⟨mem_univ _, hi.symm ▸ hx⟩)⟩
  have tp : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr tne)
  have yp : 0 < ((Y T).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr yne)
  have ap : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hall : ∀ U : Finset G, U ⊆ A →
      (Y T).card * U.card ≤ T.card * ((univ.filter fun i : Ω => a i ∈ U).image y).card := by
    intro U hU
    rcases U.eq_empty_or_nonempty with h | h
    · simp [h]
    have up : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    have h' := hmin U (mem_filter.mpr ⟨mem_powerset.mpr hU, h⟩)
    have hm := (div_le_div_iff₀ tp up).mp h'
    rw [mul_comm ((Y U).card : ℝ)] at hm
    rw [← hY U]
    exact_mod_cast hm
  have hy : ∀ i, y i ∈ Y A := by
    intro i
    rw [hY A]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, ha i⟩)
  obtain ⟨p, hn, hs, hu, he⟩ := hall_weights a y A (Y A) hA ha hy
    (Y T).card T.card (card_pos.mpr yne) (card_pos.mpr tne) hall
  have hp : IsProb p := ⟨hn, hs⟩
  have low := ent_ge_of_mass_le hp y (fun i => (mass_as_filter p y i).trans_le (he _ (hy i)))
  rw [Real.log_div tp.ne' (mul_pos yp ap).ne', Real.log_mul yp.ne' ap.ne'] at low
  refine ⟨T, p, tne, tsub, hp, hu, ?_⟩
  rw [Real.log_div yp.ne' tp.ne', ent_of_uniform hp a A ha hu]
  linarith

/-- An entropy gain bound valid for every law uniform at the starts gives
a nonempty subset of starts with at most the corresponding log expansion. -/
theorem exists_small_image (a y : Ω → G) (A : Finset G)
    (hA : A.Nonempty) (ha : ∀ i, a i ∈ A) (full : ∀ x ∈ A, ∃ i, a i = x)
    (Y : Finset G → Finset G)
    (hY : ∀ T, Y T = (univ.filter fun i : Ω => a i ∈ T).image y)
    (R : ℝ) (bound : ∀ p : Ω → ℝ, IsProb p →
      (∀ x ∈ A, (∑ i : Ω with a i = x, p i) = 1 / (A.card : ℝ)) →
      ent p y - ent p a ≤ R) :
    ∃ T : Finset G, T.Nonempty ∧ T ⊆ A ∧ Real.log ((Y T).card / (T.card : ℝ)) ≤ R := by
  obtain ⟨T, p, hn, hs, hp, hu, hl⟩ := hall_gain a y A hA ha full Y hY
  exact ⟨T, hn, hs, hl.trans (bound p hp hu)⟩

end MMT
