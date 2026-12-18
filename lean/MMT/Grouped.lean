import MMT.Layers
import Mathlib.Tactic.NormNum

/-!
# Lower bound for all grouped layers on the four-summand example

The integer score of a block underestimates its logarithmic cost in units
of one eighteenth of the full cost. On proper layers we use two affine
lower bounds for this score. Their sums depend only on the layer size
and degree. The two bounds suffice because on at most four groups the
ratio of size to degree cannot lie strictly between 3/2 and 2.
-/

namespace MMT
open Finset

noncomputable section

private abbrev Part := Finset (Fin 4)

private def score (I : Part) : ℕ :=
  if I.card = 0 then 0
  else if I.card = 1 then (if 0 ∈ I then 5 else 6)
  else if I.card = 2 then (if 0 ∈ I then 8 else 12)
  else if I.card = 3 then 14 else 18

private lemma score_upper (I : Part) (hi : 1 ≤ I.card) (hj : I.card < 4) :
    (score I : ℝ) * Real.log (15 * (625 / 63)) < 18 * logTable I := by
  have sizes : ∀ J : Part, 1 ≤ J.card → J.card < 4 →
      J.card = 1 ∨ J.card = 2 ∨ J.card = 3 := by decide
  have h : (15 * (625 / 63 : ℝ)) ^ score I < table I ^ 18 := by
    rcases sizes I hi hj with hc|hc|hc <;> by_cases h0 : 0 ∈ I <;>
      norm_num [score, table, hc, h0]
  have hlog := Real.log_lt_log (pow_pos (by norm_num) _) h
  rw [Real.log_pow, Real.log_pow] at hlog
  simpa only [Nat.cast_ofNat, logTable] using hlog

private lemma first_bound (I : Part) (hi : 1 ≤ I.card) :
    4 * (I.card : ℝ) + 2 - 2 * (if 0 ∈ I then 1 else 0) ≤ score I := by
  have h : ∀ J : Part, 1 ≤ J.card →
      4 * J.card + 2 ≤ score J + 2 * (if 0 ∈ J then 1 else 0) := by decide
  have hh := h I hi
  rw [sub_le_iff_le_add]
  by_cases hz : 0 ∈ I <;> simp [hz] at hh ⊢ <;> exact_mod_cast hh

private lemma second_bound (I : Part) (hi : I.card < 4) :
    6 * (I.card : ℝ) - 4 ≤ score I := by
  have h : ∀ J : Part, J.card < 4 → 6 * J.card ≤ score J + 4 := by decide
  rw [sub_le_iff_le_add]
  exact_mod_cast h I hi

private lemma ratios (m l : ℕ) (hm : m ≤ 4) (hl : 1 ≤ l) (hlt : l < m) :
    2 * (m - 1).choose (l - 1) ≤ m.choose l ∨
      2 * m.choose l ≤ 3 * (m - 1).choose (l - 1) := by
  have h : ∀ a b : Fin 5, 1 ≤ b.val → b.val < a.val →
      2 * (a.val - 1).choose (b.val - 1) ≤ a.val.choose b.val ∨
      2 * a.val.choose b.val ≤ 3 * (a.val - 1).choose (b.val - 1) := by decide
  have hm5 := lt_of_le_of_lt hm (by decide : 4 < 5)
  exact h ⟨m, hm5⟩ ⟨l, hlt.trans hm5⟩ hl hlt

variable {P : Finset (Finset (Fin 4))} {l : ℕ}

private lemma affine_sum (hp : IsGrouping P) (hl : 1 ≤ l) (a b c : ℝ)
    (h : ∀ J ∈ P.powersetCard l, a * ((J.biUnion id).card : ℝ) + b -
      c * (if 0 ∈ J.biUnion id then 1 else 0) ≤ score (J.biUnion id)) :
    (4 * a - c) * ((P.card - 1).choose (l - 1) : ℝ) + b * (P.card.choose l : ℝ) ≤
      ∑ J ∈ P.powersetCard l, (score (J.biUnion id) : ℝ) := by
  have ht := layer_total hp hl
  simp only [Fintype.card_fin, Nat.cast_ofNat] at ht
  have hd : (∑ J ∈ P.powersetCard l, if 0 ∈ J.biUnion id then (1 : ℝ) else 0) =
      ((P.card - 1).choose (l - 1) : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, layer_degree hp hl, mul_one]
  have hs := sum_le_sum h
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
    nsmul_eq_mul, card_powersetCard, ht, hd] at hs
  refine le_trans (le_of_eq ?_) hs
  ring

private lemma score_sum (hp : IsGrouping P) (hl : 1 ≤ l) (hlt : l < P.card) :
    18 * ((P.card - 1).choose (l - 1) : ℝ) ≤
      ∑ J ∈ P.powersetCard l, (score (J.biUnion id) : ℝ) := by
  have hm : P.card ≤ 4 := by simpa using grouping_size hp
  rcases ratios P.card l hm hl hlt with h | h
  · have r : 2 * ((P.card - 1).choose (l - 1) : ℝ) ≤ P.card.choose l := by
      exact_mod_cast h
    have e := affine_sum hp hl 4 2 2 fun J hj =>
      first_bound _ (hl.trans (layer_size hp hj))
    linarith only [r, e]
  · have r : 2 * (P.card.choose l : ℝ) ≤ 3 * ((P.card - 1).choose (l - 1) : ℝ) := by
      exact_mod_cast h
    have e := affine_sum hp hl 6 (-4) 0 (by
      intro J hj
      have hJ : (J.biUnion id).card < 4 := by simpa using layer_proper hp hlt hj
      rw [zero_mul, sub_zero, ← sub_eq_add_neg]
      exact second_bound _ hJ)
    linarith only [r, e]

/-- Every proper grouped layer costs strictly more than the full block. -/
theorem grouped_strict (hp : IsGrouping P) (hl : 1 ≤ l) (hlt : l < P.card) :
    Real.log (15 * (625 / 63)) < layerCost logTable P l := by
  have hd : (0 : ℝ) < (P.card - 1).choose (l - 1) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hlt.le 1)
  have hlog : 0 ≤ Real.log (15 * (625 / 63)) := Real.log_nonneg (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right (score_sum hp hl hlt) hlog
  have h₂ := sum_lt_sum_of_nonempty (powersetCard_nonempty.mpr hlt.le) fun J hj =>
    score_upper (J.biUnion id) (hl.trans (layer_size hp hj))
      (by simpa using layer_proper hp hlt hj)
  rw [← sum_mul, ← mul_sum] at h₂
  unfold layerCost
  apply (lt_div_iff₀ hd).mpr
  linarith only [h₁, h₂]

/-- Every grouped complete layer costs at least the logarithm of the
full-block ratio. The full layer attains the lower bound. -/
theorem grouped_lower (hp : IsGrouping P) (hl : 1 ≤ l) (hle : l ≤ P.card) :
    Real.log (15 * (625 / 63)) ≤ layerCost logTable P l := by
  rcases hle.eq_or_lt with h | hlt
  · subst l
    simp only [layerCost, powersetCard_self, sum_singleton, grouping_univ hp,
      Nat.choose_self, Nat.cast_one, div_one]
    simp [logTable, table]
  exact (grouped_strict hp hl hlt).le

end
end MMT
