import MMT.Defs
import MMT.Greedy
import Mathlib.Tactic.NormNum

/-!
# The unique optimal fractional cover on four summands

We exhibit a dual certificate in logarithmic coordinates. A coordinate price
is positive, so equality forces exact coverage. Every block except the four
specified in the note has strict slack, so it must carry zero weight.
All logarithmic comparisons below reduce to rational inequalities.
-/

namespace MMT

open Finset

noncomputable section

private abbrev Block := Finset (Fin 4)

private def tight : Finset Block := {{0,1}, {0,2}, {0,3}, {1,2,3}}

/-- The balanced collection with weight one third on each pair through zero
and two thirds on the complementary triple. -/
def star (I : Finset (Fin 4)) : ℝ :=
  if I ∈ tight then (if 0 ∈ I then 1/3 else 2/3) else 0

private lemma off_star (I : Block) (h : I ∉ tight) : star I = 0 :=
  if_neg h

private lemma restricted_cover (w : Block → ℝ)
    (hz : ∀ I ∉ tight, w I = 0) :
    (∀ i, (∑ I : Block with i ∈ I, w I) = 1) ↔
      w {0,1} + w {0,2} + w {0,3} = 1 ∧
      w {0,1} + w {1,2,3} = 1 ∧
      w {0,2} + w {1,2,3} = 1 ∧
      w {0,3} + w {1,2,3} = 1 := by
  have eq (i : Fin 4) :
      (∑ I : Block with i ∈ I, w I) = ∑ I ∈ tight with i ∈ I, w I := by
    simp only [sum_filter]
    symm
    refine sum_subset (subset_univ _) ?_
    intro I _ ht
    rw [hz I ht]
    simp
  have h0 : tight.filter (fun I => 0 ∈ I) = {{0,1},{0,2},{0,3}} := by decide
  have h1 : tight.filter (fun I => 1 ∈ I) = {{0,1},{1,2,3}} := by decide
  have h2 : tight.filter (fun I => 2 ∈ I) = {{0,2},{1,2,3}} := by decide
  have h3 : tight.filter (fun I => 3 ∈ I) = {{0,3},{1,2,3}} := by decide
  simp_rw [eq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [h0, sum_insert (by decide : ({0,1} : Block) ∉ ({ {0,2}, {0,3}} : Finset Block)),
        sum_insert (by decide : ({0,2} : Block) ∉ ({{0,3}} : Finset Block)), sum_singleton,
        add_assoc] using h 0
    · simpa only [h1, sum_insert (by decide : ({0,1} : Block) ∉ ({{1,2,3}} : Finset Block)),
        sum_singleton] using h 1
    · simpa only [h2, sum_insert (by decide : ({0,2} : Block) ∉ ({{1,2,3}} : Finset Block)),
        sum_singleton] using h 2
    · simpa only [h3, sum_insert (by decide : ({0,3} : Block) ∉ ({{1,2,3}} : Finset Block)),
        sum_singleton] using h 3
  · rintro ⟨e0,e1,e2,e3⟩ i
    fin_cases i
    · change (∑ I ∈ tight with 0 ∈ I, w I) = 1
      rw [h0, sum_insert (by decide), sum_insert (by decide), sum_singleton, ← add_assoc, e0]
    · change (∑ I ∈ tight with 1 ∈ I, w I) = 1
      rw [h1, sum_insert (by decide), sum_singleton, e1]
    · change (∑ I ∈ tight with 2 ∈ I, w I) = 1
      rw [h2, sum_insert (by decide), sum_singleton, e2]
    · change (∑ I ∈ tight with 3 ∈ I, w I) = 1
      rw [h3, sum_insert (by decide), sum_singleton, e3]

/-- Each of the four summands is covered with total weight exactly one. -/
theorem star_exact (i : Fin 4) :
    (∑ I : Finset (Fin 4) with i ∈ I, star I) = 1 := by
  refine (restricted_cover star off_star).mpr ?_ i
  simp (config := {decide := true}) only [star, if_true, if_false]
  norm_num

theorem star_cover : IsCover star := by
  refine ⟨off_star ∅ (by decide), ?_, fun i => (star_exact i).ge⟩
  intro I
  unfold star
  split_ifs <;> norm_num

private def t : ℝ := 625 / 63
private def y : ℝ := Real.log (5*t) / 3
private def x : ℝ := Real.log t - y
private def price (i : Fin 4) : ℝ := y + if i = 0 then x - y else 0

private lemma x_pos : 0 < x := by
  have h : Real.log (5*t) < Real.log (t^3) :=
    Real.log_lt_log (by norm_num [t]) (by norm_num [t])
  rw [Real.log_pow] at h
  unfold x y
  norm_num only [Nat.cast_ofNat] at h
  linarith

private lemma x_lt_y : x < y := by
  have h : Real.log (t^3) < Real.log ((5*t)^2) :=
    Real.log_lt_log (by norm_num [t]) (by norm_num [t])
  rw [Real.log_pow, Real.log_pow] at h
  unfold x y
  norm_num only [Nat.cast_ofNat] at h
  linarith

private lemma y_lt_five : y < Real.log 5 := by
  have h : Real.log (5*t) < Real.log ((5:ℝ)^3) :=
    Real.log_lt_log (by norm_num [t]) (by norm_num [t])
  rw [Real.log_pow] at h
  unfold y
  norm_num only [Nat.cast_ofNat] at h
  linarith

private lemma pair_slack : 2*y < Real.log (3*t) := by
  have h : Real.log ((5*t)^2) < Real.log ((3*t)^3) :=
    Real.log_lt_log (by norm_num [t]) (by norm_num [t])
  rw [Real.log_pow, Real.log_pow] at h
  unfold y
  norm_num only [Nat.cast_ofNat] at h
  linarith

private lemma full_slack : x + 3*y < Real.log (15*t) := by
  have h : Real.log (t^3 * (5*t)^2) < Real.log ((15*t)^3) :=
    Real.log_lt_log (by norm_num [t]) (by norm_num [t])
  rw [Real.log_mul (by norm_num [t]) (by norm_num [t]),
    Real.log_pow, Real.log_pow, Real.log_pow] at h
  unfold x y
  norm_num only [Nat.cast_ofNat] at h
  linarith

private lemma price_pos (i : Fin 4) : 0 < price i := by
  unfold price
  split <;> linarith [x_pos, x_lt_y]

private lemma sum_price (I : Block) :
    ∑ i ∈ I, price i = I.card * y + if 0 ∈ I then x-y else 0 := by
  simp [price, sum_add_distrib, nsmul_eq_mul]

private lemma tight_iff : ∀ I : Block, I ∈ tight ↔
    (I.card = 2 ∧ 0 ∈ I) ∨ (I.card = 3 ∧ 0 ∉ I) := by decide

/-- A direct formula for all sixteen weights, with zero as distinguished index. -/
theorem star_apply (I : Finset (Fin 4)) :
    star I = if I.card = 2 ∧ 0 ∈ I then 1/3
             else if I.card = 3 ∧ 0 ∉ I then 2/3 else 0 := by
  by_cases h : 0 ∈ I <;> simp [star, tight_iff, h]

private lemma score_cases (I : Block) (hne : I ≠ ∅) :
    if I ∈ tight then ∑ i ∈ I, price i = logTable I
    else ∑ i ∈ I, price i < logTable I := by
  have sizes : ∀ J : Block, J ≠ ∅ →
      J.card = 1 ∨ J.card = 2 ∨ J.card = 3 ∨ (J.card = 4 ∧ 0 ∈ J) := by decide
  have ex : x + y = Real.log t := by unfold x; ring
  have ey : 3*y = Real.log (5*t) := by unfold y; ring
  have s1 : x < Real.log (325/63) :=
    (x_lt_y.trans y_lt_five).trans (Real.log_lt_log (by norm_num) (by norm_num))
  have s2 : y < Real.log (1625/189) :=
    y_lt_five.trans (Real.log_lt_log (by norm_num) (by norm_num))
  simp only [tight_iff, sum_price]
  have slack := pair_slack
  have whole := full_slack
  have strict := x_lt_y
  unfold t at *
  rcases sizes I hne with h|h|h|⟨h,h0⟩
  · by_cases h0 : 0 ∈ I <;> simp [logTable, table, h, h0] <;> linarith
  · by_cases h0 : 0 ∈ I <;> simp [logTable, table, h, h0] <;> linarith
  · by_cases h0 : 0 ∈ I <;> simp [logTable, table, h, h0] <;> linarith
  · simp [logTable, table, h, h0]
    linarith

private lemma exchange (w : Block → ℝ) :
    (∑ I : Block, w I * (∑ i ∈ I, price i)) =
      ∑ i : Fin 4, (∑ I : Block with i ∈ I, w I) * price i :=
  Greedy.sum_by_coordinate (J := univ) (S := univ) (w := w) (block := id)
    (fun _ _ => subset_univ _) price

private lemma price_sum : (∑ i : Fin 4, price i) = x + 3*y := by
  rw [sum_price]
  simp
  ring

private lemma compare (w : Block → ℝ) (hw : IsCover w) :
    (∀ i ∈ (univ : Finset (Fin 4)), price i ≤ (∑ I : Block with i ∈ I, w I) * price i) ∧
    (∀ I ∈ (univ : Finset Block), w I * (∑ i ∈ I, price i) ≤ w I * logTable I) := by
  refine ⟨fun i _ => le_mul_of_one_le_left (price_pos i).le (hw.2.2 i), ?_⟩
  intro I _
  by_cases h : I = ∅
  · simp [h, hw.1]
  apply mul_le_mul_of_nonneg_left _ (hw.2.1 I)
  have hi := score_cases I h
  split at hi <;> exact hi.le

private lemma star_value : cost logTable star = ∑ i : Fin 4, price i := by
  unfold cost
  calc
    _ = ∑ I : Block, star I * (∑ i ∈ I, price i) := by
      refine sum_congr rfl fun I _ => ?_
      by_cases h : I ∈ tight
      · have he : I ≠ ∅ := fun e => (by decide : (∅ : Block) ∉ tight) (e ▸ h)
        have ht := score_cases I he
        rw [if_pos h] at ht
        rw [ht]
      · simp [off_star I h]
    _ = _ := by rw [exchange]; simp only [star_exact, one_mul]

/-- Exact logarithmic cost of the stated fractional cover. -/
theorem star_cost :
    cost logTable star = Real.log (625 / 63) + (2/3) * Real.log (5 * (625 / 63)) := by
  rw [star_value, price_sum]
  change x + 3*y = Real.log t + (2/3)*Real.log (5*t)
  unfold x y
  ring

/-- The cover costs strictly less than the best grouped complete layer. -/
theorem star_strict : cost logTable star < Real.log (15 * (625 / 63)) := by
  rw [star_value, price_sum]
  exact full_slack

/-- Weak duality with the explicit prices gives the global optimum. -/
theorem star_min (w : Finset (Fin 4) → ℝ) (hw : IsCover w) :
    cost logTable star ≤ cost logTable w := by
  rw [star_value]
  obtain ⟨hv, hb⟩ := compare w hw
  exact (sum_le_sum hv).trans ((exchange w).symm.le.trans (sum_le_sum hb))

/-- Equality forces both exact coverage and support on the four tight blocks.
The four coverage equations then determine all weights uniquely. -/
theorem star_unique (w : Finset (Fin 4) → ℝ) (hw : IsCover w)
    (h : cost logTable w = cost logTable star) : w = star := by
  rw [star_value] at h
  unfold cost at h
  obtain ⟨hv, hb⟩ := compare w hw
  have ev := (sum_eq_sum_iff_of_le hv).mp
    (le_antisymm (sum_le_sum hv) ((exchange w).symm.le.trans ((sum_le_sum hb).trans h.le)))
  have eb := (sum_eq_sum_iff_of_le hb).mp
    (le_antisymm (sum_le_sum hb) (h.le.trans ((sum_le_sum hv).trans (exchange w).symm.le)))
  have hexact (i : Fin 4) : (∑ I : Block with i ∈ I, w I) = 1 := by
    apply mul_right_cancel₀ (price_pos i).ne'
    rw [one_mul]
    exact (ev i (mem_univ _)).symm
  have off : ∀ I ∉ tight, w I = 0 := by
    intro I hI
    by_cases he : I = ∅
    · rw [he, hw.1]
    have lt := score_cases I he
    rw [if_neg hI] at lt
    by_contra hn
    exact (mul_lt_mul_of_pos_left lt (lt_of_le_of_ne (hw.2.1 I) (Ne.symm hn))).ne
      (eb I (mem_univ _))
  obtain ⟨h0,h1,h2,h3⟩ := (restricted_cover w off).mp hexact
  obtain ⟨s0,s1,s2,s3⟩ := (restricted_cover star off_star).mp star_exact
  funext I
  by_cases hI : I ∈ tight
  · simp only [tight, mem_insert, mem_singleton] at hI
    rcases hI with rfl|rfl|rfl|rfl <;> linarith only [h0,h1,h2,h3,s0,s1,s2,s3]
  · rw [off I hI, off_star I hI]

end
end MMT
