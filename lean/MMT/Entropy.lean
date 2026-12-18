import MMT.Basic

/-!
# Finite Shannon entropy

The proof uses a cross-entropy bound against a finite list of weighted
labels. Repetitions in that list are allowed. For strong subadditivity the
list is indexed by pairs of input points in a common fiber of the coarsening.
-/

namespace MMT

open Finset
open scoped Classical
noncomputable section
variable {Ω α β γ : Type*} [Fintype Ω] {p : Ω → ℝ}

private theorem e_sum_div {ι : Type*} (S : Finset ι) (f : ι → ℝ) (x : ℝ) :
    (∑ i ∈ S, f i) / x = ∑ i ∈ S, f i / x := by
  simp only [div_eq_mul_inv, sum_mul]

private theorem e_mass_pos (hp : IsProb p) (a : Ω → α) (i : Ω)
    (hi : 0 < p i) : 0 < mass p a i := by
  refine lt_of_lt_of_le hi ?_
  unfold mass
  have h : ∀ j ∈ (univ : Finset Ω), 0 ≤ if a j = a i then p j else 0 := by
    intro j _
    split
    · exact hp.1 _
    · exact le_rfl
  simpa using single_le_sum h (mem_univ i)

private theorem e_cell_le (a : Ω → α) (x : α) (p : Ω → ℝ) :
    (∑ i : Ω, if a i = x then p i / mass p a i else 0) ≤ 1 := by
  let m := ∑ j : Ω, if a j = x then p j else 0
  calc
    _ = (∑ i : Ω, if a i = x then p i else 0) / m := by
      rw [e_sum_div]
      apply sum_congr rfl
      intro i _
      by_cases h : a i = x
      · rw [if_pos h, if_pos h]
        simp only [mass, h, m]
      · rw [if_neg h, if_neg h, zero_div]
    _ = m / m := rfl
    _ ≤ 1 := div_self_le_one m

private theorem e_cross (hp : IsProb p) (a : Ω → α) (S : Finset β) (b : β → α)
    (q : β → ℝ) (hq : ∀ j ∈ S, 0 ≤ q j) (hs : (∑ j ∈ S, q j) ≤ 1)
    (r : Ω → ℝ) (hr : ∀ i, r i = ∑ j ∈ S, if a i = b j then q j else 0)
    (hpos : ∀ i, 0 < p i → 0 < r i) :
    ent p a ≤ -(∑ i, p i * Real.log (r i)) := by
  have bound : (∑ i, p i * (r i / mass p a i)) ≤ 1 := by
    calc
      _ = ∑ i : Ω, ∑ j ∈ S,
            (if a i = b j then p i / mass p a i else 0) * q j := by
          apply sum_congr rfl
          intro i _
          rw [hr i, e_sum_div, mul_sum]
          apply sum_congr rfl
          intro j _
          by_cases h : a i = b j
          · rw [if_pos h, if_pos h]
            ring
          · simp [h]
      _ = ∑ j ∈ S, ∑ i : Ω,
            (if a i = b j then p i / mass p a i else 0) * q j := sum_comm
      _ ≤ ∑ j ∈ S, q j := by
          apply sum_le_sum
          intro j hj
          rw [← sum_mul]
          exact mul_le_of_le_one_left (hq j hj) (e_cell_le a (b j) p)
      _ ≤ 1 := hs
  have hlog : ∀ i, p i * Real.log (r i) - p i * Real.log (mass p a i)
                  ≤ p i * (r i / mass p a i) - p i := by
    intro i
    rcases (hp.1 i).eq_or_lt with hi | hi
    · simp [← hi]
    have hm := e_mass_pos hp a i hi
    have hri := hpos i hi
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hri hm)) hi.le
    rwa [Real.log_div hri.ne' hm.ne', mul_sub, mul_sub, mul_one] at h
  have l := sum_le_sum (s := univ) (fun i _ => hlog i)
  rw [sum_sub_distrib, sum_sub_distrib, hp.2] at l
  unfold ent
  linarith

/-- Strong subadditivity for a pair of finite random variables with
an arbitrary common factor. The ambient label types can be infinite. -/
theorem ssa (hp : IsProb p) (a : Ω → α) (b : Ω → β) (z : Ω → γ)
    (ha : ∀ i j, a i = a j → z i = z j)
    (hb : ∀ i j, b i = b j → z i = z j) :
    ent p (fun i => (a i,b i)) + ent p z ≤ ent p a + ent p b := by
  let q : Ω × Ω → ℝ := fun jk =>
    if z jk.2 = z jk.1 then p jk.1 * p jk.2 / mass p z jk.1 else 0
  have hq : ∀ jk ∈ (univ : Finset (Ω × Ω)), 0 ≤ q jk := by
    intro jk _
    dsimp only [q]
    split
    · apply div_nonneg (mul_nonneg (hp.1 _) (hp.1 _))
      exact sum_nonneg fun i _ => by split <;> simp [hp.1]
    · exact le_rfl
  have hs : (∑ jk : Ω × Ω, q jk) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ hp.2.le
    apply sum_le_sum
    intro j _
    calc
      _ = p j * (mass p z j / mass p z j) := by
        rw [← mul_div_assoc, show mass p z j =
          ∑ k, if z k = z j then p k else 0 from rfl, mul_sum, e_sum_div]
        apply sum_congr rfl
        intro k _
        dsimp only [q]
        rw [mul_ite, mul_zero, ite_div, zero_div]
        rfl
      _ ≤ p j := mul_le_of_le_one_right (hp.1 _) (div_self_le_one _)
  let r : Ω → ℝ := fun i => mass p a i * mass p b i / mass p z i
  have hr : ∀ i, r i = ∑ jk : Ω × Ω,
      if (a i,b i) = (a jk.1,b jk.2) then q jk else 0 := by
    intro i
    rw [Fintype.sum_prod_type]
    dsimp only [r]
    rw [show mass p a i = ∑ j, if a j = a i then p j else 0 from rfl,
      show mass p b i = ∑ k, if b k = b i then p k else 0 from rfl,
      sum_mul, e_sum_div]
    apply sum_congr rfl
    intro j _
    rw [mul_sum, e_sum_div]
    apply sum_congr rfl
    intro k _
    dsimp only [q]
    by_cases h : a j = a i
    · by_cases g : b k = b i
      · have hj := ha j i h
        have hk := hb k i g
        have he : mass p z j = mass p z i := by simp only [mass, hj]
        simp only [h, g, hj, hk, he, if_true]
      · simp [g, Ne.symm g]
    · simp [h, Ne.symm h]
  have hpos : ∀ i, 0 < p i → 0 < r i := fun i hi =>
    div_pos (mul_pos (e_mass_pos hp a i hi) (e_mass_pos hp b i hi)) (e_mass_pos hp z i hi)
  have hcross := e_cross hp (fun i => (a i,b i)) univ
    (fun jk : Ω × Ω => (a jk.1,b jk.2)) q hq hs r (by
      intro i
      refine (hr i).trans (sum_congr rfl ?_)
      intro j _
      by_cases h : (a i, b i) = (a j.1, b j.2)
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]) hpos
  have hlog : ∀ i, p i * Real.log (r i) =
      (p i * Real.log (mass p a i) + p i * Real.log (mass p b i)) -
        p i * Real.log (mass p z i) := by
    intro i
    rcases (hp.1 i).eq_or_lt with hi | hi
    · simp [← hi]
    have ha' := (e_mass_pos hp a i hi).ne'
    have hb' := (e_mass_pos hp b i hi).ne'
    have hz' := (e_mass_pos hp z i hi).ne'
    dsimp only [r]
    rw [Real.log_div (mul_ne_zero ha' hb') hz', Real.log_mul ha' hb', mul_sub, mul_add]
  simp only [hlog, sum_sub_distrib, sum_add_distrib] at hcross
  unfold ent at hcross ⊢
  linarith

/-- The entropy of a random variable is at most the log of its alphabet size. -/
theorem ent_le_log_card (hp : IsProb p) (a : Ω → α) (S : Finset α)
    (hs : ∀ i, a i ∈ S) : ent p a ≤ Real.log S.card := by
  let q := fun _ : α => (S.card : ℝ)⁻¹
  have hq : ∀ j ∈ S, 0 ≤ q j := fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hsum : (∑ j ∈ S, q j) ≤ 1 := by
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact div_self_le_one _
  have hr : ∀ i, (S.card : ℝ)⁻¹ = ∑ j ∈ S, if a i = id j then q j else 0 := by
    intro i
    simp only [id_eq, sum_ite_eq, hs i, if_true, q]
  have hpos : ∀ i : Ω, 0 < p i → 0 < (S.card : ℝ)⁻¹ :=
    fun i _ => inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨a i, hs i⟩))
  have h := e_cross hp a S id q hq hsum (fun _ => (S.card : ℝ)⁻¹) hr hpos
  simpa only [Real.log_inv, ← sum_mul, hp.2, one_mul, neg_neg] using h

end
end MMT
