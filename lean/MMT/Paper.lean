import MMT.Minima
import MMT.Reduction
import MMT.Endpoint

/-! # The displayed inequalities in the research note

The more general product theorem in MMT.Main allows an indexed list of
blocks. Here each nonempty block is used once, with weight zero allowed.
The empty block can be included in products since its rate is one.
-/
namespace MMT
open Finset
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
variable {A : Finset G} {B : ι → Finset G}

/-- Equation (2). The initial law is uniform on the whole set A. -/
theorem entropy_gain (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) :
    ∃ p : Path A B → ℝ, IsProb p ∧
      (∀ x ∈ A, (∑ v : Path A B with start v = x, p v) = 1 / (A.card : ℝ)) ∧
      Real.log (mu A B) ≤ ent p (pos univ) - ent p start := by
  obtain ⟨T, p, hn, hs, hp, hu, hl⟩ := hall_gain start (pos univ) A ha
    (fun v => v.1.property) (start_full A hb)
    (fun T => (univ.filter fun v : Path A B => start v ∈ T).image (pos univ))
    (fun _ => rfl)
  obtain ⟨U, hu', _, eq⟩ := (mu_min ha B).1
  have hpos : 0 < mu A B := eq ▸ rate_pos hu' hb univ
  refine ⟨p, hp, hu, (Real.log_le_log hpos ((mu_min ha B).2 T hn hs)).trans ?_⟩
  change Real.log ((sumset T B univ).card / (T.card : ℝ)) ≤ _
  rw [sumset_image B hs]
  exact hl

/-- Theorem 1 in the notation of (1), also exhibiting a single minimizer. -/
theorem theorem_1 (ha : A.Nonempty) (B : ι → Finset G) :
    ∃ T, T.Nonempty ∧ T ⊆ A ∧ rate T B univ = mu A B ∧
      ∀ w, IsCover w → mu A B ≤ ∏ I, rate A B I ^ w I := by
  obtain ⟨T, hn, hs, he⟩ := (mu_min ha B).1
  refine ⟨T, hn, hs, he, ?_⟩
  intro w hw
  obtain ⟨U, hu, ht, hl⟩ := conjecture_3_8 (B := B) ha (J := univ)
    (block := id) (w := w) (fun I _ => hw.2.1 I) hw.2.2
  exact ((mu_min ha B).2 U hu ht).trans hl

/-- A fractional partition attains the optimum among all fractional covers. -/
theorem optimal_partition (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) :
    ∃ v, IsCover v ∧ (∀ i, (∑ I : Finset ι with i ∈ I, v I) = 1) ∧
      (∏ I, rate A B I ^ v I) = fractionalBound A B := by
  obtain ⟨⟨w, hw, he⟩, hm⟩ := fracLog_min (logRate_nonneg ha hb)
  obtain ⟨v, hv, heq, hc⟩ := exact_partition (logRate A B) (logRate_mono ha hb)
    (logRate_empty ha B) w hw
  refine ⟨v, hv, heq, ?_⟩
  rw [← exp_cost ha hb, fractionalBound, le_antisymm (hc.trans_eq he) (hm v hv)]

end MMT
