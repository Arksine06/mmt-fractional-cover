import MMT.Max
import MMT.Cover
import MMT.Conclusion
import MMT.Sumsets

/-!
# The general fractional-cover sumset inequality

Madiman, Marcus and Tetali, Conjecture 3.8 (arXiv:0901.0055).
We use the entropy-maximizing recoupling method of Nair, Namayandeh and Zhu
(arXiv:2610.11614), imposing both endpoint marginals and treating all cuts
of the same finite path space, as in OpenAI Codex and Cinna Davis, ROWS.md, Section 2
(solved-conjectures, commit 992f96b). See the README for attribution.
The conclusion is stated in log and product form.
-/

namespace MMT
open Finset
open scoped Pointwise
noncomputable section
variable {ι G κ : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
variable {A : Finset G} {B : ι → Finset G}

def steps (w : Path A B) (i : ι) : G := (w.2 i).val

theorem pos_tail (I : Finset ι) (w : Path A B) :
    pos univ w = pos I w + ∑ i ∈ univ \ I, steps w i := by
  unfold pos steps
  rw [add_assoc, add_comm (∑ i ∈ I, (w.2 i).val), sum_sdiff (subset_univ I)]

/-- A left prefix and a right suffix meeting at the cut have exactly one splice. -/
theorem path_splice (I : Finset ι) :
    Splice (obs (start (A := A) (B := B)) steps I)
      (obs (pos univ) steps (univ \ I)) (pos I) := by
  have left : Determines (obs (start (A := A) (B := B)) steps I) (pos I) := by
    intro v w e
    obtain ⟨he,hf⟩ := obs_eq.mp e
    exact congrArg₂ (· + ·) he (sum_congr rfl hf)
  refine ⟨left, ?_, ?_⟩
  · intro v w e
    obtain ⟨he,hf⟩ := obs_eq.mp e
    rw [pos_tail I v, pos_tail I w, sum_congr rfl hf] at he
    exact add_right_cancel he
  · intro v w e
    let t : Path A B := (v.1, fun i => if i ∈ I then v.2 i else w.2 i)
    have ht : obs start steps I t = obs start steps I v := by
      refine obs_eq.mpr ⟨rfl, fun i hi => ?_⟩
      simp only [steps, t, if_pos hi]
    have high : ∀ i ∈ univ \ I, steps t i = steps w i := by
      intro i hi
      simp only [steps,t, if_neg (mem_sdiff.mp hi).2]
    have ht' : pos univ t = pos univ w := by
      rw [pos_tail I t, pos_tail I w, left _ _ ht, e, sum_congr rfl high]
    refine ⟨t, ⟨ht,obs_eq.mpr ⟨ht',high⟩⟩, ?_⟩
    intro l hl
    obtain ⟨hlx,hli⟩ := obs_eq.mp hl.1
    have hlo := (obs_eq.mp hl.2).2
    apply Prod.ext
    · exact Subtype.ext hlx
    · funext i
      apply Subtype.ext
      by_cases hi : i ∈ I
      · simpa only [steps, t, if_pos hi] using hli i hi
      · simpa only [steps, t, if_neg hi] using hlo i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)

variable [DecidableEq G]

/-- One path distribution, uniform on the starts, lies below the same
fractional-cover bound regardless of the law of its endpoints. -/
theorem path_gain (hA : A.Nonempty) (hB : ∀ i, (B i).Nonempty)
    {J : Finset κ} {block : κ → Finset ι} {w : κ → ℝ}
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (hc : ∀ i, 1 ≤ ∑ j ∈ J with i ∈ block j, w j)
    (p : Path A B → ℝ) (hp : IsProb p)
    (hu : ∀ x ∈ A, (∑ v : Path A B with start v = x, p v) = 1 / (A.card : ℝ)) :
    ent p (pos univ) - ent p start ≤
      ∑ j ∈ J, w j * Real.log ((sumset A B (block j)).card / (A.card : ℝ)) := by
  obtain ⟨q, hq, hx, hy, opt⟩ := exists_max hp start (pos univ)
  have hx' : ent q start = Real.log A.card := by
    rw [hx.ent_eq]
    exact ent_of_uniform hp start A (fun v => v.1.property) hu
  let U (I : Finset ι) := Real.log ((sumset A B I).card / (A.card : ℝ))
  have eq (I : Finset ι) : U I = Real.log (sumset A B I).card - Real.log A.card :=
    Real.log_div (Nat.cast_ne_zero.mpr (card_ne_zero.mpr (sumset_nonempty hA hB I)))
      (Nat.cast_ne_zero.mpr (card_ne_zero.mpr hA))
  have dom (I : Finset ι) (_ : I ⊆ univ) :
      ent q (pos I) - ent q start ≤ U I := by
    rw [eq I, hx']
    exact sub_le_sub (ent_le_log_card hq (pos I) _ (pos_mem_sumset I)) le_rfl
  have mono (I K : Finset ι) (hi : I ⊆ K) (_ : K ⊆ univ) : U I ≤ U K := by
    rw [eq I, eq K]
    refine sub_le_sub ?_ le_rfl
    exact Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (sumset_nonempty hA hB I)))
      (Nat.cast_le.mpr (sumset_card_mono A hB hi))
  have sub := cut_sub hq opt (u := steps) (z := pos) path_splice
  rw [← hy.ent_eq, ← hx.ent_eq]
  exact majorized_cover sub (by simp [show (pos ∅ : Path A B → G) = start by
    funext i; simp [pos]]) dom mono (fun _ _ => subset_univ _) hw (fun i _ => hc i)

/-- Conjecture 3.8 in logarithmic form, allowing a repeated block family. -/
theorem conjecture_3_8_log (hA : A.Nonempty) (hB : ∀ i, (B i).Nonempty)
    {J : Finset κ} {block : κ → Finset ι} {w : κ → ℝ}
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (hc : ∀ i, 1 ≤ ∑ j ∈ J with i ∈ block j, w j) :
    ∃ T : Finset G, T.Nonempty ∧ T ⊆ A ∧
      Real.log ((sumset T B univ).card / (T.card : ℝ)) ≤
        ∑ j ∈ J, w j * Real.log ((sumset A B (block j)).card / (A.card : ℝ)) := by
  obtain ⟨T, hn, ht, hr⟩ := exists_small_image start (pos univ) A hA
    (fun v => v.1.property) (start_full A hB)
    (fun T => (univ.filter fun v : Path A B => start v ∈ T).image (pos univ))
    (fun _ => rfl) _ (path_gain hA hB hw hc)
  exact ⟨T, hn, ht, by rw [sumset_image B ht]; exact hr⟩

/-- Real powers of positive numbers are written using exp and log. -/
theorem conjecture_3_8_exp (hA : A.Nonempty) (hB : ∀ i, (B i).Nonempty)
    {J : Finset κ} {block : κ → Finset ι} {w : κ → ℝ}
    (hw : ∀ j ∈ J, 0 ≤ w j)
    (hc : ∀ i, 1 ≤ ∑ j ∈ J with i ∈ block j, w j) :
    ∃ T : Finset G, T.Nonempty ∧ T ⊆ A ∧
      ((T + ∑ i, B i).card : ℝ) / T.card ≤
        ∏ j ∈ J, Real.exp (w j * Real.log ((A + ∑ i ∈ block j, B i).card / (A.card : ℝ))) := by
  obtain ⟨T, hn, ht, hr⟩ := conjecture_3_8_log hA hB hw hc
  have hpos : 0 < ((sumset T B univ).card : ℝ) / T.card :=
    div_pos (Nat.cast_pos.mpr (card_pos.mpr (sumset_nonempty hn hB univ)))
      (Nat.cast_pos.mpr (card_pos.mpr hn))
  have h := Real.exp_le_exp.mpr hr
  rw [Real.exp_log hpos, Real.exp_sum] at h
  exact ⟨T, hn, ht, h⟩

end
end MMT
