import MMT.Theorem

/-!
# The weighted endpoint estimate

This is the estimate credited in §2 of the note to OpenAI Codex and Cinna
Davis (ROWS.md, §2, equation (3), revision 992f96b). A feasible coupling is
given by p. The maximizing coupling has the same two marginal laws and
works for all equal-coverage weights at once. We use submodularity and its
tight modular minorant to perform the averaging.
-/

namespace MMT
open Finset
open MMT.Greedy

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
variable {A : Finset G} {B : ι → Finset G}

/-- The simultaneous cut identity (4) for a law maximizing full path
entropy subject to both endpoint marginals. -/
theorem endpoint_identity {p : Path A B → ℝ} (hp : IsProb p)
    (opt : ∀ r, IsProb r → Agree r p start → Agree r p (pos univ) → ent r id ≤ ent p id)
    (I : Finset ι) :
    ent p (pos I) =
      ent p (obs start steps I) + ent p (obs (pos univ) steps (univ \ I)) - ent p id := by
  let a : Path A B → _ := obs start steps I
  let b : Path A B → _ := obs (pos univ) steps (univ \ I)
  have h := path_splice (A := A) (B := B) I
  have hm := splice_bound hp opt h
    (fun _ _ e => (obs_eq.mp e).1) (fun _ _ e => (obs_eq.mp e).1)
  have hs := ssa hp a b (pos I) h.left h.right
  have he : ent p (fun w => (a w, b w)) = ent p id := by
    refine ent_congr p ?_
    intro v w
    constructor
    · intro e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨k, _, uniq⟩ := h.join w w rfl
      exact (uniq v ⟨e₁, e₂⟩).trans (uniq w ⟨rfl, rfl⟩).symm
    · exact fun e => congrArg (fun v => (a v, b v)) e
  rw [he] at hs
  unfold a b at hs
  linarith

/-- Equation (3), with the common law quantified before the weights and
their common coverage. Neither endpoint needs to be uniform. -/
theorem endpoint_estimate {p : Path A B → ℝ} (hp : IsProb p) :
    ∃ r, IsProb r ∧ Agree r p start ∧ Agree r p (pos univ) ∧
      ∀ (w : Finset ι → ℝ) (q : ℝ),
        (∀ I, 0 ≤ w I) → (∑ I, w I) = 1 →
        (∀ i, (∑ I : Finset ι with i ∈ I, w I) = q) →
        (1 - q) * ent r start + q * ent r (pos univ) ≤
          ∑ I, w I * ent r (pos I) := by
  obtain ⟨r, hr, hx, hy, opt⟩ := exists_max hp start (pos univ)
  have sub := cut_sub hr opt (u := steps) (z := pos) path_splice
  have hz : (pos ∅ : Path A B → G) = start := by funext i; simp [pos]
  obtain ⟨c, he, hlow⟩ := tight_minorant sub.diminishing (by simp [hz])
  refine ⟨r, hr, hx, hy, ?_⟩
  intro w q hw hsum hcov
  have h := sum_le_sum (s := univ) fun I _ =>
    mul_le_mul_of_nonneg_left (hlow I (subset_univ _)) (hw I)
  have hb := sum_by_coordinate (J := univ) (S := univ) (w := w) (block := id)
    (fun _ _ => subset_univ _) c
  simp only [id_eq, hcov, ← mul_sum, he] at hb
  rw [hb] at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul] at h
  linarith

end MMT
