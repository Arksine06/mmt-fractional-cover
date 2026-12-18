import MMT.Agree

/-!
# Maximum entropy with two prescribed finite marginals

The feasible set is a closed subset of a finite product of unit intervals.
No positivity assumption on individual atoms is required.
-/

namespace MMT

open Finset Filter Topology
open scoped Classical
noncomputable section

variable {Ω α β : Type*} [Fintype Ω] {p : Ω → ℝ}

private theorem max_xlogx :
    ContinuousOn (fun t : ℝ => t * Real.log t) (Set.Ici 0) := by
  intro t ht
  by_cases h : t = 0
  · subst t
    apply continuousWithinAt_Ioi_iff_Ici.mp
    have hlim := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).neg
    simpa only [ContinuousWithinAt, Function.comp_def, Real.log_inv, pow_one,
      one_mul, mul_one, add_zero, div_inv_eq_mul, neg_mul, mul_neg, neg_neg, neg_zero,
      zero_mul, mul_comm] using hlim
  · exact (continuousAt_id.mul (Real.continuousAt_log h)).continuousWithinAt

private theorem max_ent_continuous :
    ContinuousOn (fun q : Ω → ℝ => ent q id) {q | IsProb q} := by
  have h : ∀ q : Ω → ℝ, ∀ i, mass q id i = q i := by
    intro q i
    simp [mass]
  simp only [ent, h]
  apply ContinuousOn.neg
  apply continuousOn_finsetSum
  intro i _
  exact max_xlogx.comp (continuous_apply i).continuousOn fun _ hq => hq.1 i

private theorem max_simplex_compact :
    IsCompact {q : Ω → ℝ | IsProb q} := by
  have hc : IsCompact {q : Ω → ℝ | ∀ i, q i ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  apply hc.of_isClosed_subset
  · change IsClosed ({q : Ω → ℝ | ∀ i, 0 ≤ q i} ∩ {q : Ω → ℝ | ∑ i, q i = 1})
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · intro q hq i
    exact ⟨hq.1 i, (single_le_sum (s := univ) (f := q)
      (fun j _ => hq.1 j) (mem_univ i)).trans hq.2.le⟩

private theorem max_agree_closed (p : Ω → ℝ) (x : Ω → α) :
    IsClosed {q : Ω → ℝ | Agree q p x} := by
  rw [show {q : Ω → ℝ | Agree q p x} =
      ⋂ u : Ω → ℝ, ⋂ (_ : ∀ i j, x i = x j → u i = u j),
        {q : Ω → ℝ | ∑ i, q i * u i = ∑ i, p i * u i} by
          ext q
          simp only [Agree, Set.mem_ofPred_eq, Set.mem_iInter]]
  apply isClosed_iInter
  intro u
  apply isClosed_iInter
  intro _
  exact isClosed_eq (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul continuous_const) continuous_const

/-- Maximize the entropy of the entire sample subject to both marginal laws. -/
theorem exists_max (hp : IsProb p) (x : Ω → α) (y : Ω → β) :
    ∃ q : Ω → ℝ, IsProb q ∧ Agree q p x ∧ Agree q p y ∧
      ∀ r : Ω → ℝ, IsProb r → Agree r q x → Agree r q y → ent r id ≤ ent q id := by
  let K := {q : Ω → ℝ | IsProb q} ∩ {q | Agree q p x} ∩ {q | Agree q p y}
  have hK : IsCompact K :=
    (max_simplex_compact.inter_right (max_agree_closed p x)).inter_right (max_agree_closed p y)
  have hnonempty : K.Nonempty := ⟨p, ⟨hp, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hnonempty
    (max_ent_continuous.mono fun _ h => h.1.1)
  refine ⟨q, hq.1.1, hq.1.2, hq.2, ?_⟩
  intro r hr hx hy
  exact hmax (show r ∈ K from
    ⟨⟨hr, fun u hu => (hx u hu).trans (hq.1.2 u hu)⟩,
       fun u hu => (hy u hu).trans (hq.2 u hu)⟩)

end
end MMT
