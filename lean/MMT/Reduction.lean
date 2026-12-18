import MMT.Defs

/-!
# Reducing fractional covers to exact coverage

At an index of coverage r, retain a fraction 1/r of each weight and push
the rest forward by deleting that index from the block. This is the same
transformation for every monotone cost. We keep any mass reaching the empty
block until the end of the pass.
-/
namespace MMT
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def coverage (w : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ I : Finset ι with i ∈ I, w I

private def redistribute (w : Finset ι → ℝ) (i : ι) (t : ℝ) (I : Finset ι) : ℝ :=
  t * w I + (1 - t) * ∑ J : Finset ι with J.erase i = I, w J

private lemma redistributed_coverage (w : Finset ι → ℝ) (i j : ι) (t : ℝ) :
    coverage (redistribute w i t) j =
      if j = i then t * coverage w j else coverage w j := by
  unfold coverage redistribute
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_fiberwise_eq_sum_filter univ (univ.filter (fun I => j ∈ I))
      (fun J : Finset ι => J.erase i) w]
  by_cases h : j = i
  · subst j
    simp
  · simp only [mem_filter, mem_univ, true_and, mem_erase, h, ne_eq, not_false_eq_true,
      if_false]
    ring

private lemma redistributed_cost {w c : Finset ι → ℝ} (hw : ∀ I, 0 ≤ w I)
    (hc : Monotone c) (i : ι) {t : ℝ} (ht : t ≤ 1) :
    cost c (redistribute w i t) ≤ cost c w := by
  let f := fun J : Finset ι => J.erase i
  have h : (∑ I, (∑ J : Finset ι with f J = I, w J) * c I) ≤ cost c w := by
    have eq : (∑ I, (∑ J : Finset ι with f J = I, w J) * c I) =
        ∑ J, w J * c (f J) := by
      rw [← sum_fiberwise univ f (fun J => w J * c (f J))]
      apply sum_congr rfl
      intro I _
      rw [sum_mul]
      exact sum_congr rfl fun J hJ => by rw [(mem_filter.mp hJ).2]
    rw [eq]
    exact sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hc (erase_subset i J)) (hw J)
  calc
    _ = t * cost c w + (1-t) * (∑ I, (∑ J : Finset ι with f J = I, w J) * c I) := by
      simp only [cost, redistribute, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, f]
    _ ≤ t * cost c w + (1-t) * cost c w :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht))
    _ = _ := by ring

private lemma reduce_on (w : Finset ι → ℝ) (hw : IsCover w) (S : Finset ι) :
    ∃ v, (∀ I, 0 ≤ v I) ∧ (∀ i, 1 ≤ coverage v i) ∧ (∀ i ∈ S, coverage v i = 1) ∧
      ∀ c, Monotone c → cost c v ≤ cost c w := by
  induction S using Finset.induction_on with
  | empty => exact ⟨w, hw.2.1, hw.2.2, by simp, fun _ _ => le_rfl⟩
  | @insert i S hi ih =>
    obtain ⟨v, hv, hc, he, hm⟩ := ih
    let t := (coverage v i)⁻¹
    have hpos : 0 < coverage v i := zero_lt_one.trans_le (hc i)
    have ht : t ≤ 1 := inv_le_one_of_one_le₀ (hc i)
    have eq : t * coverage v i = 1 := inv_mul_cancel₀ hpos.ne'
    refine ⟨redistribute v i t, ?_, ?_, ?_, ?_⟩
    · intro I
      exact add_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (hv I))
        (mul_nonneg (sub_nonneg.mpr ht) (sum_nonneg fun J _ => hv J))
    · intro j
      rw [redistributed_coverage]
      by_cases h : j = i
      · subst j
        simp [eq]
      · rw [if_neg h]
        exact hc j
    · intro j hj
      rw [redistributed_coverage]
      rcases mem_insert.mp hj with rfl | hj
      · rw [if_pos rfl, eq]
      · have hne : j ≠ i := fun h => hi (h ▸ hj)
        rw [if_neg hne, he j hj]
    · intro c hmc
      exact (redistributed_cost hv hmc i ht).trans (hm c hmc)

/-- One exact fractional partition works simultaneously for all normalized
monotone costs. -/
theorem exact_partition_uniform (w : Finset ι → ℝ) (hw : IsCover w) :
    ∃ v, IsCover v ∧ (∀ i : ι, (∑ I : Finset ι with i ∈ I, v I) = 1) ∧
      ∀ c, Monotone c → c ∅ = 0 → cost c v ≤ cost c w := by
  obtain ⟨u, hu, _, he, hm⟩ := reduce_on w hw univ
  let v := fun I => if I = ∅ then 0 else u I
  have hv (i : ι) : (∑ I : Finset ι with i ∈ I, v I) = 1 := by
    refine Eq.trans ?_ (he i (mem_univ i))
    apply sum_congr rfl
    intro I hI
    exact if_neg (ne_empty_of_mem (mem_filter.mp hI).2)
  refine ⟨v, ⟨by simp [v], ?_, fun i => (hv i).ge⟩, hv, ?_⟩
  · intro I
    by_cases hi : I = ∅
    · simp [v, hi]
    · simpa [v, hi] using hu I
  · intro c hc hz
    suffices cost c v = cost c u from this.trans_le (hm c hc)
    apply sum_congr rfl
    intro I _
    by_cases hi : I = ∅ <;> simp [v, hi, hz]

/-- The exact-coverage reduction in §1. -/
theorem exact_partition (c : Finset ι → ℝ) (hc : Monotone c) (hz : c ∅ = 0)
    (w : Finset ι → ℝ) (hw : IsCover w) :
    ∃ v, IsCover v ∧ (∀ i : ι, (∑ I : Finset ι with i ∈ I, v I) = 1) ∧
      cost c v ≤ cost c w := by
  obtain ⟨v, hv, he, hm⟩ := exact_partition_uniform w hw
  exact ⟨v, hv, he, hm c hc hz⟩

end
end MMT
