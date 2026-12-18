import MMT.Defs

/-!
# Complete layers on a grouping

A grouping partitions the indices into disjoint nonempty blocks. Choosing
a layer uniformly, with the normalizing factor determined by the degree
of any index, gives a fractional partition on the original index set.
-/
namespace MMT
open Finset

variable {ι : Type*} [DecidableEq ι] {P J : Finset (Finset ι)} {l : ℕ}

private lemma unique_block (hp : IsGrouping P) (i : ι) :
    ∃! S, S ∈ P ∧ i ∈ S := by
  simpa only [mem_filter] using card_eq_one_iff_existsUnique.mp (hp.2 i)

theorem grouping_disjoint (hp : IsGrouping P) {S T : Finset ι}
    (hS : S ∈ P) (hT : T ∈ P) (hne : S ≠ T) : Disjoint S T := by
  apply disjoint_left.mpr
  intro i hi hj
  exact hne ((unique_block hp i).unique ⟨hS, hi⟩ ⟨hT, hj⟩)

private lemma subfamily_sizes (hp : IsGrouping P) (hj : J ⊆ P) :
    (J.biUnion id).card = ∑ S ∈ J, S.card :=
  card_biUnion (fun _ hS _ hT hne => grouping_disjoint hp (hj hS) (hj hT) hne)

private lemma subfamily_size (hp : IsGrouping P) (hj : J ⊆ P) :
    J.card ≤ (J.biUnion id).card := by
  rw [subfamily_sizes hp hj, card_eq_sum_ones]
  exact sum_le_sum fun S hS => card_pos.mpr (hp.1 S (hj hS))

theorem layer_size (hp : IsGrouping P) (hj : J ∈ P.powersetCard l) :
    l ≤ (J.biUnion id).card := by
  obtain ⟨sub, eq⟩ := mem_powersetCard.mp hj
  exact eq ▸ subfamily_size hp sub

theorem layer_degree (hp : IsGrouping P) (hl : 1 ≤ l) (i : ι) :
    ((P.powersetCard l).filter (fun J => i ∈ J.biUnion id)).card =
      (P.card - 1).choose (l - 1) := by
  obtain ⟨S, ⟨hs, hi⟩, hu⟩ := unique_block hp i
  have eq : ((P.powersetCard l).filter (fun J => i ∈ J.biUnion id)) =
      ((P.powersetCard l).filter ({S} ⊆ ·)) := by
    apply filter_congr
    intro J hj
    rw [singleton_subset_iff, mem_biUnion]
    constructor
    · rintro ⟨T, ht, hit⟩
      have : T = S := hu T ⟨(mem_powersetCard.mp hj).1 ht, hit⟩
      exact this ▸ ht
    · exact fun h => ⟨S, h, hi⟩
  rw [eq]
  simpa only [card_singleton] using card_filter_powersetCard_subset {S} P l
    (singleton_subset_iff.mpr hs) (by simpa using hl)

variable [Fintype ι]

theorem grouping_univ (hp : IsGrouping P) : P.biUnion id = univ := by
  apply eq_univ_of_forall
  intro i
  obtain ⟨S, ⟨hs, hi⟩, _⟩ := unique_block hp i
  exact mem_biUnion.mpr ⟨S, hs, hi⟩

theorem grouping_sizes (hp : IsGrouping P) :
    ∑ S ∈ P, S.card = Fintype.card ι := by
  rw [← subfamily_sizes hp (Subset.refl P), grouping_univ hp, card_univ]

theorem grouping_size (hp : IsGrouping P) : P.card ≤ Fintype.card ι :=
  (subfamily_size hp (Subset.refl P)).trans (card_le_univ _)

theorem layer_proper (hp : IsGrouping P) (hlt : l < P.card)
    (hj : J ∈ P.powersetCard l) : (J.biUnion id).card < Fintype.card ι := by
  obtain ⟨sub, eq⟩ := mem_powersetCard.mp hj
  obtain ⟨S, hs, hn⟩ := exists_mem_notMem_of_card_lt_card (eq.trans_lt hlt)
  obtain ⟨i, hi⟩ := hp.1 S hs
  rw [← card_univ]
  refine card_lt_card ⟨subset_univ _, ?_⟩
  intro h
  obtain ⟨T, ht, hit⟩ := mem_biUnion.mp (h (mem_univ i))
  exact hn (((unique_block hp i).unique ⟨sub ht, hit⟩ ⟨hs, hi⟩) ▸ ht)

theorem layer_total (hp : IsGrouping P) (hl : 1 ≤ l) :
    (∑ J ∈ P.powersetCard l, ((J.biUnion id).card : ℝ)) =
      (Fintype.card ι : ℝ) * ((P.card - 1).choose (l - 1) : ℝ) := by
  calc
    _ = ∑ J ∈ P.powersetCard l, ∑ i : ι, if i ∈ J.biUnion id then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro J _
      rw [← sum_filter, show univ.filter (fun i => i ∈ J.biUnion id) = J.biUnion id by
        ext i; simp]
      simp
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_filter, sum_const, layer_degree hp hl]
      simp

/-- Push the uniform weights of a complete layer along the block union map.
Every index occurs with total weight exactly one. -/
theorem layer_partition (hp : IsGrouping P) (hl : 1 ≤ l) (hle : l ≤ P.card)
    (c : Finset ι → ℝ) :
    ∃ w, IsCover w ∧ (∀ i : ι, (∑ I : Finset ι with i ∈ I, w I) = 1) ∧
      cost c w = layerCost c P l := by
  let d : ℝ := (P.card - 1).choose (l - 1)
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hle 1))
  let f : Finset (Finset ι) → Finset ι := fun J => J.biUnion id
  let w : Finset ι → ℝ := fun I => ∑ J ∈ P.powersetCard l with f J = I, d⁻¹
  have exact_cover (i : ι) : (∑ I : Finset ι with i ∈ I, w I) = 1 := by
    unfold w
    rw [sum_fiberwise_eq_sum_filter (P.powersetCard l)
      (univ.filter (fun I => i ∈ I)) f (fun _ => d⁻¹)]
    simp only [mem_filter, mem_univ, true_and, f, sum_const, layer_degree hp hl, nsmul_eq_mul]
    exact mul_inv_cancel₀ hd.ne'
  refine ⟨w, ⟨?_, ?_, fun i => (exact_cover i).ge⟩, exact_cover, ?_⟩
  · apply sum_eq_zero
    intro J h
    obtain ⟨hj, hzero⟩ := mem_filter.mp h
    have hpos : 0 < (f J).card := lt_of_lt_of_le hl (layer_size hp hj)
    rw [hzero, card_empty] at hpos
    exact (lt_irrefl _ hpos).elim
  · intro I
    exact sum_nonneg (fun _ _ => inv_nonneg.mpr hd.le)
  · unfold cost w
    simp_rw [sum_mul]
    rw [sum_fiberwise' (P.powersetCard l) f (fun I => d⁻¹ * c I), ← mul_sum,
      layerCost, div_eq_inv_mul]

/-- Every grouped complete layer is available among the fractional covers. -/
theorem layer_cover (hp : IsGrouping P) (hl : 1 ≤ l) (hle : l ≤ P.card)
    (c : Finset ι → ℝ) : ∃ w, IsCover w ∧ cost c w = layerCost c P l := by
  obtain ⟨w, hw, _, eq⟩ := layer_partition hp hl hle c
  exact ⟨w, hw, eq⟩

end MMT
