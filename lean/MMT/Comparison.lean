import MMT.Minima
import MMT.Layers
import MMT.Small

/-!
# Proposition 2, comparison for arbitrary and for at most three summands

Here a grouping is a finite set of disjoint nonempty blocks covering every
coordinate. Relabelling the groups leaves both the layer and its cost unchanged.
-/

namespace MMT
open Finset
noncomputable section

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
variable {A : Finset G} {B : ι → Finset G}

theorem full_layer [Nonempty ι] (c : Finset ι → ℝ) :
    IsGrouping ({univ} : Finset (Finset ι)) ∧ layerCost c {univ} 1 = c univ := by
  constructor
  · simp [IsGrouping, univ_nonempty, filter_singleton]
  · simp [layerCost, powersetCard_one]

theorem groupLog_eq [Nonempty ι] {c : Finset ι → ℝ}
    (hm : ∀ P l, IsGrouping P → 1 ≤ l → l ≤ P.card → c univ ≤ layerCost c P l) :
    groupLog c = c univ := by
  have h : IsLeast {x : ℝ | ∃ P l, IsGrouping P ∧ 1 ≤ l ∧ l ≤ P.card ∧
      layerCost c P l = x} (c univ) := by
    refine ⟨⟨{univ}, 1, (full_layer c).1, le_rfl, by simp, (full_layer c).2⟩, ?_⟩
    rintro _ ⟨P, l, hp, h, h', rfl⟩
    exact hm P l hp h h'
  exact h.csInf_eq

theorem groupLog_min [Nonempty ι] (c : Finset ι → ℝ) :
    (∃ P l, IsGrouping P ∧ 1 ≤ l ∧ l ≤ P.card ∧ layerCost c P l = groupLog c) ∧
    ∀ P l, IsGrouping P → 1 ≤ l → l ≤ P.card → groupLog c ≤ layerCost c P l := by
  classical
  let C := ((univ : Finset (Finset (Finset ι))) ×ˢ range (Fintype.card ι + 1)).filter
    (fun p => IsGrouping p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1.card)
  have memC (P : Finset (Finset ι)) (l : ℕ) (hp : IsGrouping P) (h : 1 ≤ l)
      (h' : l ≤ P.card) : (P, l) ∈ C :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_range.mpr
      (Nat.lt_succ_of_le (h'.trans (grouping_size hp)))⟩, hp, h, h'⟩
  have hn : C.Nonempty := ⟨_, memC {univ} 1 (full_layer c).1 le_rfl (by simp)⟩
  obtain ⟨⟨P, l⟩, hh, hmin⟩ := exists_min_image C (fun p => layerCost c p.1 p.2) hn
  obtain ⟨hp, h, h'⟩ := (mem_filter.mp hh).2
  have hs : IsLeast {x : ℝ | ∃ Q n, IsGrouping Q ∧ 1 ≤ n ∧ n ≤ Q.card ∧
      layerCost c Q n = x} (layerCost c P l) := by
    refine ⟨⟨P, l, hp, h, h', rfl⟩, ?_⟩
    rintro _ ⟨Q, n, hq, hn, hn', rfl⟩
    exact hmin _ (memC Q n hq hn hn')
  rw [groupLog, hs.csInf_eq]
  exact ⟨hs.1, fun Q n hq hn hn' => hs.2 ⟨Q, n, hq, hn, hn', rfl⟩⟩

/-- The exponential of the logarithmic optimum is the least actual cover product. -/
theorem fractionalBound_isLeast (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) :
    IsLeast {x : ℝ | ∃ w, IsCover w ∧ (∏ I, rate A B I ^ w I) = x}
      (fractionalBound A B) := by
  obtain ⟨⟨w, hw, he⟩, hm⟩ := fracLog_min (logRate_nonneg ha hb)
  refine ⟨⟨w, hw, by rw [← exp_cost ha hb, he, fractionalBound]⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [← exp_cost ha hb]
  exact Real.exp_le_exp.mpr (hm v hv)

/-- The grouped optimum includes the trivial full layer and is likewise attained. -/
theorem groupedBound_isLeast [Nonempty ι] (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) :
    IsLeast {x : ℝ | ∃ P l, IsGrouping P ∧ 1 ≤ l ∧ l ≤ P.card ∧
      (∏ J ∈ P.powersetCard l, rate A B (J.biUnion id)) ^
        (1 / ((P.card - 1).choose (l - 1) : ℝ) : ℝ) = x} (groupedBound A B) := by
  obtain ⟨⟨P, l, hp, hl, hle, he⟩, hm⟩ := groupLog_min (logRate A B)
  refine ⟨⟨P, l, hp, hl, hle, by rw [← exp_layerCost ha hb, he, groupedBound]⟩, ?_⟩
  rintro _ ⟨Q, n, hq, hn, hn', rfl⟩
  rw [← exp_layerCost ha hb]
  exact Real.exp_le_exp.mpr (hm Q n hq hn hn')

/-- Proposition 2, first assertion, on an arbitrary finite nonempty index type. -/
theorem comparison [Nonempty ι] (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) :
    mu A B ≤ fractionalBound A B ∧ fractionalBound A B ≤ groupedBound A B := by
  obtain ⟨P, l, hp, hl, hle, he⟩ := (groupLog_min (logRate A B)).1
  obtain ⟨w, hw, hc⟩ := layer_cover hp hl hle (logRate A B)
  exact ⟨mu_le_fractionalBound ha hb, Real.exp_le_exp.mpr
    (((fracLog_min (logRate_nonneg ha hb)).2 w hw).trans_eq (hc.trans he))⟩

/-- Proposition 2, equality for one, two or three summands. -/
theorem comparison_small {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3)
    (ha : A.Nonempty) {V : Fin k → Finset G} (hv : ∀ i, (V i).Nonempty) :
    fractionalBound A V = groupedBound A V := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨w, hw, he⟩ := (fracLog_min (logRate_nonneg ha hv)).1
  obtain ⟨P, l, hp, hl, hle, hc⟩ := small_bound hk hk' (logRate A V)
    (logRate_mono ha hv) (logRate_empty ha V) w hw
  exact le_antisymm (comparison ha hv).2 (Real.exp_le_exp.mpr
    (((groupLog_min (logRate A V)).2 P l hp hl hle).trans (hc.trans_eq he)))

end
end MMT
