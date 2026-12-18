import MMT.Defs
import MMT.Main

/-!
# Minimization over all fractional covers

A cover can be clipped at one, even if some blocks have zero cost.
Compactness then gives an optimizer. We keep all the blocks, with the
empty block fixed at weight zero, and work in logarithmic coordinates.
-/

namespace MMT
open Finset
open scoped Pointwise
noncomputable section
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]

def logRate (A : Finset G) (B : ι → Finset G) (I : Finset ι) : ℝ :=
  Real.log (rate A B I)

def fracLog (c : Finset ι → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ w, IsCover w ∧ cost c w = x}

def groupLog (c : Finset ι → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ P l, IsGrouping P ∧ 1 ≤ l ∧ l ≤ P.card ∧ layerCost c P l = x}

def fractionalBound (A : Finset G) (B : ι → Finset G) : ℝ :=
  Real.exp (fracLog (logRate A B))

def groupedBound (A : Finset G) (B : ι → Finset G) : ℝ :=
  Real.exp (groupLog (logRate A B))

variable {A : Finset G} {B : ι → Finset G}

omit [Fintype ι] [DecidableEq ι] in
theorem rate_pos (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) (I : Finset ι) :
    0 < rate A B I :=
  div_pos (Nat.cast_pos.mpr (card_pos.mpr (sumset_nonempty ha hb I)))
    (Nat.cast_pos.mpr (card_pos.mpr ha))

omit [Fintype ι] [DecidableEq ι] in
theorem logRate_empty (ha : A.Nonempty) (B : ι → Finset G) : logRate A B ∅ = 0 := by
  have hp : (A.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ha)).ne'
  simp [logRate, rate, div_self hp]

omit [Fintype ι] in
theorem logRate_mono (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) :
    Monotone (logRate A B) := by
  intro I J hij
  exact Real.log_le_log (rate_pos ha hb I) (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (sumset_card_mono A hb hij)) (Nat.cast_nonneg _))

omit [Fintype ι] in
theorem logRate_nonneg (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) (I : Finset ι) :
    0 ≤ logRate A B I :=
  (logRate_empty ha B).symm.le.trans (logRate_mono ha hb (empty_subset I))

omit [DecidableEq ι] in
theorem exp_cost (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) (w : Finset ι → ℝ) :
    Real.exp (cost (logRate A B) w) = ∏ I, rate A B I ^ w I := by
  rw [cost, Real.exp_sum]
  apply prod_congr rfl
  intro I _
  rw [Real.rpow_def_of_pos (rate_pos ha hb I), mul_comm, logRate]

omit [Fintype ι] in
theorem exp_layerCost (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty)
    (P : Finset (Finset ι)) (l : ℕ) :
    Real.exp (layerCost (logRate A B) P l) =
      (∏ J ∈ P.powersetCard l, rate A B (J.biUnion id)) ^
        (1 / ((P.card - 1).choose (l - 1) : ℝ) : ℝ) := by
  rw [Real.rpow_def_of_pos (prod_pos fun J _ => rate_pos ha hb (J.biUnion id)),
    Real.log_prod (fun J _ => (rate_pos ha hb (J.biUnion id)).ne'), one_div, ← div_eq_mul_inv]
  rfl

private theorem clip_cover {w : Finset ι → ℝ} (hw : IsCover w) :
    IsCover (fun I => min (w I) 1) := by
  refine ⟨by simp [hw.1], fun I => le_min (hw.2.1 I) zero_le_one, ?_⟩
  intro i
  by_cases h : ∀ I : Finset ι, i ∈ I → w I ≤ 1
  · refine (hw.2.2 i).trans_eq (sum_congr rfl ?_)
    intro I hi
    exact (min_eq_left (h I (mem_filter.mp hi).2)).symm
  push Not at h
  obtain ⟨I, hi, he⟩ := h
  refine (le_min he.le le_rfl).trans ?_
  exact single_le_sum (f := fun J => min (w J) 1)
    (fun J _ => le_min (hw.2.1 J) zero_le_one) (mem_filter.mpr ⟨mem_univ I, hi⟩)

private theorem cover_closed : IsClosed {w : Finset ι → ℝ | IsCover w} := by
  change IsClosed ({w : Finset ι → ℝ | w ∅ = 0} ∩ ({w | ∀ I, 0 ≤ w I} ∩
    {w | ∀ i, 1 ≤ ∑ I : Finset ι with i ∈ I, w I}))
  refine (isClosed_eq (continuous_apply _) continuous_const).inter (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun I => isClosed_le continuous_const (continuous_apply I)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_finsetSum _ fun I _ => continuous_apply I)

theorem fracLog_eq {c w : Finset ι → ℝ} (hw : IsCover w)
    (hm : ∀ v, IsCover v → cost c w ≤ cost c v) : fracLog c = cost c w := by
  have h : IsLeast {x : ℝ | ∃ v, IsCover v ∧ cost c v = x} (cost c w) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hm v hv
  exact h.csInf_eq

theorem fracLog_min {c : Finset ι → ℝ} (hc : ∀ I, 0 ≤ c I) :
    (∃ w, IsCover w ∧ cost c w = fracLog c) ∧
    ∀ v, IsCover v → fracLog c ≤ cost c v := by
  let K := {w : Finset ι → ℝ | ∀ I, w I ∈ Set.Icc (0 : ℝ) 1} ∩ {w | IsCover w}
  have hK : IsCompact K :=
    (isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right cover_closed
  let u := fun I : Finset ι => if I = ∅ then (0 : ℝ) else 1
  have hu : ∀ I, u I ∈ Set.Icc (0 : ℝ) 1 := by
    intro I
    unfold u
    split <;> simp
  have hne : K.Nonempty := by
    refine ⟨u, hu, by simp [u], fun I => (hu I).1, ?_⟩
    intro i
    have he : 1 = u {i} := by simp [u]
    exact he.le.trans (single_le_sum (f := u) (fun J _ => (hu J).1)
      (mem_filter.mpr ⟨mem_univ _, mem_singleton_self i⟩))
  have hcont : Continuous (cost c) :=
    continuous_finsetSum _ fun I _ => (continuous_apply I).mul continuous_const
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hm : ∀ v, IsCover v → cost c w ≤ cost c v := by
    intro v hv
    have hv' := clip_cover hv
    refine (hmin (show (fun I => min (v I) 1) ∈ K from
      ⟨fun I => ⟨hv'.2.1 I, min_le_right _ _⟩, hv'⟩)).trans ?_
    exact sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (hc I)
  rw [fracLog_eq hw.2 hm]
  exact ⟨⟨w, hw.2, rfl⟩, hm⟩

omit [DecidableEq ι] in
theorem mu_min (ha : A.Nonempty) (B : ι → Finset G) :
    (∃ T, T.Nonempty ∧ T ⊆ A ∧ rate T B univ = mu A B) ∧
    ∀ T, T.Nonempty → T ⊆ A → mu A B ≤ rate T B univ := by
  classical
  let C := A.powerset.filter Finset.Nonempty
  have hC : C.Nonempty := ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, ha⟩⟩
  obtain ⟨T, ht, hm⟩ := exists_min_image C (fun U => rate U B univ) hC
  have hs : IsLeast {x : ℝ | ∃ U : Finset G, U.Nonempty ∧ U ⊆ A ∧ rate U B univ = x}
      (rate T B univ) := by
    refine ⟨⟨T, (mem_filter.mp ht).2, mem_powerset.mp (mem_filter.mp ht).1, rfl⟩, ?_⟩
    rintro _ ⟨U, hn, hu, rfl⟩
    exact hm U (mem_filter.mpr ⟨mem_powerset.mpr hu, hn⟩)
  rw [mu, hs.csInf_eq]
  exact ⟨hs.1, fun U hn hu => hs.2 ⟨U, hn, hu, rfl⟩⟩

theorem mu_le_fractionalBound (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) :
    mu A B ≤ fractionalBound A B := by
  obtain ⟨w, hw, hwc⟩ := (fracLog_min (logRate_nonneg ha hb)).1
  obtain ⟨T, hn, hs, h⟩ := conjecture_3_8 (B := B) ha (J := univ)
    (block := id) (w := w) (fun I _ => hw.2.1 I) hw.2.2
  rw [fractionalBound, ← hwc, exp_cost ha hb]
  exact ((mu_min ha B).2 T hn hs).trans h

end
end MMT
