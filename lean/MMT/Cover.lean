import MMT.Greedy
import MMT.Entropy
import MMT.Gluing

/-! A common entropy maximizer gives submodularity for all cuts.
The positive part of a greedy minorant handles excess coverage. -/
namespace MMT
open Finset MMT.Greedy
open scoped Classical
noncomputable section

variable {Ω ι G κ : Type*} [Fintype Ω] [DecidableEq ι]

/-- This version requires monotonicity only for the *upper bound*. -/
theorem majorized_cover {S : Finset ι} {F U : Finset ι → ℝ}
    (h : SubmodularOn S F) (zero : F ∅ = 0)
    (major : ∀ I ⊆ S, F I ≤ U I)
    (mono : ∀ I J : Finset ι, I ⊆ J → J ⊆ S → U I ≤ U J)
    {J : Finset κ} {block : κ → Finset ι} {w : κ → ℝ}
    (hs : ∀ j ∈ J, block j ⊆ S) (hw : ∀ j ∈ J, 0 ≤ w j)
    (hc : ∀ i ∈ S, 1 ≤ ∑ j ∈ J with i ∈ block j, w j) :
    F S ≤ ∑ j ∈ J, w j * U (block j) := by
  obtain ⟨c, ce, low⟩ := tight_minorant h.diminishing zero
  let d (i : ι) := if 0 ≤ c i then c i else 0
  have dn (i : ι) : 0 ≤ d i := by unfold d; split <;> simp_all only [le_refl]
  have dom (I : Finset ι) (hi : I ⊆ S) : ∑ i ∈ I, d i ≤ U I := by
    have ss := filter_subset (fun i => 0 ≤ c i) I
    simpa only [sum_filter, d] using
      (low _ (Subset.trans ss hi)).trans
        ((major _ (Subset.trans ss hi)).trans (mono _ _ ss hi))
  calc
    _ = ∑ i ∈ S, c i := ce.symm
    _ ≤ ∑ i ∈ S, d i := by
      refine sum_le_sum fun i _ => ?_
      unfold d
      split
      · exact le_rfl
      · exact le_of_not_ge (by assumption)
    _ ≤ ∑ i ∈ S, (∑ j ∈ J with i ∈ block j, w j) * d i :=
      sum_le_sum fun i hi => le_mul_of_one_le_left (dn i) (hc i hi)
    _ = ∑ j ∈ J, w j * (∑ i ∈ block j, d i) := (sum_by_coordinate hs d).symm
    _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (dom _ (hs j hj)) (hw j hj)

variable [Zero G]

def obs (x : Ω → G) (u : Ω → ι → G) (I : Finset ι) (v : Ω) : G × (ι → G) :=
  (x v, fun i => if i ∈ I then u v i else 0)

omit [Fintype Ω] in
theorem obs_eq {x : Ω → G} {u : Ω → ι → G} {I : Finset ι} {v w : Ω} :
    obs x u I v = obs x u I w ↔ x v = x w ∧ ∀ i ∈ I, u v i = u w i := by
  simp only [obs, Prod.mk.injEq, funext_iff]
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h i => ?_⟩
  · simpa only [if_pos hi] using h i
  · by_cases hi : i ∈ I
    · simp [hi,h i hi]
    · simp [hi]

theorem obs_sub {p : Ω → ℝ} (hp : IsProb p) (x : Ω → G) (u : Ω → ι → G)
    (I J : Finset ι) :
    ent p (obs x u (I ∪ J)) + ent p (obs x u (I ∩ J)) ≤
      ent p (obs x u I) + ent p (obs x u J) := by
  have refines {A B : Finset ι} (hs : A ⊆ B) :
      Determines (obs x u B) (obs x u A) := by
    intro v w eq
    obtain ⟨h₁,h₂⟩ := obs_eq.mp eq
    exact obs_eq.mpr ⟨h₁, fun i hi => h₂ i (hs hi)⟩
  have eq : ent p (obs x u (I ∪ J)) =
      ent p (fun v => (obs x u I v, obs x u J v)) := by
    apply ent_congr
    intro v w
    constructor
    · intro h
      exact Prod.ext (refines subset_union_left _ _ h) (refines subset_union_right _ _ h)
    intro h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    refine obs_eq.mpr ⟨(obs_eq.mp h₁).1, fun i hi => ?_⟩
    exact (mem_union.mp hi).elim ((obs_eq.mp h₁).2 i) ((obs_eq.mp h₂).2 i)
  rw [eq]
  exact ssa hp _ _ _ (refines inter_subset_left) (refines inter_subset_right)

variable [Fintype ι]
theorem cut_sub {p : Ω → ℝ} (hp : IsProb p) {x y : Ω → G}
    (opt : ∀ r, IsProb r → Agree r p x → Agree r p y → ent r id ≤ ent p id)
    {u : Ω → ι → G} {z : Finset ι → Ω → G}
    (spl : ∀ I, Splice (obs x u I) (obs y u (univ \ I)) (z I)) :
    SubmodularOn univ (fun I => ent p (z I) - ent p x) := by
  have formula (I : Finset ι) : ent p (z I) =
      ent p (obs x u I) + ent p (obs y u (univ \ I)) - ent p id := by
    let a := obs x u I
    let b := obs y u (univ \ I)
    have hm := splice_bound hp opt (spl I)
      (fun _ _ e => (obs_eq.mp e).1) (fun _ _ e => (obs_eq.mp e).1)
    have hs := ssa hp a b (z I) (spl I).left (spl I).right
    have he : ent p (fun w => (a w,b w)) = ent p id := by
      refine ent_congr p ?_
      intro v w
      constructor
      · intro he'
        obtain ⟨e₁,e₂⟩ := Prod.mk.inj he'
        obtain ⟨k, _, uniq⟩ := (spl I).join w w rfl
        exact (uniq v ⟨e₁,e₂⟩).trans (uniq w ⟨rfl,rfl⟩).symm
      · intro he'
        exact congrArg (fun v => (a v,b v)) he'
    rw [he] at hs
    unfold a b at hs
    linarith
  intro I J _ _
  have hx := obs_sub hp x u I J
  have hy := obs_sub hp y u (univ \ I) (univ \ J)
  have huv : (univ \ I) ∪ (univ \ J) = univ \ (I ∩ J) := by
    ext i
    by_cases h : i ∈ I <;> simp [h]
  have hiv : (univ \ I) ∩ (univ \ J) = univ \ (I ∪ J) := by
    ext i
    by_cases h : i ∈ I <;> simp [h]
  rw [huv,hiv] at hy
  simp only [formula]
  linarith

end
end MMT
