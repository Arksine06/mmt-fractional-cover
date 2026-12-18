import MMT.Agree

/-! Entropy maximization on finite sets of paths, with no positivity assumption
on the individual probabilities. A cut admits a unique splice of compatible halves. -/

namespace MMT
open Finset
open scoped Classical
noncomputable section

variable {Ω α β γ δ ε : Type*} [Fintype Ω] {p q : Ω → ℝ}

def Determines (a : Ω → α) (b : Ω → β) : Prop :=
  ∀ i j, a i = a j → b i = b j

theorem Agree.coarsen {a : Ω → α} {b : Ω → β} (h : Agree p q a)
    (hab : Determines a b) : Agree p q b :=
  fun u hu => h u (fun i j e => hu i j (hab i j e))

theorem Agree.ent_eq {a : Ω → α} (h : Agree p q a) : ent p a = ent q a := by
  have eq : ∀ i, mass p a i = mass q a i := by
    intro i
    simpa [mass] using h (fun j => if a j = a i then 1 else 0)
      (fun j k he => by simp [he])
  unfold ent
  simp_rw [eq]
  exact congrArg Neg.neg (h _ (fun i j he => by simp [mass, he]))

theorem ent_congr (p : Ω → ℝ) {a : Ω → α} {b : Ω → β}
    (h : ∀ i j, a i = a j ↔ b i = b j) : ent p a = ent p b := by
  unfold ent mass
  simp_rw [h]

theorem agree_of_mass {a : Ω → α} (h : ∀ i, mass p a i = mass q a i) :
    Agree p q a := by
  intro u hu
  have maps : ∀ i ∈ (univ : Finset Ω), a i ∈ univ.image a :=
    fun i hi => mem_image_of_mem a hi
  rw [← sum_fiberwise_of_maps_to maps, ← sum_fiberwise_of_maps_to maps (fun i => q i * u i)]
  apply sum_congr rfl
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  have aux (r : Ω → ℝ) :
      (∑ j : Ω with a j = a i, r j * u j) = mass r a i * u i := by
    rw [mass, ← sum_filter, sum_mul]
    exact sum_congr rfl (fun j hj => by rw [hu j i (mem_filter.mp hj).2])
  rw [aux p, aux q, h i]

structure Splice (a : Ω → α) (b : Ω → β) (z : Ω → γ) : Prop where
  left : Determines a z
  right : Determines b z
  join : ∀ i j, z i = z j → ∃! k, a k = a i ∧ b k = b j

omit [Fintype Ω] in
theorem Splice.flip {a : Ω → α} {b : Ω → β} {z : Ω → γ} (h : Splice a b z) :
    Splice b a z := by
  refine ⟨h.right,h.left,?_⟩
  intro i j e
  obtain ⟨k, hk, uniq⟩ := h.join j i e.symm
  exact ⟨k,hk.symm,fun l hl => uniq l hl.symm⟩

def mix (p : Ω → ℝ) (a : Ω → α) (b : Ω → β) (z : Ω → γ) (i : Ω) : ℝ :=
  mass p a i * mass p b i / mass p z i

theorem mix_left (hp : IsProb p) {a : Ω → α} {b : Ω → β} {z : Ω → γ}
    (h : Splice a b z) : Agree (mix p a b z) p a := by
  apply agree_of_mass
  intro i
  have fiber : (∑ j : Ω with a j = a i, mass p b j) = mass p z i := by
    unfold mass
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    by_cases he : z k = z i
    · obtain ⟨j, hj, uniq⟩ := h.join i k he.symm
      rw [sum_eq_single_of_mem j (mem_filter.mpr ⟨mem_univ _,hj.1⟩), if_pos hj.2.symm,
        if_pos he]
      intro l hl ne
      exact if_neg fun e => ne (uniq l ⟨(mem_filter.mp hl).2,e.symm⟩)
    · rw [if_neg he]
      apply sum_eq_zero
      intro l hl
      exact if_neg fun e => he ((h.right k l e).trans (h.left _ _ (mem_filter.mp hl).2))
  calc
    _ = ∑ j : Ω with a j = a i, (mass p a i / mass p z i) * mass p b j := by
      rw [mass, ← sum_filter]
      apply sum_congr rfl
      intro j hj
      have e := (mem_filter.mp hj).2
      have e' := h.left j i e
      unfold mix mass
      rw [e, e']
      ring
    _ = mass p a i / mass p z i * mass p z i := by rw [← mul_sum, fiber]
    _ = _ := by
      by_cases hm : mass p z i = 0
      · have hz : mass p a i = 0 := by
          apply le_antisymm
          · rw [← hm]
            apply sum_le_sum
            intro j _
            by_cases ha : a j = a i
            · simp [ha, h.left j i ha]
            · simp only [if_neg ha]
              split
              · exact hp.1 j
              · exact le_rfl
          · apply sum_nonneg
            intro j _
            split
            · exact hp.1 j
            · exact le_rfl
        rw [hz, zero_div, zero_mul]
      · exact div_mul_cancel₀ _ hm

private theorem mass_nn (hp : IsProb p) (a : Ω → α) (i : Ω) :
    0 ≤ mass p a i := by
  apply sum_nonneg
  intro j _
  split
  · exact hp.1 j
  · exact le_rfl

/-- Maximizing the full path entropy once makes every admissible cut tight. -/
theorem splice_bound (hp : IsProb p) {x : Ω → δ} {y : Ω → ε}
    (opt : ∀ r, IsProb r → Agree r p x → Agree r p y → ent r id ≤ ent p id)
    {a : Ω → α} {b : Ω → β} {z : Ω → γ} (h : Splice a b z)
    (ax : Determines a x) (by' : Determines b y) :
    ent p a + ent p b - ent p z ≤ ent p id := by
  let r := mix p a b z
  have ha : Agree r p a := mix_left hp h
  have hb : Agree r p b := by
    have he : r = mix p b a z := by funext i; simp only [r, mix, mul_comm]
    rw [he]
    exact mix_left hp h.flip
  have hr : IsProb r := by
    refine ⟨fun i => div_nonneg (mul_nonneg (mass_nn hp a i) (mass_nn hp b i))
      (mass_nn hp z i), ?_⟩
    simpa only [mul_one, hp.2] using ha (fun _ => 1) (by intros; rfl)
  have hl (g : Ω → α) (hg : Agree r p g) :
      (∑ i, r i * Real.log (mass p g i)) = -ent p g := by
    rw [hg (fun i => Real.log (mass p g i)) (fun i j he => by simp [mass,he])]
    simp [ent]
  have hb' := hb (fun i => Real.log (mass p b i)) (fun i j he => by simp [mass,he])
  have hz' := (ha.coarsen h.left) (fun i => Real.log (mass p z i))
    (fun i j he => by simp [mass,he])
  have hu : ent r id = ent p a + ent p b - ent p z := by
    have term (i : Ω) : r i * Real.log (mass r id i) =
        r i * Real.log (mass p a i) + r i * Real.log (mass p b i) -
        r i * Real.log (mass p z i) := by
      by_cases hi : r i = 0
      · simp [hi]
      have na : mass p a i ≠ 0 := fun e => hi (by simp [r,mix,e])
      have nb : mass p b i ≠ 0 := fun e => hi (by simp [r,mix,e])
      have nz : mass p z i ≠ 0 := fun e => hi (by simp [r,mix,e])
      have hid : mass r id i = r i := by simp [mass]
      rw [hid, show Real.log (r i) = _ from Real.log_div (mul_ne_zero na nb) nz,
          Real.log_mul na nb]
      ring
    unfold ent
    simp_rw [term]
    rw [sum_sub_distrib,sum_add_distrib, hl a ha,hb',hz']
    unfold ent
    ring
  exact hu ▸ opt r hr (ha.coarsen ax) (hb.coarsen by')

end
end MMT
