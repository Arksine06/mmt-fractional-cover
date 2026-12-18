import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A dual certificate for at most three coordinates

Given proposed lower bounds on complete layers, distribute the least layer
cost among the coordinates. Every block's cost bounds the sum of its shares.
Nonnegative shares allow direct comparison even for covers with surplus.
-/

namespace MMT.Small

/-! ## The convex decompositions for exact covers from §3 -/

/-- With two coordinates, the coefficients of the full block and the
singleton partition are exactly the weights of the full block and of
either singleton. -/
theorem decompose_two {A B D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h₁ : A + D = 1) (h₂ : B + D = 1) :
    ∃ u : ℝ, 0 ≤ u ∧ 0 ≤ D ∧ D + u = 1 ∧ A = u ∧ B = u :=
  ⟨A, hA, hD, by linarith, rfl, by linarith⟩

/-- For a fractional partition with singleton weights A, B, C, pair weights
D, E, F (in the order 01, 02, 12) and full weight G, the mixture consists of
the full partition G, the singleton partition u, the three pair partitions
d, e, f and the triangle t. Keeping G in the formulas avoids rescaling when
G equals one. -/
theorem decompose_three {A B C D E F G : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h₁ : A + D + E + G = 1) (h₂ : B + D + F + G = 1)
    (h₃ : C + E + F + G = 1) :
    ∃ u d e f t : ℝ, 0 ≤ G ∧ 0 ≤ u ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ t ∧
      G + u + d + e + f + t = 1 ∧ A = u + f ∧ B = u + e ∧ C = u + d ∧
      D = d + t / 2 ∧ E = e + t / 2 ∧ F = f + t / 2 := by
  let q := max 0 (D + E + F + G - 1)
  have hq : 0 ≤ q := le_max_left _ _
  have hs : D + E + F + G - 1 ≤ q := le_max_right _ _
  have qD : q ≤ D := max_le hD (by linarith)
  have qE : q ≤ E := max_le hE (by linarith)
  have qF : q ≤ F := max_le hF (by linarith)
  refine ⟨1-G-D-E-F+q, D-q, E-q, F-q, 2*q, hG, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## Direct lower bounds for arbitrary covers -/

private lemma fit_three {u v t a b c m : ℝ}
    (ha : u ≤ a) (hb : v ≤ b) (hc : t ≤ c)
    (hl : u + v + t ≤ m) (hu : m ≤ a + b + c) :
    ∃ x y z : ℝ, u ≤ x ∧ x ≤ a ∧ v ≤ y ∧ y ≤ b ∧ t ≤ z ∧ z ≤ c ∧
      x + y + z = m := by
  let x := min a (m-v-t)
  have x₁ : u ≤ x := le_min ha (by linarith)
  have x₂ : x ≤ a := min_le_left _ _
  have x₃ : x ≤ m-v-t := min_le_right _ _
  have x₄ : m-b-c ≤ x := le_min (by linarith) (by linarith)
  let y := min b (m-x-t)
  have y₁ : v ≤ y := le_min hb (by linarith)
  have y₂ : y ≤ b := min_le_left _ _
  have y₃ : y ≤ m-x-t := min_le_right _ _
  have y₄ : m-x-c ≤ y := le_min (by linarith) (by linarith)
  exact ⟨x, y, m-x-y, x₁, x₂, y₁, y₂, by linarith, by linarith, by linarith⟩

/-- The complete-layer choices comprise the full block, the singletons,
each pair together with its complement, and the triangle. -/
theorem lower_three {a b c d e f g A B C D E F G r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (had : a ≤ d) (hae : a ≤ e) (hbd : b ≤ d) (hbf : b ≤ f)
    (hg : 0 ≤ g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h₁ : 1 ≤ A + D + E + G) (h₂ : 1 ≤ B + D + F + G)
    (h₃ : 1 ≤ C + E + F + G)
    (hr : r = A*a + B*b + C*c + D*d + E*e + F*f + G*g) :
    min g (min (a+b+c) (min (a+f) (min (b+e) (min (c+d) ((d+e+f)/2))))) ≤ r := by
  let m := min g (min (a+b+c) (min (a+f) (min (b+e) (min (c+d) ((d+e+f)/2)))))
  have hm : 0 ≤ m := by
    unfold m
    simp only [le_min_iff]
    exact ⟨hg, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hbds : m ≤ min g (min (a+b+c) (min (a+f) (min (b+e) (min (c+d) ((d+e+f)/2))))) := le_rfl
  simp only [le_min_iff] at hbds
  obtain ⟨mg, mabc, maf, mbe, mcd, mdef⟩ := hbds
  have low : max 0 (m-f) + max 0 (m-e) + max 0 (m-d) ≤ m := by
    simp only [max_def]
    split_ifs <;> linarith
  obtain ⟨x, y, z, hx, xa, hy, yb, hz, zc, eq⟩ :=
    fit_three (max_le ha (by linarith)) (max_le hb (by linarith))
      (max_le hc (by linarith)) low mabc
  have ⟨nx, lx⟩ := max_le_iff.mp hx
  have ⟨ny, ly⟩ := max_le_iff.mp hy
  have ⟨nz, lz⟩ := max_le_iff.mp hz
  have xd : x+y ≤ d := by linarith
  have xe : x+z ≤ e := by linarith
  have yf : y+z ≤ f := by linarith
  change m ≤ r
  linarith only [eq, hr, mul_le_mul_of_nonneg_left xa hA, mul_le_mul_of_nonneg_left yb hB,
    mul_le_mul_of_nonneg_left zc hC, mul_le_mul_of_nonneg_left xd hD,
    mul_le_mul_of_nonneg_left xe hE, mul_le_mul_of_nonneg_left yf hF,
    mul_le_mul_of_nonneg_left ((le_of_eq eq).trans mg) hG,
    mul_le_mul_of_nonneg_right h₁ nx, mul_le_mul_of_nonneg_right h₂ ny,
    mul_le_mul_of_nonneg_right h₃ nz]

/-- With two coordinates either keeping them together or splitting them
costs at most the proposed fractional cover. -/
theorem lower_two {a b d A B D r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h₁ : 1 ≤ A+D) (h₂ : 1 ≤ B+D)
    (hr : r = A*a + B*b + D*d) : min d (a+b) ≤ r := by
  let m := min d (a+b)
  let x := min a m
  have hm : 0 ≤ m := le_min hd (add_nonneg ha hb)
  have nx : 0 ≤ x := le_min ha hm
  have xa : x ≤ a := min_le_left _ _
  have xm : x ≤ m := min_le_right _ _
  have md : m ≤ d := min_le_left _ _
  have mab : m ≤ a+b := min_le_right _ _
  have xb : m-b ≤ x := le_min (by linarith) (by linarith)
  have yb : m-x ≤ b := by linarith
  change m ≤ r
  linarith only [hr, mul_le_mul_of_nonneg_left xa hA,
    mul_le_mul_of_nonneg_left yb hB, mul_le_mul_of_nonneg_left md hD,
    mul_le_mul_of_nonneg_right h₁ nx, mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr xm)]

end MMT.Small
