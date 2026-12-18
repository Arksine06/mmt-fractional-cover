import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MMT

open Finset
open scoped Classical
noncomputable section
variable {Ω α : Type*} [Fintype Ω]

def IsProb (p : Ω → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def mass (p : Ω → ℝ) (f : Ω → α) (i : Ω) : ℝ :=
  ∑ j : Ω, if f j = f i then p j else 0

def ent (p : Ω → ℝ) (f : Ω → α) : ℝ :=
  -∑ i, p i * Real.log (mass p f i)

end
end MMT
