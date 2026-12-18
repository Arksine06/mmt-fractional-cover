import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Fractional covers, grouped complete layers and the four-summand cost table. -/
namespace MMT
open Finset
open scoped Pointwise
noncomputable section

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]

def rate (A : Finset G) (B : ι → Finset G) (I : Finset ι) : ℝ :=
  ((A + ∑ i ∈ I, B i).card : ℝ) / A.card

def mu (A : Finset G) (B : ι → Finset G) : ℝ :=
  sInf {x : ℝ | ∃ T : Finset G, T.Nonempty ∧ T ⊆ A ∧ rate T B univ = x}

def IsCover (w : Finset ι → ℝ) : Prop :=
  w ∅ = 0 ∧ (∀ I, 0 ≤ w I) ∧ ∀ i, 1 ≤ ∑ I : Finset ι with i ∈ I, w I

def cost (c w : Finset ι → ℝ) : ℝ := ∑ I, w I * c I

def IsGrouping (P : Finset (Finset ι)) : Prop :=
  (∀ S ∈ P, S.Nonempty) ∧ ∀ i : ι, (P.filter (fun S => i ∈ S)).card = 1

def layerCost (c : Finset ι → ℝ) (P : Finset (Finset ι)) (l : ℕ) : ℝ :=
  (∑ J ∈ P.powersetCard l, c (J.biUnion id)) / ((P.card - 1).choose (l - 1) : ℝ)

def table (I : Finset (Fin 4)) : ℝ :=
  let t : ℝ := 625 / 63
  if I.card = 0 then 1
  else if I.card = 1 then (if 0 ∈ I then 325 / 63 else 1625 / 189)
  else if I.card = 2 then (if 0 ∈ I then t else 3 * t)
  else if I.card = 3 then 5 * t else 15 * t

def logTable (I : Finset (Fin 4)) : ℝ := Real.log (table I)

end
end MMT
