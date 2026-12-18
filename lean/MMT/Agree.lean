import MMT.Basic

namespace MMT

/-- Two mass functions agree on all observables determined by a label. -/
def Agree {Ω α : Type*} [Fintype Ω] (p q : Ω → ℝ) (a : Ω → α) : Prop :=
  ∀ u : Ω → ℝ, (∀ i j, a i = a j → u i = u j) →
    (∑ i, p i * u i) = ∑ i, q i * u i

end MMT
