import Mathlib

/-! The statement to prove. This file is fixed: do not edit it. -/

namespace WorstLists

/-- Number of proper colourings of `G` in which every vertex `v` gets a letter from `L v`. -/
def numColorings {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) : ℕ :=
  ((Fintype.piFinset L).filter fun w => ∀ u v, G.Adj u v → w u ≠ w v).card

/-- Equal lists are the worst when the list size is at least 7 times the maximum degree. -/
def EqualListsWorst : Prop :=
  ∀ (V α : Type) [Fintype V] [DecidableEq V] [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D q : ℕ) (L : V → Finset α), (∀ v, G.degree v ≤ D) → 7 * D ≤ q → (∀ v, (L v).card = q) →
      numColorings G (fun _ => Finset.range q) ≤ numColorings G L

end WorstLists
