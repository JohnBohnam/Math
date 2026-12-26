import WorstLists.Statement
open WorstLists

-- The counting function on small known cases: a triangle with 3 letters, one edge with two disjoint lists.
example : numColorings (⊤ : SimpleGraph (Fin 3)) (fun _ => Finset.range 3) = 6 := by decide +kernel
example : numColorings (⊤ : SimpleGraph (Fin 2)) ![{0, 1}, {2, 3}] = 4 := by decide +kernel
