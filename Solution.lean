module

public import OreTree

/-! The proof of the statement in `Challenge.lean`. The statement is the same, the proof comes from the library `OreTree`. -/

@[expose] public section

namespace OreTree

/-- **Main theorem.** `T ≤ G` says that `T` is a subgraph of `G` on the same vertex set, so `T.IsTree` makes it a spanning tree.
The second component of the existential says only that adjacency in `T` can be decided. Lean gets the degrees in `T` from it. -/
theorem spanning_tree_prescribed_odd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hO : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y)
    (S : Finset V) (hne : S.Nonempty) (hS : Even S.card) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj), T ≤ G ∧ T.IsTree ∧
      (∀ v ∈ S, T.degree v = 1 ∨ T.degree v = 3) ∧ ∀ v ∉ S, T.degree v = 2 := by
  obtain ⟨T, i, h1, h2, h3⟩ := exists_spanning_tree G hO S hne hS
  exact ⟨T, i, h1, h2, fun v hv => by simpa [hv] using h3 v, fun v hv => by simpa [hv] using h3 v⟩

end OreTree
