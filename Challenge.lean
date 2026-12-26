module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Group.Even

/-!
# Spanning trees with prescribed odd vertices under an Ore condition

The statement of the theorem. `Solution.lean` proves it. All notions are Mathlib's own: `SimpleGraph`, `SimpleGraph.IsTree` and
`SimpleGraph.degree`. No definition is added.

**What is proved.** Let `G` be a finite simple graph on `n` vertices in which any two different nonadjacent vertices have degree sum
at least `n + 1`. For every nonempty set `S` of vertices of even size, `G` has a spanning tree in which every vertex of `S` has
degree 1 or 3 and every other vertex has degree 2.

This answers Question 4.2 of T. Wang and B. Wu, arXiv:2612.41223. The first public proof known to us is in
https://github.com/ishanpakuwal/open-math-proofs, folder `ore-subcubic-trees` (26 December 2026). The proof here was found
without knowledge of that one and follows the plan of Wang and Wu.

**Not stated here.** That `n + 1` cannot be replaced by `n`.
-/

@[expose] public section

namespace OreTree

/-- **Main theorem.** `T ≤ G` says that `T` is a subgraph of `G` on the same vertex set, so `T.IsTree` makes it a spanning tree.
The second component of the existential says only that adjacency in `T` can be decided. Lean gets the degrees in `T` from it. -/
theorem spanning_tree_prescribed_odd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hO : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y)
    (S : Finset V) (hne : S.Nonempty) (hS : Even S.card) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj), T ≤ G ∧ T.IsTree ∧
      (∀ v ∈ S, T.degree v = 1 ∨ T.degree v = 3) ∧ ∀ v ∉ S, T.degree v = 2 := by
  sorry

end OreTree
