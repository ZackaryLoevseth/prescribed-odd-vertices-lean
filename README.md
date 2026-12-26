# Lean proof: spanning trees with prescribed odd vertices under an Ore condition

Lean 4 with Mathlib (both v4.37.0-rc1). No `sorry`, no extra hypothesis. The only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

Let G be a finite simple graph on n vertices in which any two different nonadjacent vertices have degree sum at least n + 1. For every nonempty set S of even size, G has a spanning tree with degree 1 or 3 at every vertex of S and degree 2 at every other vertex. This answers Question 4.2 of T. Wang and B. Wu, [arXiv:2612.41223](https://arxiv.org/abs/2612.41223). The first public proof of the theorem that we know of is in [ishanpakuwal/open-math-proofs](https://github.com/ishanpakuwal/open-math-proofs/tree/main/ore-subcubic-trees) (26 December 2026). The proof here was found without knowledge of that one and follows the plan of Wang and Wu.

Read `Challenge.lean` first. It holds the final statement, adds no definition and imports only Mathlib, so all notions are Mathlib's own (`SimpleGraph`, `IsTree`, `degree`):

```lean
theorem spanning_tree_prescribed_odd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hO : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y)
    (S : Finset V) (hne : S.Nonempty) (hS : Even S.card) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj), T ≤ G ∧ T.IsTree ∧
      (∀ v ∈ S, T.degree v = 1 ∨ T.degree v = 3) ∧ ∀ v ∉ S, T.degree v = 2
```

`Solution.lean` proves the same statement from the library `OreTree`, where the theorem is `OreTree.exists_spanning_tree` in `OreTree/Main.lean`. `formalization.yaml` describes the project for the [Palomar](https://palomar-registry.org/) registry.

## What is not covered

That n + 1 cannot be replaced by n. This is shown by examples outside Lean.

## Where the proof is

| File | Content |
|---|---|
| `Rooted`, `Moves`, `Tree` | Trees as parent functions with a root, and the insertion of a vertex (section 1) |
| `Paths` | Minimal path covers and the bound on their ends (section 2) |
| `Fill`, `Assembly`, `Small`, `Three` | Joining the paths: merging three components, then one, two or three components (section 2) |
| `Start`, `Single` | The first state, and the case of one path (section 2) |
| `Extend`, `Complete`, `Finish` | From a tree with a chosen leaf to a spanning tree (sections 3 to 5), and back to `SimpleGraph` |
| `Main` | The theorem |

## How it was checked

- All files compiled from an empty output folder: `logs/build.log`. `OreTree/Axioms.lean` prints the statement and the axioms: `logs/axioms.txt`.
- Two more checkers that don't use Lean's kernel, nanoda and con-ron, accepted the theorem with everything it rests on: `logs/nanoda.log`, `logs/con-ron.log`.
- Controls, all refused: the axiom of choice not allowed (nanoda), and a copy with two statements swapped (both checkers). `logs/second-check.sh` repeats the nanoda runs.
- `scripts/verify-comparator.sh` compares `Solution.lean` with `Challenge.lean` by `lake comparator`, with Lean's kernel, nanoda and con-ron. `scripts/controls.py` gives it six changed statements and a false proof, which it has to refuse. GitHub runs both on every change: `logs/comparator.log`, `logs/comparator-controls.log`.

## Build

```
lake exe cache get
lake build
```

## Credit

The question is from arXiv:2612.41223. The written proof was found by OpenAI's GPT. The proof in Lean was written by Anthropic's Claude and follows it, with a cleaner two-vertex lemma suggested by Google's Gemini.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
