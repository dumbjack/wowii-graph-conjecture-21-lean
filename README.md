# Written on the Wall II — Conjecture 21 Disproof in Lean 4

Formalization of the disproof of **Written on the Wall II, Conjecture 21** (`WrittenOnTheWallII.GraphConjecture21.conjecture21`) from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture21.lean) in Lean 4 (`v4.36.0`).

## Statement

WOWII Conjecture 21 claimed that for every finite connected simple graph $G$,

$$b(G) \ge \left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$

where $b(G)$ is the order of a largest induced bipartite subgraph, $B$ is the periphery (vertices of maximum eccentricity), and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average positive distance over ordered pairs in $B \times V$.

The theorem `WrittenOnTheWallII.GraphConjecture21.conjecture21` proves the negation of this claim.

## Counterexample & Proof Overview

Take the $10$-vertex graph on `Fin 10` with the $13$ edges `0-4, 0-7, 0-9, 1-5, 1-8, 2-6, 2-8, 3-7, 4-7, 4-9, 5-8, 6-9, 7-9`:

- **Exact distance matrix**: Certified via $1$-Lipschitzness along edges and geodesic step existence, yielding connectivity, $\mathrm{diam}(G) = 6$, and the periphery $B = \{1, 3, 5\}$.
- **Average periphery distance**: Over the $27$ positive-distance pairs in $B \times V$, the distances sum to $95$, giving $2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) = 190/27 > 7$ and $\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \rceil \ge 8$.
- **Largest induced bipartite subgraph**: The vertex set partitions into a $K_4$ clique $\{0, 4, 7, 9\}$, a disjoint $K_3$ clique $\{1, 5, 8\}$, and $3$ remaining vertices $\{2, 3, 6\}$. Any $2$-colorable induced subgraph contains at most $2$ vertices from each clique, so $b(G) \le 2 + 2 + 3 = 7 < 8$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build` compiles `Solution` with 0 errors, 0 warnings, and 0 `sorry`
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound` only
- **Statement fidelity**: `set_option pp.all true` output for `SimpleGraph.maxEccentricityVertices`, `SimpleGraph.largestInducedBipartiteSubgraphSize`, and `WrittenOnTheWallII.GraphConjecture21.conjecture21` matches `Challenge.lean` identically

## References

- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc*, Conjecture 21: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
- `google-deepmind/formal-conjectures`: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture21.lean

## Contributions and license

- Project lead: 洪浩淼 (Hong Haomiao)
- License: Apache-2.0

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
