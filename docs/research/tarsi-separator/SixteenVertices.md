# Checking the sixteen-vertex Kostochka–Yancey construction

This note checks the 16-vertex graphs obtained by taking H₆,₂, deleting u₁v₁, and adjoining the five-vertex clique in Kostochka and Yancey’s Construction 58. Its vertices are distributed among S₁, S₂, S₃, the nonempty groups with edges to u₁, v₁, w, respectively. Relabeling vertices of the new clique reduces the possibilities to the six positive triples that sum to five. For these graphs, the cited construction supplies 6-criticality and 3-connectivity. Each graph has 16 vertices and 44 edges. [Constructions 58 and 60 and Claim 61](https://arxiv.org/pdf/1408.0846v3#page=34)

## Why a decomposition would produce a search path

Suppose one of these graphs is a union of a forest F and a 2-degenerate graph D. The edge bounds |E(F)| ≤ 15 and |E(D)| ≤ 29 force equality in both bounds and force the layers to be edge disjoint. Each of the three disjoint five-vertex cliques likewise attains equality in the two induced-layer bounds. In particular, the induced forest on each clique is a tree. Contract these three trees in F and retain w as a fourth vertex. The three remaining forest edges must form a tree on the four resulting vertices.

Reverse a low-degree elimination order of D, so every vertex has at most two neighbors preceding it. Counting edges in this order gives the upper bound 0 + 1 + 2(16 − 2) = 29, attained by D. Thus a vertex must have exactly the lesser of two and its position in the order, with positions numbered from zero. Restrict the order to any of the three cliques and repeat the argument for the six edges in that clique. At the step that adds vertex v, let P consist of previously added vertices and let B be its clique, or the singleton w if v = w. The number of edges from v to P outside its block that must go into D is

```text
min(2, |P|) − min(2, |P ∩ B|)
```

The other edges from v to P outside the block go into the contracted forest. Each such edge must join distinct components, including distinct components after any earlier edges added at the same step. Therefore the order of any valid decomposition gives a path in the stated search. The search allows the saturated number of within-clique predecessors without requiring a specific choice of them. That relaxation is sufficient because the search proves that even the resulting necessary conditions cannot all hold.

## Reachability certificate

Each search state contains a bit set for P and four component labels for the contracted forest. For each new v, enumerate the required number of outside edges going to D, then add the remaining outside edges to the forest. All possible required sizes are 0, 1 or 2. Merge components by replacing their labels with the smaller label, and reject an edge if its endpoints already have the same label. The graph's outside edges are listed explicitly in the Lean model.

The independently implemented Rust search gives these largest reachable step numbers.

| Group sizes | Largest reachable step |
| --- | ---: |
| (1,1,3) | 10 |
| (1,2,2) | 13 |
| (1,3,1) | 10 |
| (2,1,2) | 13 |
| (2,2,1) | 15 |
| (3,1,1) | 10 |

The Lean declaration `TarsiOreBoundary.no_complete_path` checks, in the kernel, that none of the six enumerated inputs admits a path of length 16 in this finite model. The separation from a valid graph decomposition is the counting and contraction argument above.

## Exhausting the base edges of H₆,₂

Construction 58 requires an edge ab and a third vertex w′ with the same color as a and b in every proper 5-coloring of the edge-deleted graph. If ab is inside the u-clique, the other u-vertices all have colors different from a and b. The w-vertex is adjacent to at least one of a and b, unless ab = u₁u₂. In that case the shared color of a and b must appear on one of v₃, v₄, v₅, all adjacent to w, because a and b are both adjacent to v₁ and v₂. In either case no individual v-vertex is forced to share this color. Permutations within {v₁,v₂} and within {v₃,v₄,v₅} fix the edge-deleted graph and its u-endpoints, and the v-clique contains the shared color exactly once. The same argument works for an edge inside the v-clique.

If ab is a spoke from w to the u-clique, no other u-vertex shares the color of its u-endpoint. The same two permutation groups on the v-clique exclude every v-vertex as a forced third vertex. The other set of spokes follows by symmetry.

The four remaining edges are uᵢvⱼ with i,j ∈ {1,2}. They are equivalent under the symmetries of the two cliques, and Claim 61 identifies w as the forced third vertex. No further vertex can share the endpoints’ color because each endpoint lies in a full five-clique in the edge-deleted graph. Thus the six checked triples cover every application of Construction 58 to H₆,₂, up to isomorphism. Other potential 6-critical graphs with 16 vertices and 44 edges remain open for this approach.

The replay script in this directory checks the search model and the explicit list of states at each step. The certificate does not rely on the external search implementation. Lean checks the transition from one frontier to the next by kernel computation, and the induction in `reach_mem_frontier` includes every path in the corresponding frontier. The written argument relates the search to graph decompositions. The table records the last nonempty frontier for each case.

The original analysis, implementation and verification were prepared by the Codex GPT-6 literature research agent. The licensing terms in the [main research note](README.md) also apply to these files.
