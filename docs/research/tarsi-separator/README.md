# A two-vertex separator reduction for unions of degenerate graphs

This note proves a separator lemma for arbitrary prescribed layer degeneracies. Applied to Tarsi’s conjecture, it implies that a smallest counterexample has at least 16 vertices and is 3-connected. It also excludes every 6-Ore graph from the class of unions of a forest and a 2-degenerate graph.

## Separator lemma

Let `G` be an edge union of graphs `L_i`, where each `L_i` is `d_i`-degenerate. Let `A` and `B` cover `V(G)`, with intersection exactly `{x,y}`, where `x` and `y` are distinct and nonadjacent. At least one of the following two graphs admits the same prescribed degeneracies:

- `G[A] + xy`, formed by adding the edge `xy`.
- `G[B]/(x=y)`, formed by identifying `x` and `y` and deleting repeated edges.

To prove this, suppose there is no layer to which we can add `xy` on `A`. Fix a layer `L` of degeneracy at most `d`. Since `L[A]+xy` is not `d`-degenerate, some nonempty induced subgraph on `S ⊆ A` has minimum degree at least `d+1`. Both endpoints belong to `S`, since otherwise `S` would already give such a subgraph in `L`. On removing `xy`, the degrees of `x` and `y` in `L[S]` are at least `d`, and every other degree stays at least `d+1`.

Suppose that identifying `y` with `x` in `L[B]` also creates a nonempty induced subgraph of minimum degree at least `d+1`. Write `T ⊆ B ∖ {y}` for its vertices, using `x` as the name of the identified vertex. Then `x ∈ T`. Moreover, `x` and `y` each have a neighbor in `T ∖ {x}` before identification. If one endpoint has no neighbor there, we can lift the entire subgraph to the other endpoint and obtain minimum degree at least `d+1` in `L`.

Now each endpoint gains at least one neighbor in passing from `S` to `S ∪ T`, since `S` and `T` intersect only in `x`. A vertex in `S ∖ {x,y}` retains its degree from `L[S]`. Each vertex in `T ∖ {x}` has at least as many neighbors in `L[S ∪ T]` as it did after identification, because `S ∪ T` includes both endpoints. This gives minimum degree at least `d+1` in `L[S ∪ T]`, a contradiction. Hence identification preserves the degeneracy in every layer. Identifying in each layer and taking the union gives `G[B]/(x=y)`. If adding the edge is possible in any layer, adding it to that layer gives `G[A]+xy`.

Neither the core argument nor the Lean statement requires the absence of edges from `A ∖ {x,y}` to `B ∖ {x,y}`. A shared neighbor of `x` and `y` on `B` is also permitted.

## Consequences for Tarsi’s conjecture

The class of edge unions of a forest and a 2-degenerate graph is closed under taking subgraphs. If a counterexample exists, choose a 6-critical subgraph of minimum order among counterexamples. Such a subgraph exists since a non-5-colorable finite graph has a subgraph minimal under edge and vertex deletion, and any proper vertex-deleted subgraph admits a proper 5-coloring that can be extended by giving the deleted vertex a sixth color. A critical graph is connected and has no cut vertex, as proper 5-colorings of the pieces can be matched at one vertex by permuting colors.

If the critical graph has a two-vertex cut, Kostochka and Yancey’s Fact 12 gives two sides with nonadjacent common vertices `x` and `y`. One side forces equality of their colors in every proper 5-coloring and the other forces inequality. In this order, restoring `xy` on the first side and identifying `x` and `y` on the second side both yield smaller non-5-colorable graphs. The separator lemma puts one of them in the same class, contradicting minimal order. Thus the minimum-order critical counterexample is 3-connected.

A separate induction on Ore composition excludes all 6-Ore graphs. The base graph `K₆` has 15 edges. A forest and a 2-degenerate graph on six vertices have at most 5 and 9 edges, respectively. At a composition step the lemma gives the decomposition to one of the two smaller graphs, namely the edge side with its edge restored or the split side with the split vertex identified. The DHGO/Ore construction used here is the one in Kostochka and Yancey, Fact 14. Klein and Schönheim’s 1995 Theorem 2 excludes the Hajós conjunction family. Their later sections give additional results for their merger operation.

For a counterexample with `n` vertices and `e` edges, the layer bounds give `e ≤ 3n−4`. The bounds follow by repeatedly deleting a vertex of degree at most one or two and summing the losses, beginning at a single vertex for the forest and at two vertices for the 2-degenerate graph. The 6-critical counterexample is non-Ore, so Kostochka and Yancey’s Theorem 6 gives `28n−10e ≤ 8`, since `max(2·6−6,6²−5·6+2)=8`. Combining gives `n ≥ 16`.

At `n=16`, necessarily `e=44`. The two layers then attain their individual maxima of 15 and 29 edges and share no edge. The forest layer is a spanning tree. These conclusions impose necessary conditions on a 16-vertex counterexample. Existence at that order remains open in this note.

## Verification and literature

- [Fixed Lean4Human target](https://github.com/lean4human/L4H-20261230-194700-829E-TarsiFiveColorUnionOfDegenerateGraphs/blob/e0ab9f57b80bbcaf5175327bb678215e3312fe6f/lean/targets/proposition/Target.lean). `TarsiTargetBridge.lean` connects its definition of `sparseOrder` and its two given layers to the separator lemma.
- `TarsiSeparator.lean` verifies `decomposesOn_separator` and the arithmetic `criticalOrderBound` with the frozen environment’s Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The chromatic and edge-count consequences above use the cited results and the written argument.
- R. Klein and J. Schönheim, “On the colorability of graphs decomposable into degenerate graphs with specified degeneracy,” *Australasian Journal of Combinatorics* 12 (1995), pp. 201–208. Tarsi’s question appears on p. 203, the Hajós example and conjunction argument on pp. 204–205, and the merger discussion on pp. 205–207. [Primary source](https://ajc.maths.uq.edu.au/pdf/12/ajc-v12-p201.pdf)
- A. V. Kostochka and M. Yancey, “A Brooks-type result for sparse critical graphs,” Theorem 6 and Facts 12 and 14, fixed arXiv version 3. [Primary source](https://arxiv.org/pdf/1408.0846v3)
- R. Klein’s 1994 paper was located by DOI. The publisher download returned HTTP 403, so the overlap check does not establish publication priority against that edition. [Bibliographic record](https://doi.org/10.1016/0012-365X(94)90025-6)

Replay the Lean files by running `sh docs/research/tarsi-separator/replay.sh /absolute/path/to/lean/environment` from this checkout. The environment needs the pinned dependencies installed. The script checks the frozen target and project configuration against their recorded SHA-256 digests, compiles from empty proof output, and prints the axioms of each declaration.

The original explanations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original Lean helpers and replay script may be used under the [repository’s Apache-2.0 license](../../../LICENSE) or under CC BY 4.0. The upstream target and dependency configuration retain their existing license. The separator argument and its Lean implementation were prepared by the Codex GPT-6 literature research agent.

The [sixteen-vertex supplement](SixteenVertices.md) gives the correction to the original contracted search. The original finite certificate excludes paths only in that contracted model. The six single extensions of H₆,₂ under Construction 58 are excluded independently by the saturated-core argument of [@loning](https://github.com/lean4human/L4H-20261230-194700-829E-TarsiFiveColorUnionOfDegenerateGraphs/issues/2#issuecomment-8238070150). Other 16-vertex critical graphs remain to be analyzed.
