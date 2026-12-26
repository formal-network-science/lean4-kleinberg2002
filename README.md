# Kleinberg 2002 (an impossibility theorem for clustering), in Lean

[![CI](https://github.com/formal-network-science/lean4-kleinberg2002/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-kleinberg2002/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Jon Kleinberg (2002), "An Impossibility Theorem for Clustering", Advances in
Neural Information Processing Systems 15, 463-470,
<https://proceedings.neurips.cc/paper_files/paper/2002/hash/43e4e6a6f341e00671e123714de019a8-Abstract.html>.
It belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

A clustering function takes the distances between `n` points and returns a partition of the points. The
paper asks for three properties: the result does not depend on the unit of length (Scale-Invariance),
every partition is a possible result (Richness), and the result does not change when distances shrink
within its clusters and grow between them (Consistency). For at least two points, no
clustering function has all three. For at least three points, single-linkage has any two, with a suitable
stopping condition.

Every mathematical claim of the paper is stated and proved. Theorems 2.1, 2.2, 3.1 and 4.1 hold as printed.
Theorem 3.2 needs a nonempty antichain, and two remarks are false in some case and are proved with the
condition that they need.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 2: the impossibility theorem, single-linkage with three stopping conditions | proved; for metrics, Theorem 2.2 (b) needs `α (n - 1) ≥ 1` (E1) |
| Section 3: the ranges are the antichains of partitions | proved, for nonempty antichains (E3); also for metrics; for Euclidean distances, that the range is an antichain |
| Section 4: k-means, k-median and other centroid-based functions are not consistent | proved, with the exact number of points from which it holds |
| Section 5: relaxations of the properties | proved; the last claim needs `n ≥ 3` (E6) |

## Main results

The theorems marked with a star are in the Challenge,
[`palomar/Kleinberg2002/Challenge.lean`](palomar/Kleinberg2002/Challenge.lean), with their definitions,
among them [`DistanceFunction`](palomar/Kleinberg2002/Challenge.lean#L67), [`IsTransformation`](palomar/Kleinberg2002/Challenge.lean#L101), [`singleLinkage`](palomar/Kleinberg2002/Challenge.lean#L150) and [`IsCentroidClustering`](palomar/Kleinberg2002/Challenge.lean#L192).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 2.1 * | [`theorem2_1`](Kleinberg2002/Antichains/Theorem21.lean#L26) | for `n ≥ 2`, no clustering function has Scale-Invariance, Richness and Consistency |
| Theorem 2.2 * | [`theorem2_2a`](Kleinberg2002/Impossibility/KCluster.lean#L90), [`theorem2_2b`](Kleinberg2002/Impossibility/ScaleStop.lean#L97), [`theorem2_2c`](Kleinberg2002/Impossibility/DistanceStop.lean#L31) | single-linkage has any two of them, with the `k`-cluster, the scale-`α` (`0 < α < 1`, `n ≥ 3`) or the distance-`r` (`r > 0`) stopping condition |
| Section 2, metrics * | [`theorem2_2b_metric`](Kleinberg2002/Impossibility/ScaleStop.lean#L118) | for `0 < α < 1`, on the metrics, the scale-`α` condition gives every partition exactly when `α (n - 1) ≥ 1` |
| Theorem 3.1 * | [`theorem3_1`](Kleinberg2002/Antichains/Theorem31.lean#L126), [`theorem3_1_metric`](Kleinberg2002/Antichains/Theorem31.lean#L133), [`theorem3_1_euclidean`](Kleinberg2002/Antichains/Theorem31.lean#L254) | with Scale-Invariance and Consistency, no possible result is a refinement of another; also for functions defined on the metrics, or on the distances of points in a Euclidean space |
| Theorems 3.1 and 3.2 * | [`theorem3_2`](Kleinberg2002/Antichains/Theorem32.lean#L20), [`range_characterization`](Kleinberg2002/Antichains/Theorem32.lean#L36) | the sets of possible results of such functions are the nonempty antichains of partitions |
| Theorem 4.1 * | [`theorem4_1`](Kleinberg2002/CentroidBased/Theorem41.lean#L401) | for `k ≥ 2` centroids, `n` large enough in terms of `k`, and any continuous, nondecreasing and unbounded `g`, the clustering that minimizes the sum of `g(distance to the closest centroid)` is not consistent, however ties are broken |
| Theorem 4.1, exact bound | [`exists_consistent_iff`](Kleinberg2002/CentroidBased/Threshold.lean#L233) | "large enough" is `n ≥ k + 3`: for `k ≤ n ≤ k + 2` some such function is consistent |
| Section 5 * | [`refinementConsistent_impossibility`](Kleinberg2002/Relaxing/RefinementConsistency.lean#L71) | for `n ≥ 2`, the impossibility remains when the result may become a refinement (Refinement-Consistency) |
| Section 5 * | [`minScale_nearRich`](Kleinberg2002/Relaxing/NearRichness.lean#L107) | a single-linkage with Scale-Invariance and Refinement-Consistency that gives every partition but the one into single points |
| Section 5 * | [`exists_weaklyConsistent`](Kleinberg2002/Relaxing/WeakConsistency.lean#L96) | for `n ≥ 3`, the three properties are compatible when the result may become a refinement or a coarsening |

## What the audit found

| | Finding |
| --- | --- |
| E1 | the paper says that its results hold for metrics too; Theorem 2.2 (b) does only when `α (n - 1) ≥ 1` |
| E3 | "every antichain" in Theorem 3.2 must be nonempty |
| E6 | on two points, Scale-Invariance and Richness exclude each other, so the last claim of Section 5 needs `n ≥ 3` |
| E5 | the sketch of Theorem 4.1 leaves open how ties are broken, how the sizes and the constants are chosen, and the case `k > 2`; the theorem holds as printed |
| E2, E4 | small gaps in the proofs of Theorems 3.1 and 3.2 |

The full list is in [`REPORT.md`](docs/Kleinberg2002/REPORT.md), Sections 3 to 5. The proofs follow the
paper's arguments where it gives them (Section 7).

## Trust

- `lake build` succeeds, with `sorry` only in the Challenge, whose statements the Solution proves. There
  is no axiom beyond Lean's [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound): [`scripts/Audit.lean`](scripts/Audit.lean) checks
  every declaration of the library.
- [`scripts/route_check.py`](scripts/route_check.py) compares the results that each proof uses with those that the paper's argument
  uses.
- Agents independent of the writer checked the statements, the proofs and the report against the paper.
  No person has reviewed the proofs.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [NetworkScience](https://github.com/formal-network-science/lean4-netsci) and
  [NetSciCommunityDetection](https://github.com/formal-network-science/lean4-netsci-community-detection),
  the libraries of the collection above this paper. The first provides the reachability in a graph
  with one more edge.

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Palomar

The submission is in [`palomar/Kleinberg2002/`](palomar/Kleinberg2002): the Challenge, the Solution, the
configuration of Comparator and the metadata. To replay the proofs with Comparator (it needs bubblewrap):

```sh
lake env lake comparator --config=palomar/Kleinberg2002/comparator.json
```

## Layout

| Directory | Content |
| --- | --- |
| [`Kleinberg2002/`](Kleinberg2002) | the library: `Defs.lean`, then `Impossibility/` (Section 2), `Antichains/` (Section 3 and Theorem 2.1), `CentroidBased/` (Section 4) and `Relaxing/` (Section 5) |
| [`Kleinberg2002/Basic/`](Kleinberg2002/Basic) | general mathematics: graphs, sorted lists, sums |
| [`Kleinberg2002/External/`](Kleinberg2002/External) | for the results the paper cites; its proofs use none |
| [`palomar/Kleinberg2002/`](palomar/Kleinberg2002) | the Challenge, the Solution and the metadata |
| [`docs/Kleinberg2002/`](docs/Kleinberg2002) | the audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | the audit and the checks that CI runs |

## Related work and credits

- The report's Section 10 places the paper in the literature: the shorter proof of Theorem 2.1 by
  Ackerman, Ben-David and Loker (2010), which is also in the library, the uniqueness theorems for
  single-linkage, and the variants of the properties for quality functions, graphs and hierarchies.
- Maintainer: The-Anh Vu-Le, who asked for the formalization. Claude Code with the model Claude Opus 5.6
  wrote it in December 2026, with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill:
  [`CREDITS.md`](docs/Kleinberg2002/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
