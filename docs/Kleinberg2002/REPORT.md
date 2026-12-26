# Audit of the paper and the formalization

Paper: J. Kleinberg, *An Impossibility Theorem for Clustering*, Advances in Neural Information
Processing Systems 15 (NIPS 2002), 463–470,
<https://proceedings.neurips.cc/paper_files/paper/2002/hash/43e4e6a6f341e00671e123714de019a8-Abstract.html>.
No TeX source, preprint or erratum of the paper was found, so the audit was made against the pages of
the proceedings, numbered 1 to 8 here. Theorem numbers are the paper's. Its other claims are named by
the labels of [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: its theorems, the claims inside their
  proofs, and the claims of its running text. Section 9 lists what is not a mathematical claim.
- Three claims are false in some case and are proved with a condition: Theorem 2.2 (b) for metrics (E1),
  Theorem 3.2 for the empty collection (E3), and the claim on the weaker variant of Consistency for two
  points (E6). Theorems 2.1, 2.2, 3.1 and 4.1 are proved as printed.
- The paper's proofs use no result of another work.
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Kleinberg2002/Challenge.lean`](../../palomar/Kleinberg2002/Challenge.lean), states the main results in Mathlib's
  vocabulary, and the Solution proves them from the library. Comparator, which checks that the two state
  the same theorems and checks the proofs again with two kernels, accepts the Solution.
- The proofs follow the paper's arguments where it gives them (Section 7). The paper gives no proof of
  Theorem 2.2 and of the claims of its Section 5, and a sketch for Theorem 4.1.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: Theorem 2.2 (b) does not hold for metrics unless `α (n - 1) ≥ 1`. E3: the empty antichain is not the range of a function. E6: for two points, Scale-Invariance and Richness exclude each other, so the weaker variant of Consistency is not compatible with them |
| Gaps | E2: extremes over sets that may be empty, and a constant that must be positive, in the proof of Theorem 3.1. E4: ties in the proof of Theorem 3.2. E5: the choices that the sketch of Theorem 4.1 leaves open |
| Typos and wording | E7 |
| Missing hypotheses | `α (n - 1) ≥ 1`, a nonempty collection, and `n ≥ 3` (Section 4) |
| Redundant hypotheses | `n ≥ 2` in Theorem 2.2 (c) (Section 5) |
| Use of cited results | none is used in a proof (Section 2) |
| Sharpness | "`n` sufficiently large relative to `k`" in Theorem 4.1 is `n ≥ k + 3`, for every `g` (E5) |

## 2. Results from prior work and how the paper uses them

No proof of the paper uses a cited result, and [`Kleinberg2002/External/`](../../Kleinberg2002/External) is empty. The citations give
context (other axiomatic approaches, social choice, location theory), or a reference for a definition:
single-linkage ([6] in the paper), the sum of pairs ([3]), k-means ([4, 6]) and k-median ([9]).

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| Refinement is a partial order on the partitions | p. 5 | Mathlib's order on `Finpartition`, with [`le_iff_sameCluster`](../../Kleinberg2002/Impossibility/Partitions.lean#L39) |
| The components of a graph after one more edge | single-linkage, p. 4 | [`SimpleGraph.reachable_sup_edge_iff`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/SimpleGraph/SupEdge.lean#L19) |
| Adding edges one at a time, the number of components takes every value from `n` to 1 | the `k`-cluster stopping condition, p. 4 | [`exists_card_linkage_eq`](../../Kleinberg2002/Impossibility/KCluster.lean#L58) |

## 3. Errors and gaps in the paper

### E1. Theorem 2.2 (b) for metrics

P. 3, on the triangle inequality: "the results to follow", both negative and positive, "still hold if one
does require it". This is false for Theorem 2.2 (b).
Single-linkage with the scale-`α` stopping condition puts all points in one cluster only if a chain of
steps of length at most `α ρ*` joins the two points at the maximum distance `ρ*`. A chain has at most
`n - 1` steps, so for a metric `ρ* ≤ (n - 1) α ρ*`. For three points and `α < 1/2`, no metric gives one
cluster.

[`theorem2_2b_metric`](../../Kleinberg2002/Impossibility/ScaleStop.lean#L118) shows that, on the metrics, Richness holds exactly when `α (n - 1) ≥ 1`; points
spaced evenly on a line give one cluster in that case. The remark is right for the other results:
[`theorem2_1_metric`](../../Kleinberg2002/Antichains/Theorem21.lean#L34), [`theorem2_2a_metric`](../../Kleinberg2002/Impossibility/KCluster.lean#L133), [`theorem2_2c_metric`](../../Kleinberg2002/Impossibility/DistanceStop.lean#L42), [`theorem3_1_metric`](../../Kleinberg2002/Antichains/Theorem31.lean#L133), [`theorem3_2_metric`](../../Kleinberg2002/Antichains/Theorem32.lean#L25),
[`theorem4_1_metric`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L369), and in Section 5 [`refinementConsistent_impossibility_metric`](../../Kleinberg2002/Relaxing/RefinementConsistency.lean#L84), [`minScale_nearRich_metric`](../../Kleinberg2002/Relaxing/NearRichness.lean#L96)
and [`exists_weaklyConsistent`](../../Kleinberg2002/Relaxing/WeakConsistency.lean#L96). The paper's conclusion also stands for metrics when `n ≥ 3`: a suitable
stopping condition gives any two of the three properties, since `α` can be chosen in `[1/(n - 1), 1)`.

### E2. The proof of Theorem 3.1: extremes over empty sets

P. 5: "let `a'` be the minimum distance among pairs of points in the same cluster of `Γ`, and let `b'` be
the maximum distance among pairs of points that do not belong to the same cluster". The first set of
pairs is empty when each point is its own cluster, and the second when there is one cluster. The pairs
must also consist of distinct points, or the minimum is 0 and there is no positive `a ≤ a'`. When a set
is empty, its condition is void, and any `a < b` with the other condition will do. `exists_bounds` covers
these cases, and the claim holds as stated ([`exists_forcingOn`](../../Kleinberg2002/Antichains/Theorem31.lean#L36)).

Later in the proof, "let `a₂` be any number less than or equal to `a₁`" must say positive: the next
choice, `0 < ε < a₀ a₂ / b₀`, is possible only then.

### E3. Theorem 3.2 and the empty antichain

P. 6: "For every antichain of partitions `A`, there is a clustering function `f` satisfying
Scale-Invariance and Consistency for which `Range(f) = A`." The empty collection is an antichain, and it
is not the range of a function, since there are distance functions. [`theorem3_2`](../../Kleinberg2002/Antichains/Theorem32.lean#L20) assumes that `A` is
nonempty, and [`range_characterization`](../../Kleinberg2002/Antichains/Theorem32.lean#L36) states Theorems 3.1 and 3.2 together: the ranges of the functions
with Scale-Invariance and Consistency are the nonempty antichains.

### E4. The proof of Theorem 3.2: ties

P. 6: "It is enough to show that for any partition `Γ' ∈ A`, we have `Δ(Γ) ≥ Δ(Γ')`." The inequality gives
`Φ_{d'}(Γ) ≤ Φ_{d'}(Γ')`, so that `Γ` is a minimizer for `d'`. It is the one that `f` chooses because an
equality for `d'` forces an equality for `d`, where `Γ` came first in the lexicographic order. This uses
that the order does not depend on the distances ([`consistent_sumOfPairs`](../../Kleinberg2002/Antichains/SumOfPairs.lean#L101)).

On pp. 6–7, "only terms corresponding to pairs in the same cluster of `Γ` are non-negative" should say
that the other terms are at most 0: they may be 0. The first inequality needs only this ([`pairSum_sub_le`](../../Kleinberg2002/Antichains/SumOfPairs.lean#L84)).

### E5. The sketch of the proof of Theorem 4.1

The sketch (p. 7) leaves these points to the reader. The theorem holds as printed.

- *Which function.* The rule "assigning each point to the element of `T` closest to it" does not say what
  happens when two centroids are equally close, or two sets of centroids equally good. Ties occur in
  the proof: for the second distance function, each point of `Y` is at the distance `r + δ` from both
  centroids. [`IsCentroidClustering`](../../palomar/Kleinberg2002/Challenge.lean#L192) allows every way to break ties, and no such function is consistent.
- *The sizes.* "Now, suppose we divide `X` into sets `X₀` and `X₁` of equal size" needs an even number of
  points in `X`, and `γ` has to be chosen for this. In the formalization `Y` has one point or two,
  whichever leaves an even number ([`card_halves`](../../Kleinberg2002/CentroidBased/Construction.lean#L67)).
- *The constants.* "By choosing `γ`, `r`, `ε`, and `δ` appropriately": when `Y` has one point, `g` must be
  larger than `g(r)` just after `r`, or a set of two points of `X` costs no more than one of `X` and one of
  `Y`. As `g` may be constant on intervals, `r` has to be chosen for this. [`exists_constants`](../../Kleinberg2002/CentroidBased/Construction.lean#L251) takes the
  largest `r` with `g(r) = g(0) + 1`, then `ε < r` and `r + δ` close to `r`, and `r'` close to 0. `ε`
  must have `g(ε) > g(0)`, and `g` may be constant near 0. If `g(ε) = g(0)`, then for the second distance
  function, with four points in `X` and two in `Y`, one centroid in each half costs more than one in `X` and
  one in `Y`, whatever `r'` is.
- *More clusters.* "The case of `k > 2` is similar": `k - 2` points far from all others, each a cluster of
  its own, reduce it to `k = 2`.
- *How many points.* `n ≥ k + 3` suffices, whatever `g` is ([`not_consistent_of_isCentroidClustering`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L393)), and no
  smaller bound does. For `k ≤ n ≤ k + 2` at most two points are not centroids, and choosing the centroids
  amounts to choosing the `n - k` shortest edges. So single-linkage with the `k`-cluster stopping condition is
  a `(k, g)`-centroid clustering function ([`isCentroidClustering_kClusterStop`](../../Kleinberg2002/CentroidBased/Threshold.lean#L80)), and it is consistent by
  Theorem 2.2 (a). [`exists_consistent_iff`](../../Kleinberg2002/CentroidBased/Threshold.lean#L233) states the equivalence.

The function `g` is said to go from `R⁺` to `R⁺`, and it is applied to the distance 0 from a centroid to
itself, so `R⁺` contains 0.

### E6. The weaker variant of Consistency, for two points

P. 8: "It is possible to construct clustering functions `f` that satisfy this even weaker variant of
Consistency, together with Scale-Invariance and Richness." For `n = 2` it is not. Any two distance
functions on two points are multiples of each other, so a scale-invariant function is constant, and there
are two partitions ([`scaleInvariant_rich_two`](../../Kleinberg2002/Relaxing/WeakConsistency.lean#L119)). The same applies to the sentence of p. 2 that "it is easy to
construct clustering functions satisfying any two of the three", and to its repetitions on pp. 4 and 5;
Theorem 2.2 (b) assumes `n ≥ 3`. The paper says on p. 3 that the functions it considers "will be defined for
all values of `n` larger than some small base value", which may be meant to exclude this case.
Kłopotek and Kłopotek note the contradiction for two points (Section 10).

For `n ≥ 3` the claim holds. The paper gives no example. [`exists_weaklyConsistent`](../../Kleinberg2002/Relaxing/WeakConsistency.lean#L96) uses single-linkage
with the distance-`δ` stopping condition, where `δ` is the minimum distance, except that each point is its
own cluster when all distances are equal.

### E7. Typos and wording

- P. 3, the definition of a distance function: the conditions are stated "for distinct `i, j ∈ S`", and one
  of them is "`d(i, j) = 0` if and only if `i = j`". They are meant for all `i, j`.
- P. 4: "more subtle that the first two", for "than".
- P. 4: "enlarging distance between the clusters", for "distances".
- P. 5: "for pairs `i, j` the do not belong", for "that do not belong".
- P. 7: "between between"; "As an another example".
- P. 8: `δ = min_{i,j} d(i, j)` is the minimum over distinct `i, j`.
- P. 8, reference [3]: "geometric prolems".

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Theorem 2.2 (b) for metrics, p. 3 | `α (n - 1) ≥ 1` | `n = 3`, `α < 1/2` | [`theorem2_2b_metric`](../../Kleinberg2002/Impossibility/ScaleStop.lean#L118), an equivalence |
| Theorem 3.2, p. 6 | `A` is nonempty | the empty collection | [`theorem3_2`](../../Kleinberg2002/Antichains/Theorem32.lean#L20), [`range_characterization`](../../Kleinberg2002/Antichains/Theorem32.lean#L36) |
| The weaker variant, p. 8 | `n ≥ 3` | `n = 2` | [`exists_weaklyConsistent`](../../Kleinberg2002/Relaxing/WeakConsistency.lean#L96), [`scaleInvariant_rich_two`](../../Kleinberg2002/Relaxing/WeakConsistency.lean#L119) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Theorem 2.2 (c) | `n ≥ 2` | [`theorem2_2c`](../../Kleinberg2002/Impossibility/DistanceStop.lean#L31) in the library has no condition on `n`; the Challenge keeps the paper's |

## 6. How the formalization reads the paper

- The points are `Fin n`. A distance function ([`DistanceFunction`](../../palomar/Kleinberg2002/Challenge.lean#L67)) is a real function of two points, zero
  exactly on the diagonal, nonnegative and symmetric. A partition is a `Finpartition` of the set of all
  points, whose order is refinement.
- A clustering function is any map from the distance functions to the partitions, as in the paper. For
  "clustering functions `f` that are defined only on metrics, or only on distance functions arising from
  `n` points in a Euclidean space of some dimension" (p. 6), `f` is still defined everywhere, and the
  properties and the range are restricted to the class ([`ScaleInvariantOn`](../../palomar/Kleinberg2002/Challenge.lean#L120), [`RichOn`](../../palomar/Kleinberg2002/Challenge.lean#L124), [`ConsistentOn`](../../palomar/Kleinberg2002/Challenge.lean#L127)): the
  values outside the class do not matter. The Euclidean case is read in two ways, for a fixed dimension
  ([`theorem3_1_euclidean`](../../Kleinberg2002/Antichains/Theorem31.lean#L254)) and for any dimension ([`theorem3_1_euclidean_any`](../../Kleinberg2002/Antichains/Theorem31.lean#L269)).
- Single-linkage adds the first edges of the list of all pairs, ordered by distance and then
  lexicographically. A stopping condition is the number of edges that are added. [`linkage_merges_closest`](../../Kleinberg2002/Impossibility/SingleLinkage.lean#L125)
  proves the paper's informal description: each step merges the two closest clusters, or changes nothing.
- "The `k`-cluster stopping condition does not attempt to produce all possible partitions" is read as the
  failure of Richness ([`not_rich_kClusterStop`](../../Kleinberg2002/Impossibility/KCluster.lean#L166)), and "a fundamental length scale, and hence is not
  scale-invariant" as [`not_scaleInvariant_distanceStop`](../../Kleinberg2002/Impossibility/DistanceStop.lean#L49).
- The lexicographic order of the partitions, for the ties of the sum of pairs, compares the words that
  give each point the least point of its cluster ([`word`](../../Kleinberg2002/Antichains/SumOfPairs.lean#L36)).
- `R⁺` is the set of nonnegative reals. "Non-decreasing and unbounded" is `Monotone g` with a range that is
  not bounded above.
- "For `n` sufficiently large relative to `k`": the bound is chosen before `g`.

## 7. Departures from the paper's proofs

None: where the paper gives an argument, the proof is that argument, and the gaps of E2, E4 and E5 are
filled within it.

The proof of Theorem 4.1 is the construction of the sketch, with the paper's `X`, `Y`, `r`, `ε`, `δ` and `r'`
([`centroidDist`](../../Kleinberg2002/CentroidBased/Construction.lean#L109)), and with the choices of E5 where the sketch leaves them open. [`centroids_first`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L80) and
[`centroids_second`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L210) are the sketch's two claims on the optimal centroids, and [`sameCluster_first`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L174) is the
partition that results from the first. The proof is written for the functions defined on the metrics, and
Theorem 4.1 follows; [`docs/Kleinberg2002/route_differences.tsv`](route_differences.tsv) records this order.

The paper gives no argument for Theorem 2.2, for the claims of Section 5 and for several remarks. The
formalization's proofs of these are its own, except the proof for Refinement-Consistency, which is the
one of Ackerman, Ben-David and Loker for another relaxation (Section 10).

## 8. What each result depends on

No result uses prior work. The table gives the results of the paper that each proof uses, from
[`scripts/Audit.lean`](../../scripts/Audit.lean).

| Result | Lean | Results of the paper used |
| --- | --- | --- |
| Theorem 2.1 | [`theorem2_1`](../../Kleinberg2002/Antichains/Theorem21.lean#L26) | Theorem 3.1, and that the partitions of `n ≥ 2` points are not an antichain ([`not_isAntichain_univ`](../../Kleinberg2002/Antichains/Theorem21.lean#L21)) |
| Theorem 2.2 (a) | [`theorem2_2a`](../../Kleinberg2002/Impossibility/KCluster.lean#L90) | the `k`-cluster stopping condition is reached ([`card_kClusterStop`](../../Kleinberg2002/Impossibility/KCluster.lean#L72)) |
| Theorem 2.2 (b), (c) | [`theorem2_2b`](../../Kleinberg2002/Impossibility/ScaleStop.lean#L97), [`theorem2_2c`](../../Kleinberg2002/Impossibility/DistanceStop.lean#L31) | the clusters with the distance-`r` stopping condition ([`sameCluster_distanceStop`](../../Kleinberg2002/Impossibility/SingleLinkage.lean#L192)) |
| Theorem 3.1 | [`theorem3_1`](../../Kleinberg2002/Antichains/Theorem31.lean#L126) | the claim on forcing pairs ([`exists_forcingOn`](../../Kleinberg2002/Antichains/Theorem31.lean#L36)) |
| Theorem 3.1 for metrics and Euclidean distances | [`theorem3_1_metric`](../../Kleinberg2002/Antichains/Theorem31.lean#L133), [`theorem3_1_euclidean`](../../Kleinberg2002/Antichains/Theorem31.lean#L254), [`theorem3_1_euclidean_any`](../../Kleinberg2002/Antichains/Theorem31.lean#L269) | the claim on forcing pairs |
| Theorem 3.2 | [`theorem3_2`](../../Kleinberg2002/Antichains/Theorem32.lean#L20) | the properties of the sum of pairs ([`sumOfPairs_spec`](../../Kleinberg2002/Antichains/SumOfPairs.lean#L163)), from the claims on its range ([`exists_isMetric_sumOfPairs_eq`](../../Kleinberg2002/Antichains/SumOfPairs.lean#L115)) and on `Δ` ([`pairSum_sub_le`](../../Kleinberg2002/Antichains/SumOfPairs.lean#L84)) |
| The characterization of the ranges | [`range_characterization`](../../Kleinberg2002/Antichains/Theorem32.lean#L36) | Theorems 3.1 and 3.2 |
| Theorem 4.1 | [`theorem4_1`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L401) | the claims on the optimal centroids ([`centroids_first`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L80), [`centroids_second`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L210)) |
| k-median, k-means | [`kMedian_not_consistent`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L409), [`kMeans_not_consistent`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L416) | Theorem 4.1 |
| The exact bound of Theorem 4.1 | [`exists_consistent_iff`](../../Kleinberg2002/CentroidBased/Threshold.lean#L233) | Theorems 2.2 (a) and 4.1 |
| Refinement-Consistency | [`refinementConsistent_impossibility`](../../Kleinberg2002/Relaxing/RefinementConsistency.lean#L71) | none |
| Near-Richness | [`minScale_nearRich`](../../Kleinberg2002/Relaxing/NearRichness.lean#L107) | the clusters with the distance-`r` stopping condition |
| The impossibility for Refinement-Consistency is "brittle", unlike Theorem 2.1 | [`range_ne_compl_bot`](../../Kleinberg2002/Antichains/Theorem21.lean#L70) | Theorem 3.1 |
| The weaker variant of Consistency | [`exists_weaklyConsistent`](../../Kleinberg2002/Relaxing/WeakConsistency.lean#L96) | the clusters with the distance-`r` stopping condition |

[`scripts/route_check.py`](../../scripts/route_check.py) compares each proof with the results that the paper's argument uses. The only
difference is the one of Theorem 4.1 above.

## 9. Not formalized

- The motivation and the interpretation of the theorems: what one should ask of a clustering method, and
  what the trade-offs say about existing methods.
- The account of other axiomatic approaches (pp. 2–3).
- "The objective function underlying k-means clustering" (p. 7) is a remark on the objective only. In
  k-means the centroids are usually any points of a Euclidean space, while the paper's are input points.
  The theorem, and [`kMeans_not_consistent`](../../Kleinberg2002/CentroidBased/Theorem41.lean#L416), are about input points.

## 10. The paper in the literature

Searched on 2026-12-26: the web, arXiv, the proceedings of NeurIPS and UAI, the works that the paper cites,
and works that cite it, though not a complete list of them. The works below were chosen because they prove or claim something on the
paper's properties or on its questions. Many more discuss the axioms informally.

### Before the paper

- Jardine and Sibson, *Mathematical Taxonomy* (Wiley, 1971), study hierarchical clustering. As the paper
  reports, they characterize a hierarchical single-linkage by a set of properties, one of which is an
  implicit optimization criterion. The book was not read for this report.
- Puzicha, Hofmann and Buhmann, "A theory of proximity based clustering" (Pattern Recognition 33, 2000),
  consider axioms for the cost functions of partitions, by the paper's account.
- Hansen and Roberts, "An impossibility result in axiomatic location theory" (Mathematics of Operations
  Research 21, 1996), and Arrow's theorem on social choice are the paper's models of an impossibility
  theorem from simple properties.

No earlier proof of the paper's theorems was found.

### Concurrent work

None was found. The paper mentions an axiomatic framework by Kalai, Papadimitriou, Vempala and Vetta
(personal communication, June 2002) that specifies one clustering function; no publication of it was found.

### Since the paper

Published works:

- Ackerman and Ben-David, "Measures of clustering quality: a working set of axioms for clustering" (NIPS
  2008), give analogues of the three properties for functions that score a clustering, and show that these
  are compatible. Their Richness leaves out the two extreme partitions, into single points and into one
  cluster.
- Zadeh and Ben-David, "A uniqueness theorem for clustering" (UAI 2009, 639–646,
  [arXiv:1205.2600](https://arxiv.org/abs/1205.2600)), give the number `k` of clusters to the function and
  replace Richness by `k`-Richness. Single-linkage is then the only function with Consistency,
  `k`-Richness and two properties on the minimum spanning tree and the order of the distances.
- Ackerman, Ben-David and Loker, "Towards property-based classification of clustering paradigms" (NIPS
  2010, 10–18,
  [proceedings](https://proceedings.neurips.cc/paper_files/paper/2010/hash/f93882cbd8fc7fb794c1011d63be6fb6-Abstract.html)),
  show that Scale-Invariance and Richness are incompatible with outer-consistency
  (Theorem 1) and with inner-consistency (Lemma 1), two relaxations of Consistency which change only the
  distances between clusters or only those within them. They note that this gives "a simpler proof of the
  original result": if some distance function gives the partition into single points, a large multiple of
  any other is a transformation of it. [`theorem2_1_of_refinementConsistent`](../../Kleinberg2002/Relaxing/RefinementConsistency.lean#L79) is Theorem 2.1 by this
  argument, and [`refinementConsistent_impossibility`](../../Kleinberg2002/Relaxing/RefinementConsistency.lean#L71) applies it to Refinement-Consistency.
- Carlsson and Mémoli, "Characterization, stability and convergence of hierarchical clustering methods"
  (Journal of Machine Learning Research 11, 2010, 1425–1470; an early form is
  [arXiv:0808.2241](https://arxiv.org/abs/0808.2241)) and "Classifying clustering schemes" (Foundations of
  Computational Mathematics 13, 2013, 221–252, [arXiv:1011.5270](https://arxiv.org/abs/1011.5270)), ask that
  the output behave well under maps between metric spaces. For hierarchical methods, existence and
  uniqueness replace the impossibility, and the method is single-linkage. For partitions, Scale-Invariance
  leaves almost nothing: for their largest class of maps, the output is always the single points or always
  one cluster (Theorem 6.5 of the second paper), and for injective maps this holds for each number of points
  (Theorem 6.6).
- Van Laarhoven and Marchiori, "Axioms for graph clustering quality functions" (Journal of Machine Learning
  Research 15, 2014, 193–215), carry the approach of Ackerman and Ben-David to graphs, and show that the
  modularity does not have all their properties. They note that the impossibility does not extend to graphs
  whose edges may have weight 0, since the connected components satisfy the three properties. In the paper
  every distance is finite, so this does not contradict Theorem 2.1.
- Browet, Hendrickx and Sarlette, "Incompatibility boundaries for properties of community partitions" (IEEE
  Transactions on Network Science and Engineering 5(1), 2018, 32–41,
  <https://doi.org/10.1109/TNSE.2017.2671905>, [arXiv:1603.00621](https://arxiv.org/abs/1603.00621)), extend the
  impossibility to continuous functions that score the partitions of a weighted graph, with a consistency
  that only compares two partitions (Theorem 1 of the arXiv version). A function with weaker properties
  reaches every partition except the one into single points (Theorem 4), as in the paper's Near-Richness.
- Cohen-Addad, Kanade and Mallmann-Trenn, "Clustering redemption: beyond the impossibility of Kleinberg's
  axioms" (NeurIPS 2018), ask for Consistency only when the best number of clusters does not change.
  Single-linkage has the modified properties. They also show that k-means and k-median fail the paper's
  Consistency on inputs whose clusters are far apart (Theorem 4.2).
- Garg and Kalai, "Supervising unsupervised learning" (NeurIPS 2018,
  [arXiv:1709.05262](https://arxiv.org/abs/1709.05262)), choose the clustering function from training problems.
  The function chosen satisfies Richness and Consistency, and the choice follows the scale of the training
  problems (Theorem 2 of the arXiv version).
- Strazzeri and Sánchez-García, "Possibility results for graph clustering: a novel consistency axiom"
  (Pattern Recognition 128, 2022, 108687, [arXiv:1806.06142](https://arxiv.org/abs/1806.06142)), replace
  Consistency by Monotonic Consistency, and give an algorithm with this property, Scale-Invariance and
  Richness. They also extend the impossibility to the partitions of a connected graph with at least three
  vertices into connected parts (Theorem 20 of the arXiv version).
- Kłopotek and Kłopotek, "On the discrepancy between Kleinberg's clustering axioms and k-means clustering
  algorithm behavior" (Machine Learning 112, 2023, 2501–2553, <https://doi.org/10.1007/s10994-023-06308-x>,
  [arXiv:1702.04577](https://arxiv.org/abs/1702.04577)), study the axioms for points of a Euclidean space of
  fixed dimension, and propose variants of Consistency that k-means has. The arXiv version notes that
  Scale-Invariance and Richness contradict each other for two points (its Theorem 2; E6), and says that the
  paper's proofs "need to be rewritten if we deal with Euclidean spaces". [`theorem3_1_euclidean`](../../Kleinberg2002/Antichains/Theorem31.lean#L254) and
  [`theorem2_1_euclidean`](../../Kleinberg2002/Antichains/Theorem21.lean#L43) prove Theorems 3.1 and 2.1 for each fixed dimension. The same version mentions
  another proof of Theorem 2.1, in a lecture of Ambroszkiewicz and Koronacki (2010, in Polish), of which no
  copy was found.
- Willson and Warnow, "Axioms for clustering simple unweighted graphs: no impossibility result" (PLOS Complex
  Systems 1(2), 2024, <https://doi.org/10.1371/journal.pcsy.0000011>), adapt the properties to partitions of
  unweighted graphs. They show that the constant Potts model has all their properties and that the modularity
  fails many.
- Roddenberry, Zhu and Segarra, "An impossibility theorem for node embedding" (AISTATS 2024, PMLR 238,
  2422–2430, [proceedings](https://proceedings.mlr.press/v238/mitchell-roddenberry24a.html)), prove an
  impossibility theorem of the same kind for functions that place the vertices of a graph in a space.

Preprints, reported as claimed:

- Zadeh and Carlsson, [arXiv:1210.5664](https://arxiv.org/abs/1210.5664) (2012), characterize single-linkage
  and the max-sum clustering by properties on trees.
- Kłopotek and Kłopotek, "How to overcome richness axiom fallacy",
  [arXiv:2210.15507](https://arxiv.org/abs/2210.15507) (2022), claim that each partition that a function with
  Consistency outputs is also its output for points of a Euclidean space of fixed dimension (Theorem 3).
- Kuroda, Dreveton, Grossglauser and Thiran, [arXiv:2609.11173](https://arxiv.org/abs/2609.11173) (September
  2026), claim that the hierarchical analogues of the three properties are compatible, and that
  uncountably many hierarchical methods have them.

No erratum was found, and no work that contradicts a theorem of the paper. The copy on the author's page
has the text of the proceedings.

### Formalizations

No other formalization of the paper or of its theorems was found, in Lean, Isabelle or Coq (Rocq).

## 11. What's next

### Open directions

- *The ranges under the relaxed properties.* Theorems 3.1 and 3.2 describe the ranges of the functions with
  Scale-Invariance and Consistency. The statement to aim for is the same description with
  Refinement-Consistency. By the argument of Ackerman, Ben-David and Loker, a range that contains the
  partition into single points contains nothing else. Every nonempty antichain is a range, and so is the
  collection of all other partitions (Near-Richness). The other collections need a construction of their own.
- *Theorem 4.1 in a Euclidean space.* The paper's remark on Euclidean distances concerns Theorem 3.1. The
  two distance functions of [`centroidDist`](../../Kleinberg2002/CentroidBased/Construction.lean#L109) satisfy `d(i, l) ≤ max (d(i, j), d(j, l))`, and finite spaces with
  this property embed in a Euclidean space of dimension `n - 1`. So the theorem should hold there, and the
  embedding would have to be formalized. In a fixed small dimension the construction does not fit, and
  another one is needed.
- *The hypotheses on `g`.* The proof uses the continuity of `g` only at 0 and at `r`. For `k = 2` it uses,
  instead of unboundedness, only that `g` is not constant, since there are no far points (checked on paper).
  Which nondecreasing `g` give a consistent function for some `n ≥ k + 3` is open here.

### Simpler proofs

- Theorem 4.1: `Y` can have one point for every `n`, when the sizes of the halves of `X` may differ by one.
  There is then no `ε` to choose, and for `k = 2` the costs are compared with one inequality for each distance
  function, `g(r) < g(r + δ)` and `g(r') + g(r + δ) < 2 g(r)`. The two claims on the optimal centroids are
  proved without the condition that the halves have equal size, so they cover this form.
- The shorter proof of Theorem 2.1 by Ackerman, Ben-David and Loker is in Section 10, and in the library.

### The formalization

- [`Kleinberg2002/Basic/`](../../Kleinberg2002/Basic) holds general facts that Mathlib could take: reachability in a graph with one more
  edge, the elements before the first failure of a condition in a sorted list, sums of functions with few
  values, counts in `Fin n`, and distances between natural numbers.
- Mathlib makes a partition of a finite type from an equivalence relation (`Finpartition.ofSetoid`).
  [`Kleinberg2002/Impossibility/Partitions.lean`](../../Kleinberg2002/Impossibility/Partitions.lean) has the other direction, the relation "in the same cluster",
  with refinement and equality in terms of it ([`le_iff_sameCluster`](../../Kleinberg2002/Impossibility/Partitions.lean#L39), [`eq_of_sameCluster_iff`](../../Kleinberg2002/Impossibility/Partitions.lean#L50)), which other
  formalizations of clustering could use.
- Single-linkage ([`Kleinberg2002/Impossibility/SingleLinkage.lean`](../../Kleinberg2002/Impossibility/SingleLinkage.lean)) is stated for any stopping condition,
  and could serve a formalization of the uniqueness theorem of Zadeh and Ben-David.
