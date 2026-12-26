module

public import Kleinberg2002.Defs

/-! # Section 2: single-linkage

The single-linkage procedure and its stopping conditions. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- **Section 2** (`rem:linkage`). Single-linkage repeatedly merges the pair of clusters whose distance to
one another, measured from their closest points, is minimum: when the edge `(i, j)` added after the first
`m` edges joins two different components, no two points of different components are closer than `i` and
`j`. -/
theorem dist_le_of_merge (d : DistanceFunction n) (m : ℕ) (hm : m < (edgeList d).length)
    (_h : ¬ SameCluster (components (graphOf ((edgeList d).take m)))
      ((edgeList d)[m]).1 ((edgeList d)[m]).2)
    (x y : Fin n) (hxy : ¬ SameCluster (components (graphOf ((edgeList d).take m))) x y) :
    d.dist ((edgeList d)[m]).1 ((edgeList d)[m]).2 ≤ d.dist x y := by
  sorry

/-- With the distance-`r` stopping condition, two points are in the same cluster exactly when a chain
of points at successive distances at most `r` joins them. -/
theorem sameCluster_distanceStop (r : ℝ) (d : DistanceFunction n) (i j : Fin n) :
    SameCluster (singleLinkage (distanceStop r) d) i j ↔
      Relation.ReflTransGen (fun a b => d.dist a b ≤ r) i j := by
  sorry


end Kleinberg2002
