module

public import Kleinberg2002.Defs

/-! # Section 4: centroid-based clustering

The `(k, g)`-centroid clustering functions exist and give `k` clusters. -/

@[expose] public section

namespace Kleinberg2002

open scoped NNReal

variable {n : ℕ}

/-- **Section 4** (`rem:k-clusters`). For `1 ≤ k ≤ n` there are `(k, g)`-centroid clustering functions, and
each partitions the points into `k` clusters. -/
theorem isCentroidClustering_spec {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (g : ℝ≥0 → ℝ≥0) :
    (∃ f : ClusteringFunction n, IsCentroidClustering k g f) ∧
      ∀ f : ClusteringFunction n, IsCentroidClustering k g f → ∀ d, (f d).parts.card = k := by
  sorry


end Kleinberg2002
