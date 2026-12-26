module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Kleinberg2002/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, but not the
-- Challenge, which holds a copy of the paper's definitions under the library's names, and every
-- module of the libraries that this repository requires. Generate the lines with
--   { find Kleinberg2002 -name '*.lean'; (cd palomar && find . -name Solution.lean)
--     for p in NetworkScience NetSciCommunityDetection; do
--       (cd .lake/packages/$p && find $p -name '*.lean' && ls $p.lean); done; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort -u
import all Kleinberg2002.Antichains.SumOfPairs
import all Kleinberg2002.Antichains.Theorem21
import all Kleinberg2002.Antichains.Theorem31
import all Kleinberg2002.Antichains.Theorem32
import all Kleinberg2002.Basic.Algebra.BigOperators.IteMem
import all Kleinberg2002.Basic.Algebra.Order.AbsCast
import all Kleinberg2002.Basic.Data.Fintype.Fin
import all Kleinberg2002.Basic.Data.List.TakeWhile
import all Kleinberg2002.CentroidBased.Basic
import all Kleinberg2002.CentroidBased.Construction
import all Kleinberg2002.CentroidBased.Theorem41
import all Kleinberg2002.CentroidBased.Threshold
import all Kleinberg2002.Defs
import all Kleinberg2002.Impossibility.Distances
import all Kleinberg2002.Impossibility.DistanceStop
import all Kleinberg2002.Impossibility.KCluster
import all Kleinberg2002.Impossibility.Partitions
import all Kleinberg2002.Impossibility.ScaleStop
import all Kleinberg2002.Impossibility.SingleLinkage
import all Kleinberg2002.Relaxing.NearRichness
import all Kleinberg2002.Relaxing.RefinementConsistency
import all Kleinberg2002.Relaxing.WeakConsistency
import all Kleinberg2002.Solution
import all NetSciCommunityDetection
import all NetSciCommunityDetection.LocalMoving
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `scripts/route_check.py` compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work: none, since the proofs of the paper use no cited result. -/
meta def externalResults : List (String × Name) := []

/-- The claims of the paper, in the order of the paper. The paper numbers its theorems only; the
labels of the other claims are those of `docs/Kleinberg2002/paper_routes.tsv`. -/
meta def paperResults : List (String × Name) :=
  [("thm:2.1", ``Kleinberg2002.theorem2_1),
   ("thm:2.2a", ``Kleinberg2002.theorem2_2a),
   ("thm:2.2b", ``Kleinberg2002.theorem2_2b),
   ("thm:2.2c", ``Kleinberg2002.theorem2_2c),
   ("def:distance-r", ``Kleinberg2002.sameCluster_distanceStop),
   ("def:k-cluster", ``Kleinberg2002.card_kClusterStop),
   ("rem:linkage", ``Kleinberg2002.linkage_merges_closest),
   ("rem:tradeoff-k", ``Kleinberg2002.not_rich_kClusterStop),
   ("rem:tradeoff-r", ``Kleinberg2002.not_scaleInvariant_distanceStop),
   ("rem:tradeoff-scale", ``Kleinberg2002.not_consistent_scaleStop),
   ("rem:metric-2.1", ``Kleinberg2002.theorem2_1_metric),
   ("rem:metric-2.2a", ``Kleinberg2002.theorem2_2a_metric),
   ("rem:metric-2.2b", ``Kleinberg2002.theorem2_2b_metric),
   ("rem:metric-2.2c", ``Kleinberg2002.theorem2_2c_metric),
   ("rem:metric-3.2", ``Kleinberg2002.theorem3_2_metric),
   ("rem:metric-4.1", ``Kleinberg2002.theorem4_1_metric),
   ("rem:not-antichain", ``Kleinberg2002.not_isAntichain_univ),
   ("thm:3.1", ``Kleinberg2002.theorem3_1),
   ("clm:forcing", ``Kleinberg2002.exists_forcingOn),
   ("rem:restricted-metric", ``Kleinberg2002.theorem3_1_metric),
   ("rem:restricted-euclidean", ``Kleinberg2002.theorem3_1_euclidean),
   ("rem:restricted-euclidean-any", ``Kleinberg2002.theorem3_1_euclidean_any),
   ("rem:euclidean-2.1", ``Kleinberg2002.theorem2_1_euclidean),
   ("rem:euclidean-2.1-any", ``Kleinberg2002.theorem2_1_euclidean_any),
   ("thm:3.2", ``Kleinberg2002.theorem3_2),
   ("rem:sum-of-pairs", ``Kleinberg2002.sumOfPairs_spec),
   ("clm:range", ``Kleinberg2002.exists_isMetric_sumOfPairs_eq),
   ("clm:delta", ``Kleinberg2002.pairSum_sub_le),
   ("rem:characterization", ``Kleinberg2002.range_characterization),
   ("rem:k-range", ``Kleinberg2002.range_kClusterStop),
   ("rem:k-range-antichain", ``Kleinberg2002.isAntichain_card_eq),
   ("rem:all-partitions", ``Kleinberg2002.pairSum_bot_lt),
   ("thm:4.1", ``Kleinberg2002.not_consistent_of_isCentroidClustering),
   ("thm:4.1", ``Kleinberg2002.theorem4_1),
   ("clm:first", ``Kleinberg2002.centroids_first),
   ("clm:second", ``Kleinberg2002.centroids_second),
   ("rem:k-median", ``Kleinberg2002.kMedian_not_consistent),
   ("rem:k-means", ``Kleinberg2002.kMeans_not_consistent),
   ("rem:k-clusters", ``Kleinberg2002.isCentroidClustering_spec),
   ("rem:threshold", ``Kleinberg2002.exists_consistent_iff),
   ("rem:distance-r-refines", ``Kleinberg2002.singleLinkage_distanceStop_scale_le),
   ("rem:relaxation", ``Kleinberg2002.Consistent.refinementConsistent),
   ("rem:further-relaxation", ``Kleinberg2002.RefinementConsistent.weaklyConsistent),
   ("thm:refinement", ``Kleinberg2002.refinementConsistent_impossibility),
   ("thm:refinement-metric", ``Kleinberg2002.refinementConsistent_impossibility_metric),
   ("ex:near-rich", ``Kleinberg2002.minScale_nearRich),
   ("ex:near-rich-metric", ``Kleinberg2002.minScale_nearRich_metric),
   ("rem:brittle", ``Kleinberg2002.range_ne_compl_bot),
   ("thm:weak", ``Kleinberg2002.exists_weaklyConsistent),
   ("rem:two-points", ``Kleinberg2002.scaleInvariant_rich_two)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Kleinberg2002/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Kleinberg2002Challenge.theorem2_1,
   ``Kleinberg2002Challenge.theorem2_2a,
   ``Kleinberg2002Challenge.theorem2_2b,
   ``Kleinberg2002Challenge.theorem2_2c,
   ``Kleinberg2002Challenge.theorem2_2b_metric,
   ``Kleinberg2002Challenge.theorem3_1,
   ``Kleinberg2002Challenge.theorem3_1_metric,
   ``Kleinberg2002Challenge.theorem3_1_euclidean,
   ``Kleinberg2002Challenge.theorem3_2,
   ``Kleinberg2002Challenge.range_characterization,
   ``Kleinberg2002Challenge.theorem4_1,
   ``Kleinberg2002Challenge.refinementConsistent_impossibility,
   ``Kleinberg2002Challenge.minScale_nearRich,
   ``Kleinberg2002Challenge.exists_weaklyConsistent,
   ``Kleinberg2002Challenge.scaleInvariant_rich_two,
   ``Kleinberg2002Challenge.sameCluster_distanceStop,
   ``Kleinberg2002Challenge.card_kClusterStop,
   ``Kleinberg2002Challenge.isCentroidClustering_spec]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Kleinberg2002` (`Basic/`, `External/`,
the paper's library and the Solution) but not the Challenge, or of a library that this repository
requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Kleinberg2002).isPrefixOf m && m != `Kleinberg2002.Challenge) || (`NetworkScience).isPrefixOf m ||
    (`NetSciCommunityDetection).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
