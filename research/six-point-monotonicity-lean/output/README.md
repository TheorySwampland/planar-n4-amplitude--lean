# Six-point complete monotonicity at one and two loops

This is a Lean project for the two fixed-order statements in [Research Atlas 38](../input/atlas.md). The input definitions are byte copies from [research-atlas-comparator at `72201c4`](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity). The normalization uses the original coupling and the real branch on the open positive-discriminant region.

## Entry point

The common namespace is `ResearchAtlas.Atlas0038SixPointCompleteMonotonicity`. The two source files defining the theorems are independent of both challenge modules.

| File | Declaration relative to the common namespace | Type |
| --- | --- | --- |
| [OneLoop/Solution.lean](ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/OneLoop/Solution.lean) | `OneLoop.one_loop_complete_monotonicity` | `IsCompletelyMonotoneAtLoop 1 OneLoop.coefficient` |
| [TwoLoop/Solution.lean](ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Solution.lean) | `TwoLoop.two_loop_complete_monotonicity` | `IsCompletelyMonotoneAtLoop 2 TwoLoop.coefficient` |

The two-loop proof also yields `TwoLoop.coefficient_gt`, the strict lower bound $\pi^4/72$, and `TwoLoop.strict_mixed`, strict alternating signs in all nonzero orders. The analytic identification `TwoLoop.phi_identification` takes only a point in the original region. It is proved by integrating the flux relation along a trajectory and fixing its endpoint constant. The theorem for arbitrary loop order remains open in this project.

## Build

Use elan with [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) as distributed. The project pins Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The only direct Lake dependency is Mathlib. The following commands are for a separate machine with network access and a fresh checkout, run from this directory.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false ../work/verification/Audit.lean
```

With already pinned local dependencies, use a Lake `.lake/package-overrides.json` and skip the cache download. On the shared research machine use the [serialized replay](../work/verification/README.md) with the common lock. The two input challenge files contain the original statement holes. They stay outside the proof project and are copied only into the dedicated comparison workspace.

## Source and verification

The [comparison summary](../work/verification/two.summary.json) and [original JSON report](../work/verification/two.report.json.gz) record `accepted` on 2026-12-12 UTC for the **two-loop challenge alone**, using proof `6454472` and statement `72201c4`. Statement comparison, the axiom check and the Lean default kernel succeeded. The run used trusted local dependencies on macOS with `sandboxed=false`. No external kernel was requested.

The [early one-loop check](../work/verification/scalar.log) predates the two-loop solution. A [separate direct Lean check](../work/verification/target.log) records the types and transitive axioms of both targets and the two strict inequalities. The [expanded audit](../work/verification/audit.log) covers 47 declarations. All recorded lists contain exactly `propext`, `Classical.choice` and `Quot.sound`. No separate Comparator verdict is claimed for one loop or the strict inequalities. From the unit root, `uv run --no-project python work/verification/evidence.py` checks the archived records against the supplied files without running Lean.

* [Chinese proof map](../work/proof.md) and [English proof map](../work/proof.en.md) trace the numbered identities of the [direct manuscript](../input/direct/two-loop.md) to Lean declarations.
* [Audit](../work/verification/Audit.lean) checks the two exact types and the expanded two-loop quantifiers. [Replay instructions](../work/verification/README.md) describe the independent build and comparator invocations.
* [Upstream review](../work/upstream.md) identifies directly used Mathlib results and adaptations. Provenance and licenses for the local adaptations are recorded under [dlmf](vendor/dlmf/ORIGIN), [moment](vendor/moment/ORIGIN) and [commute](vendor/commute/ORIGIN). The [dependency inventory](vendor/dependency/manifest.json) identifies the toolchain and each Lake package, with its license digest.
* Reconstructing the project requires no private checkout of the statement repository, no external source of physics data, and no running proof service. A networked build obtains public dependencies from their manifest revisions. The license inventory describes the respective external packages.
