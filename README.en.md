# QuantumAlgorithmResearch

Lean 4 formalization of the general quantum algorithm research line; the units cover quantum amplitude estimation and search, quantum linear-system solving, quantum signal processing, open-system and HAM-T simulation, graph queries, finite-field search, and spectral gaps of Gibbs parent Hamiltonians. This repository is a public snapshot exported from the QuantumAtlas open-question research repository: it contains only Lean sources, strict consumers and a short formalization note — no question cards, research drafts or internal review records.

- Package: `QuantumAlgorithmResearch`; test library: `QuantumAlgorithmResearchTests`.
- Toolchain: `leanprover/lean4:v4.35.0`, `autoImplicit = false`.
- Dependency: the public [`qatlib`](https://github.com/quantum-atlas-ai/qatlib) library pinned at `724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7` (with its transitive dependencies Mathlib, Physlib, …). No private dependency.
- License: Apache-2.0; provenance and the exact export changes are in [NOTICE](NOTICE).

## Contents

791 library modules and 338 strict consumers, organized by research unit:

| Unit | Modules | Contents |
| --- | ---: | --- |
| `InverseFreeAmplitudeEstimation` | 190 | Inverse-free amplitude estimation: finite native CP instruments and workspace machines, Ramsey readout and instruments, five-phase readout, phase unwrapping, leakage repair, calibration and recovery of known targets, pointwise and expected query lower bounds |
| `InvFreeAmpRate` | 1 | Pair-preparation interface for phase estimation (`PhaseEstimation`) |
| `InverseFreeAmplitudeAmplification` | 3 | Amplification of an exactly known amplitude without an inverse: the `G31` upper and lower bounds with an obstruction instance, finite feedback trees of arbitrary depth (`Feedback`), a rational blocked model (`BlockedRational`) |
| `OrderedSearch` | 3 | SDP bridge for ordered search (`TiSdpBridge`) |
| `OrderedSearchConstants` | 1 | Consumer of the concrete ordered-search constants (`TiSdpConsumer`; the conclusions are conditional on SDP feasibility) |
| `HybridQueryCounting` | 1 | Finite-population block counting with bounded coherent query blocks (`FinitePopulationBlock`) |
| `MarkedCollisionQuery` | 1 | Boundary certificates of the marked-collision gadget (`WitnessBoundary`); combinatorial identities and exact small-dimension certificates only, no query lower bound |
| `WeldedTreePath` | 1 | Witness reconstruction on the welded-tree path (`Witness`) |
| `ExplicitQLSQueryToGateGap` | 26 | Explicit high-precision linear-system solutions: query lower bounds from masked degrees, triangular block solutions and progress budgets on fixed-weight graphs; on the upper-bound side the word-level circuits and gate counts of batched lookup, Batcher sorting, prefix scans and paid scans, finite-precision phase readout, and the guarded error ledger of Richardson iteration |
| `QlsParallelDepth` | 86 | Parallel query depth of high-precision quantum linear-system solving: the geometric compensating clock of a segmented history, Bell-bridge contraction, coefficient envelopes and tail bounds of the Fourier-filter LCU, the spectral frame of the masked point walk, ticket clocks and native rational weights, and gate accounting on the physical tape model |
| `SumQLSMinimumEnergyLift` | 22 | Near-minimum-energy lifts of Sum-QLS right-hand sides: row-space projections and spectral-floor equivalences, regularized tail energy, the 3-CNF local Hamiltonian with its rectangular factor, fixed-gate decoding, and a uniform bounded-error decider on encoded inputs |
| `SymmetricQSPNewton` | 1 | A restricted zero-initialized Newton family for symmetric QSP: the exact real rotation product, a sparse Jacobian candidate, scalar Newton contraction and a uniform residual bound |
| `QuasistaticQSP` | 7 | First-order operator-robust QSP under quasi-static drift: the exact three-query replacement error, compilation of arbitrary odd phase tables with the physical pulse budget, the query-count congruence, and the three- and five-query optima |
| `HamTExtension` | 11 | Periodic extension for standard HAM-T access: the Seeley extension operator, Fourier position probabilities on the period-two clock, and the half-open-grid Gram polynomials with the endpoint leverage product |
| `LocalLindbladCircuits` | 1 | Finite time-ordered dilation of time-dependent local Lindblad dynamics: the population ledger and the cutoff constants |
| `BooleanSemiringMatmul` | 1 | A relaxed one-singleton promise family for Boolean semiring matrix multiplication: the exact count of the gap between the strict and the relaxed query model |
| `CouplingQsampleLifting` | 7 | qsample lifting of quantized couplings: a fixed-error counterexample for the reset and cyclic-shift family, the stationary-mass formula, and the necessary order of inverse-minimum-mass prefactors |
| `SinglePairResistance` | 27 | Quantum queries for single-pair effective resistance on bounded-degree expanders: rank-one current witnesses, clipped diffusion, the spectral gap of the explicit MGG expanders, the word-query lower bound and the `13n`-scan upper bound |
| `FiniteFieldZeroSum` | 6 | Finite-field vector zero-sum search: the problem model and threshold bounds, Olson's nonvanishing lemma and ideal-power filtration, EGZ block search, the recursion state machine and a computable selection rule |
| `GibbsParentHamiltonian` | 393 | Spectrum-preserving weight simplification of Gibbs parent Hamiltonians: energy and least positive gap comparisons of the parents under the CKG continuous weight, the DLL time average and their damped forms; finite-word certificates and single-node gaps, collision-face gaps of the three-level fixed projection family, harmonic and finite-node clocks, commuting and genuinely noncommuting Pauli-product models, CAR squared-gradient recovery, slow-subspace leakage and two-qubit cell domination |
| `GibbsParentForm` | 2 | Compatibility names for the finite-index Pauli commutant: `FormAlgebra.PauliCommutantFin` forwards three declarations of the public library, and `FormAlgebra.PauliCommutant` proves that the single-site Pauli commutant is scalar |

The scope of each unit and the boundaries that are not covered are in [docs/formalization.md](docs/formalization.md). `verification/QuantumAlgorithmResearchTests/` holds the strict consumers: independent modules that import the library interfaces and check public theorem types, definitional unfolding and small-instance conclusions. `AxiomAudit.lean` audits the axiom closure of every theorem in the library at compile time; only `propext`, `Classical.choice` and `Quot.sound` are allowed, and any other axiom fails the build.

## Build

```bash
lake exe get_cache   # fetch the prebuilt outputs of the public library and its dependencies
lake build           # build the library and all strict consumers (including the axiom audit)
```

## Optional remote verification

For a small, complete module closure, [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) can run a remote build and independent axiom audit. Follow the [shared guide](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/en/verification.md#remote-verifier) to compare this repository's Qatlib `rev` with the active revision in `/healthz`; submit only when they match. Only `passed` with an actual `AXIOM_AUDIT_OK` diagnostic counts as success. Remote verification does not replace the full build above or this repository's CI.

## Maintenance

This repository is a snapshot of one research line, frozen at the source commit recorded in `NOTICE`, which also lists every change made during the export. The research itself (question cards, research drafts, later increments) continues in the source repository; module paths and namespaces were renamed as described in `NOTICE`, so use that commit when comparing against the source.
