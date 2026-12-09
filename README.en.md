# QuantumAlgorithmResearch

Lean 4 formalization of the general quantum algorithm research line; the current contents cover quantum amplitude estimation and search. This repository is a public snapshot exported from the QuantumAtlas open-question research repository: it contains only Lean sources, strict consumers and a short formalization note — no question cards, research drafts or internal review records.

- Package: `QuantumAlgorithmResearch`; test library: `QuantumAlgorithmResearchTests`.
- Toolchain: `leanprover/lean4:v4.35.0`, `autoImplicit = false`.
- Dependency: the public [`qatlib`](https://github.com/quantum-atlas-ai/qatlib) library pinned at `724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7` (with its transitive dependencies Mathlib, Physlib, …). No private dependency.
- License: Apache-2.0; provenance and the exact export changes are in [NOTICE](NOTICE).

## Contents

201 library modules and 107 strict consumers, organized by research unit:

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
