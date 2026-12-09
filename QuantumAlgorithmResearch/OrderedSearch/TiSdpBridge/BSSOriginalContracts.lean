/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Qatlib.Concepts.OrderedOracle.TiSdpBridge.OrderedSearchInstance
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

set_option autoImplicit false
namespace QuantumAlgorithmResearch.OrderedSearch.TiSdpBridge
open Qatlib
open QuantumAlgorithmResearch.OrderedSearch.TiSdpBridge Qatlib.Concepts.OrderedOracle.TiSdpBridge

def ospInvariantFamilyLegacy (n : ℕ) [NeZero n]
    (M : Fin (2 * n) → ℕ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (N : ℕ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (Γ : Fin n → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) : Prop :=
  (∀ i t x x', M i t (finShiftEquiv (2 * n) x) (finShiftEquiv (2 * n) x')
      = M (finShiftEquiv (2 * n) i) t x x') ∧
  (∀ t x x', N t (finShiftEquiv (2 * n) x) (finShiftEquiv (2 * n) x') = N t x x') ∧
  (∀ y x x', Γ y (finShiftEquiv (2 * n) x) (finShiftEquiv (2 * n) x')
      = Γ ((finShiftEquiv n).symm y) x x')

def Corollary20InvariantSolutionsLegacy : Prop :=
  ∀ (n k : ℕ) [NeZero n] (ε : ℝ),
    bssFeasible (m := 2 * n) (X := Fin (2 * n)) (Y := Fin n) (ospBit n) (ospFun n) k ε →
    ∃ M : Fin (2 * n) → ℕ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ,
    ∃ N : ℕ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ,
    ∃ Γ : Fin n → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ,
      ospInvariantFamilyLegacy n M N Γ ∧
        bssFamilyFeasible (m := 2 * n) (X := Fin (2 * n)) (Y := Fin n)
          (ospBit n) (ospFun n) k ε M N Γ

end QuantumAlgorithmResearch.OrderedSearch.TiSdpBridge
