module

public import QuantumAlgorithmResearch.MultivarNorm.JointCircuitData
public import QuantumAlgorithmResearch.MultivarNorm.JointMemoryData
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra

/-! # A rational, noncommutative quadratic certificate

The three response coordinates are root, x-tail and y-tail. The original
joint block has one external identity channel; no saved banks are inputs.
-/
noncomputable section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

abbrev QuadraticPort := Fin 3 ⊕ Unit
abbrev QuadraticAux := QuadraticPort ⊕ QuadraticPort
abbrev QuadraticMemory := PackingMemoryAux QuadraticAux (Fin 3)
abbrev QuadraticWorkspace := QuadraticMemory ⊕ QuadraticMemory

-- Named instances keep repeated nested register synthesis below Lean's size limit.
instance quadraticPortDecidableEq : DecidableEq QuadraticPort := inferInstance
instance quadraticAuxDecidableEq : DecidableEq QuadraticAux := inferInstance
instance quadraticMemoryDecidableEq : DecidableEq QuadraticMemory := inferInstance
instance quadraticWorkspaceDecidableEq : DecidableEq QuadraticWorkspace := inferInstance

/-- The transfer kills the root coordinate after each queried letter. -/
def quadraticA : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,0; 0,1/2,0; 0,0,1/2]
def quadraticB : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1/4,0,0]
def quadraticC : Fin 3 → ℂ := ![1/4,0,0]

/-- The leading-letter row distinguishes xy from yx. -/
def quadraticF : Bool → Matrix (Fin 3) (Fin 3) ℂ
  | false => !![0,0,1; 1,0,0; 0,0,0]
  | true => !![0,2,0; 0,0,0; 1,0,0]

/-- The complete response, not merely a truncation of the desired output. -/
def quadraticH : List Bool → EuclideanSpace ℂ (Fin 3)
  | [] => quadraticB
  | [false] => WithLp.toLp 2 ![0,1/8,0]
  | [true] => WithLp.toLp 2 ![0,0,1/8]
  | _ => 0

/-- q = 1/4 + xy/32 + yx/16, with genuine finite word support. -/
noncomputable def quadraticPoly : NCPoly Bool :=
  Finsupp.single [] (1/4) + Finsupp.single [false,true] (1/32) +
    Finsupp.single [true,false] (1/16)

/-- The explicit target preserves matrix product order. -/
def quadraticTarget {S : Type} [Fintype S] [DecidableEq S]
    (A : Bool → Matrix S S ℂ) : Matrix S S ℂ :=
  (1/4 : ℂ) • 1 + (1/32 : ℂ) • (A false * A true) +
    (1/16 : ℂ) • (A true * A false)

/-- Canonical known input and output frame in the original eight-dimensional auxiliary. -/
noncomputable def quadraticFrame : Matrix QuadraticAux QuadraticPort ℂ :=
  oneQueryClean (1 : Matrix QuadraticPort QuadraticPort ℂ)

/-- This actual word constructs its banks from the single original identity channel. -/
noncomputable def quadraticWord {S : Type} [Fintype S] [DecidableEq S]
    (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) :=
  packingFeedbackWord (S := S) (packingMemoryWork (Fin 3) quadraticFrame)
    (packingMemorySaved (Fin 3) quadraticFrame) quadraticH 2 D P

/-- Final selected signal frame, independent of the matrix tuple and its completion. -/
noncomputable def quadraticExternal {S : Type} [Fintype S] [DecidableEq S] :=
  packingExternalFrame (S := S) (packingMemoryWork (Fin 3) quadraticFrame)

/-- The same original raw query, with memory and the one-query copy layer. -/
noncomputable def quadraticRaw {S : Type} [_unusedFintypeS : Fintype S] [_unusedDecidableEqS : DecidableEq S]
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ) :=
  oneQuerySignalRaw (packingMemoryRaw (Unit ⊕ Fin 3) U)

/-- A concrete noncommuting, rational tuple with a nonempty physical realization. -/
def quadraticTuple : Bool → Matrix (Fin 2) (Fin 2) ℂ
  | false => !![0,1/4; 0,0]
  | true => !![0,0; 1/4,0]

end QuantumAlgorithmResearch.MultivarNorm

end
