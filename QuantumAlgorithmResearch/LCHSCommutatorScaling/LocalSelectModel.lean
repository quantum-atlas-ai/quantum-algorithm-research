import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalLabelModel
import Qatlib.Concepts.RandCompile.ReferenceModel.LocalPauliEvolution
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.PauliClifford.ExactRank.MatrixTensor
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.RandCompile.ReferenceModel

/-! Finite local SELECT descriptions. A Pauli instruction contains two fixed
label controls and one data-wire index; its table has exactly eight basis states.
A phase instruction stores three rationals and acts only on the two label bits.
No data-register matrix is supplied as a local instruction. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix

/-- The established Pauli tensor product, before the binary-to-Fin relabeling. -/
noncomputable def regPauliString (n : ℕ) (p : Fin n → Fin 4) :
    Matrix (Reg n) (Reg n) ℂ := pauliProductDensity (fun i => localPauliMatrix (p i))

def rationalPauliTable (p : Fin 4) : Matrix Bool Bool GaussianRat := fun x y =>
  if p = 0 then (if x = y then (1, 0) else (0, 0))
  else if p = 1 then (if x = y then (0, 0) else (1, 0))
  else if p = 2 then (if x = y then (0, 0) else if x then (0, 1) else (0, -1))
  else (if x = y then (if x then (-1, 0) else (1, 0)) else (0, 0))

def rationalControlledPauliTable (j : Fin 2) (p : Fin 4) :
    Matrix (Reg 2 × Bool) (Reg 2 × Bool) GaussianRat := fun x y =>
  if x.1 = y.1 then
    if x.1 = explicitThreeLabelCode (some j) then rationalPauliTable p x.2 y.2
    else if x.2 = y.2 then (1, 0) else (0, 0)
  else (0, 0)

def rationalRealSignPhase (x : ℚ) : GaussianRat :=
  if x < 0 then (-1, 0) else (1, 0)

def rationalImagSignPhase (x : ℚ) : GaussianRat :=
  if x = 0 then (1, 0) else if x < 0 then (0, -1) else (0, 1)

def rationalSelectPhaseTable (c h d : ℚ) : Matrix (Reg 2) (Reg 2) GaussianRat :=
  fun x y => if x = y then
    if x = explicitThreeLabelCode none then rationalRealSignPhase c
    else if x = explicitThreeLabelCode (some 0) then rationalImagSignPhase h
    else if x = explicitThreeLabelCode (some 1) then rationalRealSignPhase d
    else (1, 0)
  else (0, 0)

inductive LocalSelectCode (n : ℕ) where
  | pauli : Fin 2 → Fin n → Fin 4 → LocalSelectCode n
  | phase : ℚ → ℚ → ℚ → LocalSelectCode n
  deriving DecidableEq

/-- Interpret the small table and require equality at every untouched data wire. -/
noncomputable def localSelectMatrix {n : ℕ} : LocalSelectCode n →
    Matrix (Reg 2 × Reg n) (Reg 2 × Reg n) ℂ
  | .pauli j w p => fun x y =>
      if ∀ i : Fin n, i ≠ w → x.2 i = y.2 i then
        gaussianRatComplex (rationalControlledPauliTable j p (x.1, x.2 w) (y.1, y.2 w))
      else 0
  | .phase c h d => fun x y =>
      if x.2 = y.2 then gaussianRatComplex (rationalSelectPhaseTable c h d x.1 y.1) else 0

def localPauliSelectCodes (n : ℕ) (p q : Fin n → Fin 4) (c h d : ℚ) :
    List (LocalSelectCode n) :=
  List.ofFn (fun i : Fin n => .pauli 0 i (p i)) ++
  List.ofFn (fun i : Fin n => .pauli 1 i (q i)) ++ [.phase c h d]

noncomputable def localSelectCircuit {n : ℕ} (codes : List (LocalSelectCode n)) :
    Circuit (Reg 2 × Reg n) := codes.map (fun g => .gate (localSelectMatrix g))

def localLabelDataCode (n : ℕ) : Option (Fin 2) × Reg n → Reg 2 × Reg n :=
  fun x => (explicitThreeLabelCode x.1, x.2)

noncomputable def localLabelDataPadding (n : ℕ) :
    Matrix (Reg 2 × Reg n) (Option (Fin 2) × Reg n) ℂ :=
  fun x y => if x = localLabelDataCode n y then 1 else 0

end QuantumAlgorithmResearch.LCHSCommutatorScaling
