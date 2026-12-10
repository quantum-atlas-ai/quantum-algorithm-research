module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialRegisterData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarAssemblyData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeEmitData
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # One finite record supplies all auxiliary numerical and grade gates -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

structure BinomialProgramPacket where
  grid : ℕ
  oracleScalar : BinomialScalarPacket
  couplingScalar : BinomialScalarPacket
  rotationScalar : BinomialScalarPacket
  grade0 : Bool
  grade1 : Bool
  deriving DecidableEq, Repr

/-- The three root computations are saved once; interpretation never recomputes them. -/
def binomialProgramPacket (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) : BinomialProgramPacket :=
  let N := binomialScalarPrecisionGrid η
  ⟨N, binomialRationalPacket u N, binomialRationalPacket (binomialRationalCoupling t d) N,
    binomialRationalPacket (t,0) N, binomialGradeEnabled t u 0, binomialGradeEnabled t u 1⟩

def BinomialProgramPacket.bits (p : BinomialProgramPacket) : ℕ :=
  p.grid.size+p.oracleScalar.bits+p.couplingScalar.bits+p.rotationScalar.bits+2

noncomputable def binomialPacketScalarGate (p : BinomialScalarPacket) : Matrix (Fin 2) (Fin 2) ℂ :=
  let v := p.decode
  !![rationalBinomialComplex (v.1,v.2.1),(v.2.2 : ℂ); (v.2.2 : ℂ),rationalBinomialComplex (-v.1,v.2.1)]

noncomputable def binomialPacketRotation (p : BinomialScalarPacket) : Matrix (Fin 2) (Fin 2) ℂ :=
  let v := p.decode
  !![(v.2.2 : ℂ),(v.1 : ℂ); (v.1 : ℂ),-(v.2.2 : ℂ)]

/-- A straight-line interpretation of stored integers, with no square root or basis choice. -/
noncomputable def binomialPacketNumericalGate (p : BinomialProgramPacket) :
    Matrix QuadraticWorkspace QuadraticWorkspace ℂ :=
  let R := binomialPacketRotation p.rotationScalar
  let L := binomialFrameExtension (binomialPlaneFrame false) R
  let M := binomialMiddlePermutation * binomialFrameExtension (binomialPlaneFrame false)
    (binomialPacketScalarGate p.couplingScalar)
  let T := binomialFrameExtension (binomialPlaneFrame true) R
  let V := Qatlib.Foundations.PureStateMath.BornBridge.relabelGate binomialDilationEquiv.symm
    (Matrix.fromBlocks (binomialPacketScalarGate p.oracleScalar) 0 0
      (Matrix.fromBlocks (L*M*T) 0 0 (!![0,1; 1,0] : Matrix (Fin 2) (Fin 2) ℂ)))
  binomialFrameExtension binomialDoubleFrame V

def binomialPacketGrade (p : BinomialProgramPacket) (s : Fin 2) :
    Equiv.Perm QuadraticWorkspace :=
  if (if s=0 then p.grade0 else p.grade1) then
    let i : Fin 3 := if s=0 then 1 else 0
    Equiv.swap (binomialActiveAddress i) (binomialSavedAddress i)
  else Equiv.refl _

noncomputable def binomialPacketStep {S : Type} [_unusedFintypeS : Fintype S] [DecidableEq S]
    (p : BinomialProgramPacket) (s : Fin 2) : List (AdjointStep (QuadraticWorkspace × S)) :=
  let G := Matrix.kronecker (Qatlib.Foundations.PureStateMath.permMatrix (binomialPacketGrade p s)) (1 : Matrix S S ℂ)
  [.gate G,.forward,.gate G,.backward,.gate G]

noncomputable def binomialPacketWord {S : Type} [Fintype S] [DecidableEq S]
    (p : BinomialProgramPacket) : List (AdjointStep (QuadraticWorkspace × S)) :=
  feedbackExpandWord (oneQuerySignalWord (binomialPacketNumericalGate p) 1)
    (binomialPacketStep p 1 ++ binomialPacketStep p 0 ++ [.forward])

structure BinomialTargetPacket where
  beta : ℚ
  program : BinomialProgramPacket
  deriving DecidableEq, Repr

/-- Finite coefficients and tolerances produce a self-contained numerical program record. -/
def binomialTargetPacket (d z : ℚ × ℚ) (τ η : ℚ) : BinomialTargetPacket :=
  let β := rationalBinomialComplexScale d z τ
  let t := rationalBinomialComplexAmplitude d z τ
  let u := rationalBinomialComplexInternal d z τ
  ⟨β, binomialProgramPacket t (d.1/β,d.2/β) u η⟩

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm


/-- Binary magnitude widths plus one numerator sign bit; no format delimiters. -/
def binomialRatPayload (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size + 1

/-- The six original rational inputs, before certificate normalization. -/
def binomialTargetInputBits (d z : ℚ × ℚ) (τ η : ℚ) : ℕ :=
  binomialRatPayload d.1 + binomialRatPayload d.2 +
  binomialRatPayload z.1 + binomialRatPayload z.2 +
  binomialRatPayload τ + binomialRatPayload η

/-- Include the saved normalization, which is deliberately absent from program.bits. -/
def BinomialTargetPacket.bits (p : BinomialTargetPacket) : ℕ :=
  binomialRatPayload p.beta + p.program.bits

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- A lower root and the trials actually executed to produce it. -/
def binomialSqrtDownTraced (q : ℚ) (N : ℕ) : ℚ × List BinomialSqrtTrial :=
  let run := binomialBinarySqrt ⌊q*(N : ℚ)^2⌋₊
  ((run.1 : ℚ)/N, run.2)

def binomialComplexUpperTraced (c : ℚ × ℚ) (ε : ℚ) : ℚ × List BinomialSqrtTrial :=
  let s := rationalBinomialComplexSize c
  let N := rationalBinomialGrid ε
  let run := binomialSqrtDownTraced (rationalBinomialComplexSquare c/s^2) N
  (s*(run.1+1/(N : ℚ)), run.2)

def binomialRationalPacketTraced (c : ℚ × ℚ) (N : ℕ) :
    BinomialScalarPacket × List BinomialSqrtTrial :=
  binomialIntegerPacketBinary (c.1.num*c.2.den) (c.2.num*c.1.den) (c.1.den*c.2.den) N

/-- Each of the three scalar roots is evaluated once and its actual trace retained. -/
def binomialProgramPacketTraced (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    BinomialProgramPacket × List (List BinomialSqrtTrial) :=
  let N := binomialScalarPrecisionGrid η
  let U := binomialRationalPacketTraced u N
  let A := binomialRationalPacketTraced (binomialRationalCoupling t d) N
  let T := binomialRationalPacketTraced (t,0) N
  (⟨N,U.1,A.1,T.1,binomialGradeEnabled t u 0,binomialGradeEnabled t u 1⟩, [U.2,A.2,T.2])

/-- Six root invocations, with explicit sharing of both norm bounds, beta and amplitude.
No source-root work is hidden in a call to the old target producer. -/
def binomialTargetPacketTraced (d z : ℚ × ℚ) (τ η : ℚ) :
    BinomialTargetPacket × List (List BinomialSqrtTrial) :=
  let ε := rationalBinomialComplexSlack τ
  let D := binomialComplexUpperTraced d ε
  let Z := binomialComplexUpperTraced z ε
  let β := rationalBinomialScale D.1 Z.1 ε
  let T := binomialSqrtDownTraced (1-|D.1|/β) (rationalBinomialGrid ε)
  let a := 2*β*T.1^2
  let u : ℚ × ℚ := (z.1/a,z.2/a)
  let P := binomialProgramPacketTraced T.1 (d.1/β,d.2/β) u η
  (⟨β,P.1⟩,[D.2,Z.2,T.2]++P.2)

/-- Digital payload of one trial, excluding list/object/length headers. -/
def BinomialSqrtTrial.bits (t : BinomialSqrtTrial) : ℕ :=
  t.bit.size+t.candidate.size+t.square.size

def binomialTraceSteps (traces : List (List BinomialSqrtTrial)) : ℕ :=
  (traces.map List.length).sum

def binomialTraceBits (traces : List (List BinomialSqrtTrial)) : ℕ :=
  (traces.map (fun xs => (xs.map BinomialSqrtTrial.bits).sum)).sum

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Actual scheduled Boolean gates in the trial multiplications, not total runtime. -/
def binomialSquareWork (traces : List (List BinomialSqrtTrial)) : ℕ :=
  (traces.map (fun xs => (xs.map (fun t => 11*t.candidate.size^2)).sum)).sum

def binomialSqrtDownBitSquares (q : ℚ) (N : ℕ) : (ℚ × List BinomialSqrtTrial) × ℕ :=
  let r := binomialBinarySqrtBitSquares ⌊q*(N : ℚ)^2⌋₊
  (((r.1.1 : ℚ)/N,r.1.2),r.2)

def binomialComplexUpperBitSquares (c : ℚ × ℚ) (ε : ℚ) : (ℚ × List BinomialSqrtTrial) × ℕ :=
  let s := rationalBinomialComplexSize c
  let N := rationalBinomialGrid ε
  let r := binomialSqrtDownBitSquares (rationalBinomialComplexSquare c/s^2) N
  ((s*(r.1.1+1/(N : ℚ)),r.1.2),r.2)

def binomialIntegerPacketBitSquares (A B : ℤ) (D N : ℕ) :
    (BinomialScalarPacket × List BinomialSqrtTrial) × ℕ :=
  let r := binomialBinarySqrtBitSquares
    ⌊(1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2⌋₊
  let k : ℤ := r.1.1
  let v : ℤ := (N+k)*D
  let w : ℤ := (A^2+B^2)*N^2
  ((⟨2*(N+k)*A*N*D,2*(N+k)*B*N*D,v^2-w,v^2+w⟩,r.1.2),r.2)

def binomialRationalPacketBitSquares (c : ℚ × ℚ) (N : ℕ) :
    (BinomialScalarPacket × List BinomialSqrtTrial) × ℕ :=
  binomialIntegerPacketBitSquares (c.1.num*c.2.den) (c.2.num*c.1.den) (c.1.den*c.2.den) N

def binomialProgramPacketBitSquares (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    (BinomialProgramPacket × List (List BinomialSqrtTrial)) × ℕ :=
  let N := binomialScalarPrecisionGrid η
  let U := binomialRationalPacketBitSquares u N
  let A := binomialRationalPacketBitSquares (binomialRationalCoupling t d) N
  let T := binomialRationalPacketBitSquares (t,0) N
  ((⟨N,U.1.1,A.1.1,T.1.1,binomialGradeEnabled t u 0,binomialGradeEnabled t u 1⟩,
    [U.1.2,A.1.2,T.1.2]),U.2+A.2+T.2)

/-- Boolean multiplication produces each root trial square; other arithmetic is unchanged. -/
def binomialTargetPacketBitSquares (d z : ℚ × ℚ) (τ η : ℚ) :
    (BinomialTargetPacket × List (List BinomialSqrtTrial)) × ℕ :=
  let ε := rationalBinomialComplexSlack τ
  let D := binomialComplexUpperBitSquares d ε
  let Z := binomialComplexUpperBitSquares z ε
  let β := rationalBinomialScale D.1.1 Z.1.1 ε
  let T := binomialSqrtDownBitSquares (1-|D.1.1|/β) (rationalBinomialGrid ε)
  let a := 2*β*T.1.1^2
  let P := binomialProgramPacketBitSquares T.1.1 (d.1/β,d.2/β) (z.1/a,z.2/a) η
  ((⟨β,P.1.1⟩,[D.1.2,Z.1.2,T.1.2]++P.1.2),D.2+Z.2+T.2+P.2)

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- A complete run has root-input bit width equal to its actual trial-list length. -/
def binomialArithmeticWork (traces : List (List BinomialSqrtTrial)) : ℕ :=
  (traces.map (fun xs => (xs.map (BinomialSqrtTrial.arithmeticGates xs.length)).sum)).sum

def binomialSqrtDownBitArithmetic (q : ℚ) (N : ℕ) : (ℚ × List BinomialSqrtTrial) × ℕ :=
  let r := binomialBinarySqrtBitArithmetic ⌊q*(N : ℚ)^2⌋₊
  (((r.1.1 : ℚ)/N,r.1.2),r.2)

def binomialComplexUpperBitArithmetic (c : ℚ × ℚ) (ε : ℚ) : (ℚ × List BinomialSqrtTrial) × ℕ :=
  let s := rationalBinomialComplexSize c
  let N := rationalBinomialGrid ε
  let r := binomialSqrtDownBitArithmetic (rationalBinomialComplexSquare c/s^2) N
  ((s*(r.1.1+1/(N : ℚ)),r.1.2),r.2)

def binomialIntegerPacketBitArithmetic (A B : ℤ) (D N : ℕ) :
    (BinomialScalarPacket × List BinomialSqrtTrial) × ℕ :=
  let r := binomialBinarySqrtBitArithmetic
    ⌊(1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2⌋₊
  let k : ℤ := r.1.1
  let v : ℤ := (N+k)*D
  let w : ℤ := (A^2+B^2)*N^2
  ((⟨2*(N+k)*A*N*D,2*(N+k)*B*N*D,v^2-w,v^2+w⟩,r.1.2),r.2)

def binomialRationalPacketBitArithmetic (c : ℚ × ℚ) (N : ℕ) :
    (BinomialScalarPacket × List BinomialSqrtTrial) × ℕ :=
  binomialIntegerPacketBitArithmetic (c.1.num*c.2.den) (c.2.num*c.1.den) (c.1.den*c.2.den) N

def binomialProgramPacketBitArithmetic (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    (BinomialProgramPacket × List (List BinomialSqrtTrial)) × ℕ :=
  let N := binomialScalarPrecisionGrid η
  let U := binomialRationalPacketBitArithmetic u N
  let A := binomialRationalPacketBitArithmetic (binomialRationalCoupling t d) N
  let T := binomialRationalPacketBitArithmetic (t,0) N
  ((⟨N,U.1.1,A.1.1,T.1.1,binomialGradeEnabled t u 0,binomialGradeEnabled t u 1⟩,
    [U.1.2,A.1.2,T.1.2]),U.2+A.2+T.2)

/-- All trial candidates, squares and decisions flow from the Boolean arithmetic backend. -/
def binomialTargetPacketBitArithmetic (d z : ℚ × ℚ) (τ η : ℚ) :
    (BinomialTargetPacket × List (List BinomialSqrtTrial)) × ℕ :=
  let ε := rationalBinomialComplexSlack τ
  let D := binomialComplexUpperBitArithmetic d ε
  let Z := binomialComplexUpperBitArithmetic z ε
  let β := rationalBinomialScale D.1.1 Z.1.1 ε
  let T := binomialSqrtDownBitArithmetic (1-|D.1.1|/β) (rationalBinomialGrid ε)
  let a := 2*β*T.1.1^2
  let P := binomialProgramPacketBitArithmetic T.1.1 (d.1/β,d.2/β) (z.1/a,z.2/a) η
  ((⟨β,P.1.1⟩,[D.1.2,Z.1.2,T.1.2]++P.1.2),D.2+Z.2+T.2+P.2)

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

def binomialSqrtDownRegisters (q : ℚ) (N : ℕ) : (ℚ × List BinomialSqrtTrial) × ℕ :=
  let r := binomialRegisterRoot ⌊q*(N : ℚ)^2⌋₊
  (((r.1.1 : ℚ)/N,r.1.2),r.2)

def binomialComplexUpperRegisters (c : ℚ × ℚ) (ε : ℚ) : (ℚ × List BinomialSqrtTrial) × ℕ :=
  let s := rationalBinomialComplexSize c
  let N := rationalBinomialGrid ε
  let r := binomialSqrtDownRegisters (rationalBinomialComplexSquare c/s^2) N
  ((s*(r.1.1+1/(N : ℚ)),r.1.2),r.2)

def binomialIntegerPacketRegisters (A B : ℤ) (D N : ℕ) :
    (BinomialScalarPacket × List BinomialSqrtTrial) × ℕ :=
  let r := binomialRegisterRoot
    ⌊(1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2⌋₊
  let k : ℤ := r.1.1
  let v : ℤ := (N+k)*D
  let w : ℤ := (A^2+B^2)*N^2
  ((⟨2*(N+k)*A*N*D,2*(N+k)*B*N*D,v^2-w,v^2+w⟩,r.1.2),r.2)

def binomialRationalPacketRegisters (c : ℚ × ℚ) (N : ℕ) :
    (BinomialScalarPacket × List BinomialSqrtTrial) × ℕ :=
  binomialIntegerPacketRegisters (c.1.num*c.2.den) (c.2.num*c.1.den) (c.1.den*c.2.den) N

def binomialProgramPacketRegisters (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    (BinomialProgramPacket × List (List BinomialSqrtTrial)) × ℕ :=
  let N := binomialScalarPrecisionGrid η
  let U := binomialRationalPacketRegisters u N
  let A := binomialRationalPacketRegisters (binomialRationalCoupling t d) N
  let T := binomialRationalPacketRegisters (t,0) N
  ((⟨N,U.1.1,A.1.1,T.1.1,binomialGradeEnabled t u 0,binomialGradeEnabled t u 1⟩,
    [U.1.2,A.1.2,T.1.2]),U.2+A.2+T.2)

/-- Every root remains in bit-list registers internally; only its boundary is decoded. -/
def binomialTargetPacketRegisters (d z : ℚ × ℚ) (τ η : ℚ) :
    (BinomialTargetPacket × List (List BinomialSqrtTrial)) × ℕ :=
  let ε := rationalBinomialComplexSlack τ
  let D := binomialComplexUpperRegisters d ε
  let Z := binomialComplexUpperRegisters z ε
  let β := rationalBinomialScale D.1.1 Z.1.1 ε
  let T := binomialSqrtDownRegisters (1-|D.1.1|/β) (rationalBinomialGrid ε)
  let a := 2*β*T.1.1^2
  let P := binomialProgramPacketRegisters T.1.1 (d.1/β,d.2/β) (z.1/a,z.2/a) η
  ((⟨β,P.1.1⟩,[D.1.2,Z.1.2,T.1.2]++P.1.2),D.2+Z.2+T.2+P.2)

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Rational value whose natural floor supplies one norm-bound root. -/
def binomialNormFloorInput (c : ℚ × ℚ) (N : ℕ) : ℚ :=
  rationalBinomialComplexSquare c/rationalBinomialComplexSize c^2*(N : ℚ)^2

/-- Rational value whose natural floor supplies one scalar-packet root. -/
def binomialScalarFloorInput (c : ℚ × ℚ) (N : ℕ) : ℚ :=
  (1-rationalBinomialComplexSquare c)*(N : ℚ)^2

/-- The six floor operands, in execution order; the actual producer ledger is proved separately. -/
def binomialTargetFloorInputs (d z : ℚ × ℚ) (τ η : ℚ) : List ℚ :=
  let ε := rationalBinomialComplexSlack τ
  let N := rationalBinomialGrid ε
  let M := binomialScalarPrecisionGrid η
  let β := rationalBinomialComplexScale d z τ
  let t := rationalBinomialComplexAmplitude d z τ
  let u := rationalBinomialComplexInternal d z τ
  let δ := (d.1/β,d.2/β)
  [binomialNormFloorInput d N,binomialNormFloorInput z N,
    (1-|rationalBinomialComplexUpper d ε|/β)*(N : ℚ)^2,
    binomialScalarFloorInput u M,binomialScalarFloorInput (binomialRationalCoupling t δ) M,
    binomialScalarFloorInput (t,0) M]

end QuantumAlgorithmResearch.MultivarNorm
