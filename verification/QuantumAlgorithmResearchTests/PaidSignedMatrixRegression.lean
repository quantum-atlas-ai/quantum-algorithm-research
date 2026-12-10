import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSignedMatrix
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (b : Bool) (A : MatrixCodec.Matrix) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSignedMatrix.program
  (TM2.init PaidSignedMatrix.rawSlot ([b]++MatrixCodec.encode A).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidSignedMatrix.outputSlot
   (MatrixCodec.encode (RedundantPellSelection.signed b A)).reverse⟩
  (100000*(1+([b]++MatrixCodec.encode A).length)^2) :=
 PaidSignedMatrix.source_exec b A

-- One fixed machine precedes both runtime signs and every unreduced matrix.
example :
 ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<c ∧
 ∀ (b : Bool) (A : MatrixCodec.Matrix),
 Runs M ([b]++MatrixCodec.encode A) (MatrixCodec.encode (RedundantPellSelection.signed b A))
  (c*(1+([b]++MatrixCodec.encode A).length)^2) (c*(1+([b]++MatrixCodec.encode A).length)^2) :=
 PaidSignedMatrix.raw_signed

example (word : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSignedMatrix.program
 ⟨some .inspect,default,PaidSignedMatrix.state [] (false::word) [] [] [] []⟩
 ⟨some (.unchanged 0),default,PaidSignedMatrix.state [] word [] [] [] []⟩
 (20*(1+(false::word).length)^2) := PaidSignedMatrix.inspect_call false word
example (word : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSignedMatrix.program
 ⟨some .inspect,default,PaidSignedMatrix.state [] (true::word) [] [] [] []⟩
 ⟨some (.neg 0 (.read 0 (.read .unary))),default,PaidSignedMatrix.state [] word [] [] [] []⟩
 (20*(1+(true::word).length)^2) := PaidSignedMatrix.inspect_call true word
example (word : Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidSignedMatrix.program
 ⟨some (.unchanged 0),default,PaidSignedMatrix.state [] word [] [] [] []⟩
 ⟨some .done,default,PaidSignedMatrix.state [] [] [] [] [] word.reverse⟩
 (20*(1+word.length)^2) := PaidSignedMatrix.unchanged_call word

private def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt (-2))
private def cancellation : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)
private def sample : MatrixCodec.Matrix := fun _ _=>(negativeDen,cancellation)

-- Only the two numerator fields swap; a negative redundant denominator stays.
example : (RedundantPellSelection.signed true sample 0 0).1.num=(1,3) := rfl
example : (RedundantPellSelection.signed true sample 0 0).1.den=(0,2) := rfl
example : (RedundantPellSelection.signed true sample 0 0).2.num=(1,1) := rfl
example : (RedundantPellSelection.signed false sample 0 0).1.num=(3,1) := rfl
example : (RedundantPellSelection.signed false sample 0 0).1.den=(0,2) := rfl
example (b : Bool) (A : MatrixCodec.Matrix) :
 (MatrixCodec.encode (RedundantPellSelection.signed b A)).length=(MatrixCodec.encode A).length :=
 PaidSignedMatrix.signed_length b A
example : Fintype PaidSignedMatrix.Slot := inferInstance
example : Fintype PaidSignedMatrix.Label := inferInstance
example : Fintype PaidSignedMatrix.Local := inferInstance


-- Literal original certified candidates, with the unsigned matrix word still
-- supplied on the tape. This consumer does not produce it from the index.
example :
 ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),0<c ∧
 ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool),
 Runs M ([b]++MatrixCodec.encode (RedundantGridTable.certifiedTable k i))
  (MatrixCodec.encode (RedundantPellSelection.signed b (RedundantGridTable.certifiedTable k i)))
  (c*(64*RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)+98)^2)
  (c*(64*RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)+98)^2) := by
 obtain ⟨q,c,M,hc,hM⟩:=PaidSignedMatrix.raw_signed
 refine ⟨q,c,M,hc,?_⟩
 intro k i b
 have hl:=MatrixCodec.encode_length (A:=RedundantGridTable.certifiedTable k i)
  (b:=RedundantGridTable.gridPolynomial (PellGateParameters.denominator k))
  (by intro u v; exact RedundantGridTable.certified_bound k i u v)
 have hb:1+([b]++MatrixCodec.encode (RedundantGridTable.certifiedTable k i)).length≤
  64*RedundantGridTable.gridPolynomial (PellGateParameters.denominator k)+98:=by
  simp only [List.length_append,List.length_singleton]
  omega
 have hfee:=Nat.mul_le_mul_left c (Nat.pow_le_pow_left hb 2)
 exact runs_mono (hM b (RedundantGridTable.certifiedTable k i)) hfee hfee
