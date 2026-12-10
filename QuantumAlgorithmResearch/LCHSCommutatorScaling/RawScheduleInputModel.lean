import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackCompareModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssemblyModel
set_option backward.isDefEq.respectTransparency false
/-! Structural input codec and primitive framing fragments for the complete
raw-schedule producer. Codecs specify external data, not free runtime conversion. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

def rawScheduleZNumEncoding : ZNum → List Bool
  | .zero => [false]
  | .pos p => false :: posNumLSBBits p
  | .neg p => true :: posNumLSBBits p

def rawScheduleStructuralInputs (A Ω T E Z : BinaryRationalInput) :
    Fin 10 → List Bool :=
  ![rawScheduleZNumEncoding A.numerator, posNumLSBBits A.denominator,
    rawScheduleZNumEncoding Ω.numerator, posNumLSBBits Ω.denominator,
    rawScheduleZNumEncoding T.numerator, posNumLSBBits T.denominator,
    rawScheduleZNumEncoding E.numerator, posNumLSBBits E.denominator,
    rawScheduleZNumEncoding Z.numerator, posNumLSBBits Z.denominator]

def rawScheduleFrame (xs : List Bool) : List Bool :=
  xs.flatMap (fun b => [true,b]) ++ [false]

def rawScheduleInputStream (A Ω T E Z : BinaryRationalInput) : List Bool :=
  (List.ofFn (rawScheduleStructuralInputs A Ω T E Z)).flatMap rawScheduleFrame

def rawScheduleSignedEncoding (z : ℤ) : List Bool :=
  decide (z < 0) :: z.natAbs.bits

def rawScheduleOutputStream (r : RawGeneratedSchedule) : List Bool :=
  (r.integers.map rawScheduleSignedEncoding).flatMap rawScheduleFrame

/-- Empty a physical tape by repeated pops. -/
def rawScheduleClearProgram : Fin 2 → BitStackInstruction 2 1 :=
  ![.pop 0 1 0 0, .halt]

/-- Move and reverse, preserving an arbitrary pre-existing destination suffix. -/
def rawScheduleReverseProgram : Fin 4 → BitStackInstruction 4 2 :=
  ![.pop 0 3 1 2, .push 1 false 0, .push 1 true 0, .halt]

/-- Drop one physical header bit; empty input is also defined. -/
def rawScheduleDropProgram : Fin 2 → BitStackInstruction 2 1 :=
  ![.pop 0 1 1 1, .halt]

/-- A fixed literal bit is a primitive push, followed by a real halt. -/
def rawSchedulePushProgram (b : Bool) : Fin 2 → BitStackInstruction 2 1 :=
  ![.push 0 b 1, .halt]

/-- Parse one delimited field from stream 0 via reversed scratch 1 to field 2.
State 7 is the successful halt; state 8 is a sink for absent tags or data bits.
No decoded length or integer is supplied to the runtime. -/
def rawScheduleParseFieldProgram : Fin 9 → BitStackInstruction 9 3 :=
  ![.pop 0 8 4 1, .pop 0 8 2 3,
    .push 1 false 0, .push 1 true 0,
    .pop 1 7 5 6, .push 2 false 4, .push 2 true 4,
    .halt, .pop 0 8 8 8]

/-- Consume one signed output from source 0 and prepend the reverse of its
framing to output 1. Every pushed tag and data bit is a literal in control. -/
def rawScheduleSerializeFieldProgram : Fin 7 → BitStackInstruction 7 2 :=
  ![.pop 0 5 1 2, .push 1 true 3, .push 1 true 4,
    .push 1 false 0, .push 1 true 0, .push 1 false 6, .halt]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
