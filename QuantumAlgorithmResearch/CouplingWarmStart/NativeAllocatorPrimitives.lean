import Qatlib.Concepts.MatrixAccess.MatrixBackend.LifoAllocator
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription

/-! Shared event and bill primitives for the executable allocator bridge.
The larger native-costed instrument has its own historical implementation;
this narrow module keeps the allocator consumer independent of that graph
compiler while preserving the same event accounting contract. -/

namespace QuantumAlgorithm.CouplingWarmStart

open Qatlib.Concepts.GateVocabulary.FiniteGateDescription

set_option autoImplicit false

/-- Compatibility bridge to the accepted upstream implementation. -/
abbrev HCNativeEvent := Qatlib.Concepts.MatrixAccess.MatrixBackend.LifoAllocator.HCNativeEvent

/-- Compatibility bridge to the accepted upstream implementation. -/
abbrev HCNativeBill := Qatlib.Concepts.MatrixAccess.MatrixBackend.LifoAllocator.HCNativeBill

def nativeBillZero : HCNativeBill := ⟨0, 0, 0, 0, 0, 0, 0⟩

def nativeBillThen (a b : HCNativeBill) : HCNativeBill :=
  ⟨a.gates + b.gates, a.zeros + b.zeros, a.measurements + b.measurements,
    a.discards + b.discards, a.net + b.net, min a.low (a.net + b.low),
    max a.high (a.net + b.high)⟩

def nativeEventBill : HCNativeEvent → HCNativeBill
  | .zero _ => ⟨0, 1, 0, 0, 1, 0, 1⟩
  | .gate _ => ⟨1, 0, 0, 0, 0, 0, 0⟩
  | .measure _ _ => ⟨0, 0, 1, 0, 0, 0, 0⟩
  | .discard _ => ⟨0, 0, 0, 1, -1, -1, 0⟩

/-- Compatibility bridge to the accepted upstream implementation. -/
abbrev hcNativeBill := Qatlib.Concepts.MatrixAccess.MatrixBackend.LifoAllocator.hcNativeBill

end QuantumAlgorithm.CouplingWarmStart
