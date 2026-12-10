import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEParameters
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaBaseState
set_option backward.isDefEq.respectTransparency false
/-!
Actual finite-array data path for the dense rational ODE variant. Parameters
are computed from the original chain arrays, time and tolerance. The small
matrix is materialized once, the Taylor initialization stores signed integer
numerators, and every doubling invokes the same actual stored-state kernel.
The final rational array is emitted from that SAME final state, with exact
time multiplication and no final rounding.

This module only supplies constructors and exact decoding adapters. It does
not take or assert an exponential, ODE accuracy, orthogonality or success law.
It does not transfer the Python sparse Taylor operation count to this dense
Taylor implementation. Empty dimension and zero time are total; the empty
Majorana output is not the separate physical n=0 scalar observable T*I.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEData

open Matrix

abbrev Input := BoundaryMajoranaSparseGenerator.Input

/-- A temporary finite view of the actual stored column generator. -/
def rationalMatrix (chain : Input) :
    Matrix (Fin (2*BoundaryMajoranaSparseGenerator.n chain))
      (Fin (2*BoundaryMajoranaSparseGenerator.n chain)) ℚ :=
  fun i j => BoundaryMajoranaSparseGenerator.tableEntry chain i j

/-- The signed small-time matrix is actually materialized as an Array-backed
Vector of Vectors. No function-valued matrix is stored in a recursive state. -/
def smallTable (chain : Input) (T : ℚ) :
    BoundaryMajoranaTaylorTable.MatrixTable (2*BoundaryMajoranaSparseGenerator.n chain) :=
  let raw := BoundaryMajoranaSparseGenerator.table chain
  let τ := BoundaryMajoranaODEParameters.smallTime chain T
  BoundaryMajoranaTaylorTable.matrixTable
    (τ • BoundaryMajoranaTaylorTable.matrixView raw)

theorem smallTable_view (chain : Input) (T : ℚ) :
    BoundaryMajoranaTaylorTable.matrixView (smallTable chain T) =
      BoundaryMajoranaODEParameters.smallTime chain T • rationalMatrix chain :=
  BoundaryMajoranaTaylorTable.matrixView_table _

/-- Full real matrix equality, preserving the signed time and COLUMN direction. -/
theorem smallTable_real (chain : Input) (T : ℚ) :
    BoundaryMajoranaBaseState.inputRealMatrix (smallTable chain T) =
      (BoundaryMajoranaODEParameters.smallTime chain T : ℝ) •
        BoundaryMajoranaSparseGenerator.realMatrix chain := by
  ext i j
  change (BoundaryMajoranaTaylorTable.matrixView (smallTable chain T) i j : ℝ) = _
  rw [smallTable_view]
  simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, rationalMatrix,
    BoundaryMajoranaSparseGenerator.realMatrix]

theorem source_real (chain : Input) :
    BoundaryMajoranaBaseState.inputRealSource (BoundaryMajoranaSparseGenerator.source chain) =
      BoundaryMajoranaSparseGenerator.realSource chain := rfl

def seed (chain : Input) (T eps : ℚ) :
    BoundaryMajoranaDyadicKernel.State (2*BoundaryMajoranaSparseGenerator.n chain) :=
  BoundaryMajoranaBaseState.produce (smallTable chain T)
    (BoundaryMajoranaSparseGenerator.source chain)
    (BoundaryMajoranaODEParameters.precision chain T eps)

def actualState (chain : Input) (T eps : ℚ) :
    BoundaryMajoranaDyadicKernel.State (2*BoundaryMajoranaSparseGenerator.n chain) :=
  BoundaryMajoranaODEBootstrap.run (BoundaryMajoranaODEParameters.precision chain T eps)
    (seed chain T eps) (BoundaryMajoranaODEParameters.k chain T)

/-- Exact finite final multiplication T*z/S; the stored result need not be
dyadic when T is an arbitrary rational. -/
def outputArray (chain : Input) (T eps : ℚ) : Array ℚ :=
  let p := BoundaryMajoranaODEParameters.precision chain T eps
  let finalState := actualState chain T eps
  Array.ofFn (fun i => T*BoundaryMajoranaDyadicKernel.decodeVector p finalState i)

theorem output_size (chain : Input) (T eps : ℚ) :
    (outputArray chain T eps).size = 2*BoundaryMajoranaSparseGenerator.n chain := by
  simp only [outputArray, Array.size_ofFn]

theorem output_value (chain : Input) (T eps : ℚ)
    (i : Fin (2*BoundaryMajoranaSparseGenerator.n chain)) :
    (outputArray chain T eps)[i.val]'(by rw [output_size]; exact i.isLt) =
      T*BoundaryMajoranaDyadicKernel.decodeVector
        (BoundaryMajoranaODEParameters.precision chain T eps) (actualState chain T eps) i := by
  simp only [outputArray, Array.getElem_ofFn]

/-- Total finite-array readback at a genuine coordinate. -/
theorem output_readback (chain : Input) (T eps : ℚ)
    (i : Fin (2*BoundaryMajoranaSparseGenerator.n chain)) :
    BoundaryMajoranaTailData.coefficient (outputArray chain T eps) i.val =
      T*BoundaryMajoranaDyadicKernel.decodeVector
        (BoundaryMajoranaODEParameters.precision chain T eps) (actualState chain T eps) i := by
  rw [BoundaryMajoranaTailData.coefficient_eq_getElem _ _
    (by rw [output_size]; exact i.isLt)]
  exact output_value chain T eps i

theorem output_readback_outside (chain : Input) (T eps : ℚ) (j : ℕ)
    (hj : 2*BoundaryMajoranaSparseGenerator.n chain ≤ j) :
    BoundaryMajoranaTailData.coefficient (outputArray chain T eps) j = 0 := by
  apply BoundaryMajoranaTailData.coefficient_outside
  rwa [output_size]

/-- A finite packet with actual stored state and actual output storage. -/
structure Packet (chain : Input) where
  steps : ℕ
  bits : ℕ
  state : BoundaryMajoranaDyadicKernel.State (2*BoundaryMajoranaSparseGenerator.n chain)
  v : Array ℚ
  size_eq : v.size = 2*BoundaryMajoranaSparseGenerator.n chain

/-- All output fields share the same let-bound final run; no theorem or
semantic real matrix is an input to the finite producer. -/
def produce (chain : Input) (T eps : ℚ) : Packet chain :=
  let steps := BoundaryMajoranaODEParameters.k chain T
  let bits := BoundaryMajoranaODEParameters.precision chain T eps
  let initialState := seed chain T eps
  let finalState := BoundaryMajoranaODEBootstrap.run bits initialState steps
  let v := Array.ofFn (fun i => T*BoundaryMajoranaDyadicKernel.decodeVector bits finalState i)
  { steps := steps
    bits := bits
    state := finalState
    v := v
    size_eq := by simp only [v, Array.size_ofFn] }

theorem produce_steps (chain : Input) (T eps : ℚ) :
    (produce chain T eps).steps = BoundaryMajoranaODEParameters.k chain T := rfl

theorem produce_bits (chain : Input) (T eps : ℚ) :
    (produce chain T eps).bits = BoundaryMajoranaODEParameters.precision chain T eps := rfl

theorem produce_state (chain : Input) (T eps : ℚ) :
    (produce chain T eps).state = actualState chain T eps := rfl

theorem produce_v (chain : Input) (T eps : ℚ) :
    (produce chain T eps).v = outputArray chain T eps := rfl

theorem produce_readback (chain : Input) (T eps : ℚ)
    (i : Fin (2*BoundaryMajoranaSparseGenerator.n chain)) :
    BoundaryMajoranaTailData.coefficient (produce chain T eps).v i.val =
      T*BoundaryMajoranaDyadicKernel.decodeVector (produce chain T eps).bits
        (produce chain T eps).state i := by
  rw [produce_v, produce_bits, produce_state]
  exact output_readback chain T eps i

theorem produce_state_shape (chain : Input) (T eps : ℚ) :
    (BoundaryMajoranaDyadicKernel.matrixArray (produce chain T eps).state).size =
        2*BoundaryMajoranaSparseGenerator.n chain ∧
      (BoundaryMajoranaDyadicKernel.vectorArray (produce chain T eps).state).size =
        2*BoundaryMajoranaSparseGenerator.n chain ∧
      ∀ i : Fin (2*BoundaryMajoranaSparseGenerator.n chain),
        ((produce chain T eps).state.Z[i]).toArray.size =
          2*BoundaryMajoranaSparseGenerator.n chain :=
  BoundaryMajoranaDyadicKernel.stored_shape _

theorem output_zero_time (chain : Input) (eps : ℚ) :
    outputArray chain 0 eps = Array.replicate (2*BoundaryMajoranaSparseGenerator.n chain) 0 := by
  apply Array.ext
  · simp only [output_size, Array.size_replicate]
  · intro i hi hi'
    simp only [outputArray, Array.getElem_ofFn, zero_mul, Array.getElem_replicate]

theorem produce_zero_time (chain : Input) (eps : ℚ) :
    (produce chain 0 eps).v = Array.replicate (2*BoundaryMajoranaSparseGenerator.n chain) 0 := by
  rw [produce_v, output_zero_time]

theorem output_zero_chain (chain : Input) (T eps : ℚ)
    (hn : BoundaryMajoranaSparseGenerator.n chain = 0) : outputArray chain T eps = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  rw [output_size, hn, mul_zero]

theorem produce_zero_chain (chain : Input) (T eps : ℚ)
    (hn : BoundaryMajoranaSparseGenerator.n chain = 0) : (produce chain T eps).v = #[] := by
  rw [produce_v, output_zero_chain chain T eps hn]

/-- The physical tail compiler consumes the exact same produced array. -/
def tailInput (chain : Input) (T eps : ℚ) :
    BoundaryMajoranaTailWord.Input (BoundaryMajoranaSparseGenerator.n chain) where
  v := (produce chain T eps).v
  size_eq := (produce chain T eps).size_eq

theorem tailInput_v (chain : Input) (T eps : ℚ) :
    (tailInput chain T eps).v = (produce chain T eps).v := rfl

/-- The actual physical coefficients of the emitted array, with the genuine
interleaved index. This is an equality of full coefficient functions and does
not assume array/ODE/observable success. -/
theorem tailInput_coefficients (chain : Input) (T eps : ℚ) :
    BoundaryMajoranaArrayNorm.arrayCoefficients (tailInput chain T eps) =
      fun a => (T : ℝ)*BoundaryMajoranaDyadicRoundNorm.realVector
        (BoundaryMajoranaODEParameters.precision chain T eps) (produce chain T eps).state
        (BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n chain) a) := by
  funext a
  change (BoundaryMajoranaTailData.coefficient (produce chain T eps).v
    (BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n chain) a).val : ℝ) = _
  rw [produce_readback, produce_bits]
  exact Rat.cast_mul _ _

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEData
