import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseStep
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseBootstrap
set_option backward.isDefEq.respectTransparency false
/-! Actual sparse-action integral producer. Only two integer vectors persist
between time steps; the Taylor action and both new outputs share the OLD
decoded source. The original finite arrays, signed time and tolerance select
all parameters. No real matrix, exponential, integral or error certificate
is a constructor input. Empty storage remains distinct from the n=0 T*I
physical integral. This module supplies exact data identities, not accuracy. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseData

open BoundaryMajoranaSparseGenerator (Input n)
open BoundaryMajoranaSparseStep (State decodeVector realU realV)
open scoped Classical

/-- Exact source in the same integer grid used by every later step. -/
def seed (x : Input) (p : ℕ) : State (2*n x) :=
  let S : ℤ := 2^p
  { u := Vector.ofFn (fun i => if i.val=1 then S else 0)
    v := Vector.replicate (2*n x) 0 }

def run (x : Input) (τ : ℚ) (p : ℕ) : ℕ → State (2*n x)
  | 0 => seed x p
  | j+1 => BoundaryMajoranaSparseStep.step x τ p (run x τ p j)

theorem seed_realU (x : Input) (p : ℕ) :
    realU p (seed x p)=BoundaryMajoranaSparseGenerator.realSource x := by
  funext i
  simp only [realU, BoundaryMajoranaSparseStep.decodedU,
    BoundaryMajoranaSparseAction.realView, BoundaryMajoranaSparseStep.decode_entry,
    seed, BoundaryMajoranaSparseGenerator.realSource,
    BoundaryMajoranaSparseGenerator.source, Vector.getElem_ofFn]
  split_ifs <;> push_cast <;> simp

theorem seed_realV (x : Input) (p : ℕ) : realV p (seed x p)=0 := by
  funext i
  simp only [realV, BoundaryMajoranaSparseStep.decodedV,
    BoundaryMajoranaSparseAction.realView, BoundaryMajoranaSparseStep.decode_entry,
    seed, Vector.getElem_replicate, Int.cast_zero, zero_div, Rat.cast_zero,
    Pi.zero_apply]

structure Packet (x : Input) where
  steps : ℕ
  bits : ℕ
  state : State (2*n x)
  v : Array ℚ
  size_eq : v.size=2*n x

/-- The same final stored state supplies the entire output array. There is
no final multiplication by T: v already accumulates signed local integrals. -/
def produce (x : Input) (T eps : ℚ) : Packet x :=
  let steps := BoundaryMajoranaSparseBootstrap.steps x T
  let bits := BoundaryMajoranaSparseBootstrap.precision x T eps
  let τ := BoundaryMajoranaODEParameters.smallTime x T
  let finalState := run x τ bits steps
  let v := (decodeVector bits finalState.v).toArray
  { steps := steps
    bits := bits
    state := finalState
    v := v
    size_eq := Vector.size_toArray _ }

theorem produce_steps (x : Input) (T eps : ℚ) :
    (produce x T eps).steps=BoundaryMajoranaSparseBootstrap.steps x T := rfl

theorem produce_bits (x : Input) (T eps : ℚ) :
    (produce x T eps).bits=BoundaryMajoranaSparseBootstrap.precision x T eps := rfl

theorem produce_state (x : Input) (T eps : ℚ) :
    (produce x T eps).state=run x (BoundaryMajoranaODEParameters.smallTime x T)
      (BoundaryMajoranaSparseBootstrap.precision x T eps)
      (BoundaryMajoranaSparseBootstrap.steps x T) := rfl

theorem produce_readback (x : Input) (T eps : ℚ) (i : Fin (2*n x)) :
    BoundaryMajoranaTailData.coefficient (produce x T eps).v i.val=
      BoundaryMajoranaTaylorTable.vectorView
        (decodeVector (produce x T eps).bits (produce x T eps).state.v) i := by
  rw [BoundaryMajoranaTailData.coefficient_eq_getElem _ _
    (by rw [(produce x T eps).size_eq]; exact i.isLt)]
  rfl

theorem produce_zero_chain (x : Input) (T eps : ℚ) (hn : n x=0) :
    (produce x T eps).v=#[] := by
  apply Array.eq_empty_of_size_eq_zero
  rw [(produce x T eps).size_eq,hn,mul_zero]

def tailInput (x : Input) (T eps : ℚ) : BoundaryMajoranaTailWord.Input (n x) where
  v := (produce x T eps).v
  size_eq := (produce x T eps).size_eq

theorem tailInput_coefficients (x : Input) (T eps : ℚ) :
    BoundaryMajoranaArrayNorm.arrayCoefficients (tailInput x T eps)=
      fun a => realV (produce x T eps).bits (produce x T eps).state
        (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) a) := by
  funext a
  change (BoundaryMajoranaTailData.coefficient (produce x T eps).v
    (BoundaryMajoranaArrayNorm.interleavedEquiv (n x) a).val : ℝ)=_
  rw [produce_readback]
  rfl

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseData
