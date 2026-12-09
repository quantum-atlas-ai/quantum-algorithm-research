module

public import QuantumAlgorithmResearch.QlsParallelDepth.BellBank
public import QuantumAlgorithmResearch.QlsParallelDepth.ControlledRead
public import QuantumAlgorithmResearch.QlsParallelDepth.ControlWord
public import QuantumAlgorithmResearch.QlsParallelDepth.NativeRefinement

/-!

Relate compiled tape corners, actual execution of the coarse trial and
refinement, and the trace-distance theorem. The equality between a
compiled corner and the native filter block is a synthesis obligation.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped ComplexOrder Matrix.Norms.L2Operator
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.PhysicalRefinement

open PhysicalTape SparsePointWalk

/-- Read the declared postselection corner of the emitted tape
directly, with a literal computational-basis input and output frame. -/
noncomputable def corner {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (tape : Tape n aw slots vw)
    (input output : BitVec aw ↪ Reg n) : Matrix (BitVec aw) (BitVec aw) ℂ :=
  Matrix.of fun i j => PhysicalTape.run D tape (Ket (input j)) (output i)

theorem corner_entries {n aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (tape : Tape n aw slots vw)
    (input output : BitVec aw ↪ Reg n) :
    corner D tape input output = Matrix.of (fun i j => (PhysicalTape.matrix D tape) (output i) (input j)) := by
  ext i j
  simp [corner, PhysicalTape.run_matrix, PhysicalTape.apply_ket]

/-- Coarse retries and refinement consume the matrices of the emitted
tapes. The equality obligations identify their physical success corners
with the two certified native filters. The two emitters are quantified
before the point table and right-hand-side input. -/
theorem trace_of_corners {n aw slots ticks vw : ℕ}
    (γ : ℚ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (precision J₀ coarseBits width budget : ℕ)
    (hB : 0 < budget)
    (hCoarse : (1 / 4 : ℝ) ^ J₀ + 2 * ((2 : ℝ) ^ coarseBits)⁻¹ ≤
      MaskedFrame.scale slots * (γ : ℝ) / 32)
    (hBudget : (budget : ℝ)⁻¹ ≤ MaskedFrame.scale slots * (γ : ℝ) / 2)
    (coarse refine : BitVec aw → Tape n aw slots vw) (input output : BitVec aw ↪ Reg n) :
    ∀ (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw) (b : BitVec aw)
      (A : (BitVec aw → ℂ) ≃ₗ[ℂ] (BitVec aw → ℂ)),
      D.encode = id → (∀ c, D.threshold 0 c = 0) →
      (∀ i j, decodedMatrix D i j ≠ 0 → D.matched i j = true) →
      (decodedMatrix D)ᴴ = decodedMatrix D → ‖decodedMatrix D‖ ≤ 1 →
      (∀ v : EuclideanSpace ℂ (BitVec aw), (γ : ℝ) * ‖v‖ ≤ ‖(decodedMatrix D).toEuclideanLin v‖) →
      (∀ x, decodedMatrix D *ᵥ x = A x) →
      corner D (coarse b) input output = NativeRefinement.block D b γ J₀ coarseBits →
      corner D (refine b) input output = NativeRefinement.block D b γ (precision + 4) (precision + 9) →
      let C₀ := corner D (coarse b) input output
      let ρ := CoarseBatch.output width budget (C₀.toEuclideanLin (SparseCoarse.seed D b))
        (WithLp.toLp 2 (Pi.single b 1))
      let C := corner D (refine b) input output
      let p := Postselection.successMass C ρ
      1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
        (Postselection.successState C ρ - Postselection.solutionProjector
          (WindowOnWalk.solution A b)).traceNorm / 2 ≤ (1 / 2 : ℝ) ^ precision := by
  intro D b A he h0 hcover hherm hupper hlower hA hC₀ hC
  dsimp only
  rw [hC₀, hC]
  exact NativeRefinement.uniform_native γ hγ0 hγ1 precision J₀ coarseBits width budget hB hCoarse
    hBudget D b A he h0 hcover hherm hupper hlower hA

end QuantumAlgorithmResearch.QlsParallelDepth.PhysicalRefinement
