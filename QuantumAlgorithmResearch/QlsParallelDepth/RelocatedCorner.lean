module

public import QuantumAlgorithmResearch.QlsParallelDepth.RegisterSwap
public import QuantumAlgorithmResearch.QlsParallelDepth.PhysicalRefinement
public import QuantumAlgorithmResearch.QlsParallelDepth.TapeLaws

/-!

The three-CNOT exchanges that relocate an output bank incur physical
gate work and depth. The declared corner follows that exact exchange.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped ComplexOrder Matrix.Norms.L2Operator
open scoped QuantumAlgorithmResearch.QlsParallelDepth.RoutedFrames

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.RelocatedCorner

open PhysicalTape RegisterTape SparsePointWalk

/-- Terminal relocation is part of the measured tape. -/
def tape {n w aw slots vw : ℕ} (src dst : Register n w) (body : Tape n aw slots vw) :
    Tape n aw slots vw :=
  body ++ serial (RegisterSwap.word src dst)

theorem resources_eq {n w aw slots vw : ℕ} (src dst : Register n w) (body : Tape n aw slots vw) :
    resources (tape src dst body) =
      ((resources body).1 + 3 * w, (resources body).2.1, (resources body).2.2 + 3 * w) := by
  simp [tape, resources_append, serial_resources, RegisterSwap.word_length]

theorem exchanged_twice {n w : ℕ} (src dst : Register n w)
    (h : Disjoint (Set.range src) (Set.range dst)) :
    Function.Involutive (RegisterSwap.exchanged src dst) := by
  intro x
  let E := RegisterSwap.exchanged src dst
  funext u
  by_cases hs : u ∈ Set.range src
  · obtain ⟨i, rfl⟩ := hs
    have h₁ (y : Reg n) : E y (src i) = y (dst i) :=
      congrFun (RegisterSwap.exchanged_left src dst y h) i
    have h₂ (y : Reg n) : E y (dst i) = y (src i) :=
      congrFun (RegisterSwap.exchanged_right src dst y) i
    change E (E x) (src i) = _
    rw [h₁, h₂]
  · by_cases hd : u ∈ Set.range dst
    · obtain ⟨i, rfl⟩ := hd
      have h₁ (y : Reg n) : E y (src i) = y (dst i) :=
        congrFun (RegisterSwap.exchanged_left src dst y h) i
      have h₂ (y : Reg n) : E y (dst i) = y (src i) :=
        congrFun (RegisterSwap.exchanged_right src dst y) i
      change E (E x) (dst i) = _
      rw [h₂, h₁]
    · exact (RegisterSwap.exchanged_outside src dst (E x) u hs hd).trans
        (RegisterSwap.exchanged_outside src dst x u hs hd)

/-- Output embeddings are moved by the same physical exchange. -/
noncomputable def frame {n w aw : ℕ} (src dst : Register n w)
    (h : Disjoint (Set.range src) (Set.range dst)) (out : BitVec aw ↪ Reg n) :
    BitVec aw ↪ Reg n :=
  ⟨fun i => RegisterSwap.exchanged src dst (out i), (exchanged_twice src dst h).injective.comp out.injective⟩

private theorem swap_entries {n w aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (src dst : Register n w) (h : Disjoint (Set.range src) (Set.range dst)) (x u : Reg n) :
    matrix D (serial (RegisterSwap.word src dst)) u x =
      if u = RegisterSwap.exchanged src dst x then 1 else 0 := by
  have hh := congrFun (RegisterSwap.run_word src dst h x) u
  rw [← run_serial (D := D), PhysicalTape.run_matrix, apply_ket] at hh
  simpa [Qatlib.Foundations.PureStateMath.Ket] using hh

/-- The terminal exchange is exact on every matrix column, including
when its input is entangled with any spectator register. -/
theorem corner_eq {n w aw slots vw ticks : ℕ}
    (D : PointRouting.Access aw (2 ^ slots) (2 ^ ticks) vw)
    (src dst : Register n w) (h : Disjoint (Set.range src) (Set.range dst))
    (body : Tape n aw slots vw) (input output : BitVec aw ↪ Reg n) :
    PhysicalRefinement.corner D (tape src dst body) input (frame src dst h output) =
      PhysicalRefinement.corner D body input output := by
  classical
  ext i j
  simp only [PhysicalRefinement.corner_entries, tape, TapeLaws.matrix_append, Matrix.of_apply,
    Matrix.mul_apply]
  have hi (x : Reg n) : (frame src dst h output) i = RegisterSwap.exchanged src dst x ↔ output i = x := by
    change RegisterSwap.exchanged src dst (output i) = RegisterSwap.exchanged src dst x ↔ _
    exact (exchanged_twice src dst h).injective.eq_iff
  simp only [swap_entries D src dst h, hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- Both emitted trial tapes include terminal relocation. The trace
bound uses their relocated success corners and hence their actual outputs. -/
theorem trace_of_relocated {n w aw slots ticks vw : ℕ}
    (src dst : Register n w) (hw : Disjoint (Set.range src) (Set.range dst))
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
      PhysicalRefinement.corner D (coarse b) input output = NativeRefinement.block D b γ J₀ coarseBits →
      PhysicalRefinement.corner D (refine b) input output =
        NativeRefinement.block D b γ (precision + 4) (precision + 9) →
      let obs := frame src dst hw output
      let C₀ := PhysicalRefinement.corner D (tape src dst (coarse b)) input obs
      let ρ := CoarseBatch.output width budget (C₀.toEuclideanLin (SparseCoarse.seed D b))
        (WithLp.toLp 2 (Pi.single b 1))
      let C := PhysicalRefinement.corner D (tape src dst (refine b)) input obs
      let p := Postselection.successMass C ρ
      1 / 10 ≤ p ∧ 2 / 3 ≤ 1 - (1 - p) ^ 12 ∧
        (Postselection.successState C ρ - Postselection.solutionProjector
          (WindowOnWalk.solution A b)).traceNorm / 2 ≤ (1 / 2 : ℝ) ^ precision := by
  intro D b A hE h0 hcover hHerm hUpper hLower hA hC₀ hC
  dsimp only
  rw [corner_eq D src dst hw, corner_eq D src dst hw]
  exact PhysicalRefinement.trace_of_corners γ hγ0 hγ1 precision J₀ coarseBits width budget hB
    hCoarse hBudget coarse refine input output D b A hE h0 hcover hHerm hUpper hLower hA hC₀ hC

end QuantumAlgorithmResearch.QlsParallelDepth.RelocatedCorner
