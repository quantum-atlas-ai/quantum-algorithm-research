import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.DensityToRaw

/-!
# Actual CPTP execution on the full n-bit register

Unlike the earlier `Fin N` source-state model, this run includes every n-bit
configuration, legal or not. The error theorem therefore allows implemented
calls and the loaded state to leak outside the legal hard-core subspace.
Per-call error is still an obligation of the actual implementation, not an
assumed mixing envelope. No matrix relabeling is used by this interpreter.
-/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

variable {n : ℕ}

noncomputable def hcFullRun (U : ℕ → CPTPMap (Reg n) (Reg n)) :
    ℕ → CPTPMap (Reg n) (Reg n)
  | 0 => CPTPMap.id
  | m+1 => CPTPMap.compose (U m) (hcFullRun U m)

@[simp] theorem hcFullRun_zero_apply (U : ℕ → CPTPMap (Reg n) (Reg n))
    (ρ : Matrix (Reg n) (Reg n) ℂ) : (hcFullRun U 0).map ρ = ρ := rfl

@[simp] theorem hcFullRun_succ_apply (U : ℕ → CPTPMap (Reg n) (Reg n))
    (m : ℕ) (ρ : Matrix (Reg n) (Reg n) ℂ) :
    (hcFullRun U (m+1)).map ρ = (U m).map ((hcFullRun U m).map ρ) := rfl

private theorem hcFull_triangle (A B C : Matrix (Reg n) (Reg n) ℂ) :
    Matrix.traceNorm (A-C)/2 ≤ Matrix.traceNorm (A-B)/2 + Matrix.traceNorm (B-C)/2 := by
  have h := Matrix.traceNorm_add_le (A-B) (B-C)
  rw [sub_add_sub_cancel] at h
  linarith

/-- No legal-support hypothesis is imposed on the executed density matrix. -/
theorem hcFullRun_step_error (T : CPTPMap (Reg n) (Reg n))
    (U : ℕ → CPTPMap (Reg n) (Reg n)) (η : ℝ) (m : ℕ)
    (hstep : ∀ j < m, ∀ X : Matrix (Reg n) (Reg n) ℂ,
      X.PosSemidef → Matrix.trace X = 1 →
      Matrix.traceNorm ((U j).map X - T.map X)/2 ≤ η)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    Matrix.traceNorm ((hcFullRun U m).map ρ - (hcFullRun (fun _ => T) m).map ρ)/2 ≤
      (m : ℝ)*η := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self m)))
    let A := (hcFullRun U m).map ρ
    let B := (hcFullRun (fun _ => T) m).map ρ
    have hA : A.PosSemidef := (hcFullRun U m).pos hρ
    have hB : B.PosSemidef := (hcFullRun (fun _ => T) m).pos hρ
    have htA : Matrix.trace A = 1 := ((hcFullRun U m).TP ρ).trans htr
    have hs := hstep m (Nat.lt_succ_self m) A hA htA
    have hc := positive_trace_preserving_hermitian_trace_contraction T.map T.pos T.TP
      (hA.isHermitian.sub hB.isHermitian)
    rw [map_sub] at hc
    have ht := hcFull_triangle ((U m).map A) (T.map A) (T.map B)
    change Matrix.traceNorm ((U m).map A - T.map B)/2 ≤ ((m+1 : ℕ) : ℝ)*η
    change Matrix.traceNorm (A-B)/2 ≤ (m : ℝ)*η at hi
    push_cast
    nlinarith

/-- Actual full-register loading, full-register per-call errors and a proved
reference-state bound combine without restricting hardware to the legal subspace.
The reference bound is discharged by the graph consumer below. -/
theorem hcFullRun_loaded_error (T : CPTPMap (Reg n) (Reg n))
    (U : ℕ → CPTPMap (Reg n) (Reg n)) (η ηload β : ℝ) (m : ℕ)
    (ρ σ Q : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htrρ : Matrix.trace ρ = 1) (hσ : σ.PosSemidef)
    (hload : Matrix.traceNorm (ρ-σ)/2 ≤ ηload)
    (hstep : ∀ j < m, ∀ X : Matrix (Reg n) (Reg n) ℂ,
      X.PosSemidef → Matrix.trace X = 1 →
      Matrix.traceNorm ((U j).map X - T.map X)/2 ≤ η)
    (hreference : Matrix.traceNorm ((hcFullRun (fun _ => T) m).map σ - Q)/2 ≤ β) :
    Matrix.traceNorm ((hcFullRun U m).map ρ - Q)/2 ≤ β+(m : ℝ)*η+ηload := by
  have he := hcFullRun_step_error T U η m hstep ρ hρ htrρ
  have hc := positive_trace_preserving_hermitian_trace_contraction
    (hcFullRun (fun _ => T) m).map (hcFullRun (fun _ => T) m).pos
    (hcFullRun (fun _ => T) m).TP (hρ.isHermitian.sub hσ.isHermitian)
  rw [map_sub] at hc
  have ht₁ := hcFull_triangle ((hcFullRun U m).map ρ) ((hcFullRun (fun _ => T) m).map ρ) Q
  have ht₂ := hcFull_triangle ((hcFullRun (fun _ => T) m).map ρ)
    ((hcFullRun (fun _ => T) m).map σ) Q
  linarith

end QuantumAlgorithmResearch.CouplingWarmStart
