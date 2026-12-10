import QuantumAlgorithmResearch.DenseHistory.NativeProjectorFlag
import Qatlib.Concepts.GramQueryCore.GramRealization.GramQueryRealizationConsumers
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.GramQueryCore.GramRealization
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Whole Born consumer of the ACTUAL native equality/X word. The physical layout
is S × [m original ancillas, retained clean comparison nodes, one fresh flag].
S is arbitrary and may contain all data, clocks, simulation work and purifiers.
The measurement checks only the physical flag wire; no node or S coordinate
is postselected. The one-hot frames below only insert the allocated zero nodes
and false flag. They do not prepare an arbitrary old state or call a macro
predicate instead of NativeProjectorFlag.word.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.NativeProjectorFlagBorn

open Matrix Qatlib
open scoped Classical BigOperators Kronecker

private def pointEmbedding {S : Type} (m : ℕ) (f : Reg m → Bool) :
    (S × Reg m) ↪ (S × Reg (NativeProjectorFlag.width m)) where
  toFun y := (y.1, NativeProjectorFlag.point m y.2 (f y.2))
  inj' := by
    intro x y h
    change (x.1, NativeProjectorFlag.point m x.2 (f x.2)) =
      (y.1, NativeProjectorFlag.point m y.2 (f y.2)) at h
    have hs : x.1 = y.1 := congrArg
      (fun z : S × Reg (NativeProjectorFlag.width m) => z.1) h
    have hp : NativeProjectorFlag.point m x.2 (f x.2) =
        NativeProjectorFlag.point m y.2 (f y.2) := congrArg
      (fun z : S × Reg (NativeProjectorFlag.width m) => z.2) h
    have hxy : (x.2, f x.2) = (y.2, f y.2) := NativeProjectorFlag.point_injective m hp
    exact Prod.ext hs (congrArg Prod.fst hxy)

def inputEmbedding {S : Type} (m : ℕ) :
    (S × Reg m) ↪ (S × Reg (NativeProjectorFlag.width m)) :=
  pointEmbedding m (fun _ => false)

def outputEmbedding {S : Type} (m : ℕ) :
    (S × Reg m) ↪ (S × Reg (NativeProjectorFlag.width m)) :=
  pointEmbedding m (fun x => NativeProjectorFlag.result m x false)

theorem input_flag {S : Type} (m : ℕ) (y : S × Reg m) :
    (inputEmbedding m y).2 (NativeProjectorFlag.flagWire m) = false :=
  NativeProjectorFlag.point_flag m y.2 false

theorem input_work {S : Type} (m : ℕ) (y : S × Reg m)
    (j : Fin (NativeProjectorFlag.nodes m)) :
    (inputEmbedding m y).2 (NativeProjectorFlag.workWire m j) = false :=
  NativeProjectorFlag.point_work m y.2 false j

theorem output_success {S : Type} (m : ℕ) (y : S × Reg m) :
    (outputEmbedding m y).2 (NativeProjectorFlag.flagWire m) = false ↔ y.2 = ZeroStr m := by
  change NativeProjectorFlag.point m y.2 (NativeProjectorFlag.result m y.2 false)
    (NativeProjectorFlag.flagWire m) = false ↔ y.2 = ZeroStr m
  rw [NativeProjectorFlag.point_flag]
  exact NativeProjectorFlag.result_false_iff m y.2

variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def inputFrame (m : ℕ) :
    Matrix (S × Reg (NativeProjectorFlag.width m)) (S × Reg m) ℂ :=
  gramBasisFrame (inputEmbedding m)

noncomputable def outputFrame (m : ℕ) :
    Matrix (S × Reg (NativeProjectorFlag.width m)) (S × Reg m) ℂ :=
  gramBasisFrame (outputEmbedding m)

theorem inputFrame_isometry (m : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (inputFrame (S := S) m) :=
  gramBasisFrame_isIsometry (inputEmbedding m)

theorem outputFrame_isometry (m : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (outputFrame (S := S) m) :=
  gramBasisFrame_isIsometry (outputEmbedding m)

private noncomputable abbrev matmul {X Y Z : Type} [Fintype Y]
    (M : Matrix X Y ℂ) (N : Matrix Y Z ℂ) : Matrix X Z ℂ :=
  @HMul.hMul (Matrix X Y ℂ) (Matrix Y Z ℂ) (Matrix X Z ℂ)
    Matrix.instHMulOfFintypeOfMulOfAddCommMonoid M N

/-- Each basis column is derived from the same finite native word's evaluator. -/
theorem physical_basis (m : ℕ)
    (O : Matrix (Reg (NativeProjectorFlag.width m)) (Reg (NativeProjectorFlag.width m)) ℂ)
    (y : S × Reg m) :
    evaluate (parallelOracle (J := S) O) (NativeProjectorFlag.word m) *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (inputEmbedding m y) = Qatlib.Foundations.PureStateMath.Ket (outputEmbedding m y) := by
  rw [NativeProjectorFlag.word_evaluate, parallelOracle_eq_kronecker]
  change ApplyGate (TensorGate (1 : Matrix S S ℂ) (NativeProjectorFlag.matrix m))
    (Qatlib.Foundations.PureStateMath.Ket (y.1, NativeProjectorFlag.point m y.2 false)) =
      Qatlib.Foundations.PureStateMath.Ket (y.1, NativeProjectorFlag.point m y.2 (NativeProjectorFlag.result m y.2 false))
  calc
    _ = ApplyGate (TensorGate (1 : Matrix S S ℂ) (NativeProjectorFlag.matrix m))
        (TensorState (Qatlib.Foundations.PureStateMath.Ket y.1) (Qatlib.Foundations.PureStateMath.Ket (NativeProjectorFlag.point m y.2 false))) :=
      congrArg (ApplyGate (TensorGate (1 : Matrix S S ℂ) (NativeProjectorFlag.matrix m)))
        (tensorState_ket_ket y.1 (NativeProjectorFlag.point m y.2 false)).symm
    _ = TensorState (Qatlib.Foundations.PureStateMath.Ket y.1)
        (NativeProjectorFlag.matrix m *ᵥ Qatlib.Foundations.PureStateMath.Ket (NativeProjectorFlag.point m y.2 false)) := by
      rw [applyGate_tensorGate, applyGate_one]
      rfl
    _ = TensorState (Qatlib.Foundations.PureStateMath.Ket y.1)
        (Qatlib.Foundations.PureStateMath.Ket (NativeProjectorFlag.point m y.2 (NativeProjectorFlag.result m y.2 false))) := by
      rw [NativeProjectorFlag.basis]
    _ = _ := tensorState_ket_ket _ _

theorem intertwining (m : ℕ)
    (O : Matrix (Reg (NativeProjectorFlag.width m)) (Reg (NativeProjectorFlag.width m)) ℂ) :
    matmul (evaluate (parallelOracle (J := S) O) (NativeProjectorFlag.word m)) (inputFrame m) =
      outputFrame m := by
  ext z y
  change (evaluate (parallelOracle (J := S) O) (NativeProjectorFlag.word m) *ᵥ
    Qatlib.Foundations.PureStateMath.Ket (inputEmbedding m y)) z = Qatlib.Foundations.PureStateMath.Ket (outputEmbedding m y) z
  exact congrFun (physical_basis m O y) z

/-- O is unused oracle data: the actual native word has zero query tokens. -/
noncomputable def output (m : ℕ)
    (O : Matrix (Reg (NativeProjectorFlag.width m)) (Reg (NativeProjectorFlag.width m)) ℂ)
    (psi : Qatlib.Foundations.PureStateMath.QState (S × Reg m)) : Qatlib.Foundations.PureStateMath.QState (S × Reg (NativeProjectorFlag.width m)) :=
  evaluate (parallelOracle (J := S) O) (NativeProjectorFlag.word m) *ᵥ (inputFrame m *ᵥ psi)

theorem output_eq_frame (m : ℕ)
    (O : Matrix (Reg (NativeProjectorFlag.width m)) (Reg (NativeProjectorFlag.width m)) ℂ)
    (psi : Qatlib.Foundations.PureStateMath.QState (S × Reg m)) : output m O psi = outputFrame m *ᵥ psi := by
  unfold output
  calc
    _ = matmul (evaluate (parallelOracle (J := S) O) (NativeProjectorFlag.word m))
        (inputFrame m) *ᵥ psi := Matrix.mulVec_mulVec _ _ _
    _ = _ := by rw [intertwining]

/-- No predicate on node work or any spectator occurs in the physical event. -/
noncomputable def physicalEvent (m : ℕ) : Finset (S × Reg (NativeProjectorFlag.width m)) :=
  Finset.univ.filter (fun z => z.2 (NativeProjectorFlag.flagWire m) = false)

noncomputable def originalEvent (m : ℕ) : Finset (S × Reg m) :=
  Finset.univ.filter (fun y => y.2 = ZeroStr m)

theorem frame_born (m : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (S × Reg m)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (outputFrame m *ᵥ psi) (physicalEvent m) = Qatlib.Foundations.PureStateMath.MeasureProb psi (originalEvent m) := by
  have hsub : (originalEvent (S := S) m).map (outputEmbedding m) ⊆ physicalEvent m := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (output_success m y).mpr (Finset.mem_filter.mp hy).2⟩
  have hz (z : S × Reg (NativeProjectorFlag.width m)) (hz : z ∈ physicalEvent m)
      (hn : z ∉ (originalEvent m).map (outputEmbedding m)) :
      BornProb (outputFrame m *ᵥ psi) z = 0 := by
    have hout : ¬ ∃ y, outputEmbedding m y = z := by
      rintro ⟨y,rfl⟩
      apply hn
      apply Finset.mem_map.mpr
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (output_success m y).mp (Finset.mem_filter.mp hz).2
    have hzero : (outputFrame m *ᵥ psi) z = 0 :=
      gramBasisFrame_apply_outside (outputEmbedding m) psi z hout
    simp [BornProb, hzero]
  change (∑ z ∈ physicalEvent m, BornProb (outputFrame m *ᵥ psi) z) =
    ∑ y ∈ originalEvent m, BornProb psi y
  rw [← Finset.sum_subset hsub hz, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro y _
  simp only [outputFrame, BornProb, gramBasisFrame_apply_image]

/-- Whole actual native-program Born law, without any normalized-input premise.
The result is total at m=0; no Fin 0 address or postselection is introduced. -/
theorem whole_born (m : ℕ)
    (O : Matrix (Reg (NativeProjectorFlag.width m)) (Reg (NativeProjectorFlag.width m)) ℂ)
    (psi : Qatlib.Foundations.PureStateMath.QState (S × Reg m)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (output m O psi) (physicalEvent m) = Qatlib.Foundations.PureStateMath.MeasureProb psi (originalEvent m) := by
  rw [output_eq_frame]
  exact frame_born m psi

end QuantumAlgorithmResearch.DenseHistory.NativeProjectorFlagBorn
