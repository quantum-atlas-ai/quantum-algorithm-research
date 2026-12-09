import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeBitBasis
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSignedFrameTransport

/-! The addressed compiler's increasing differing-wire list and its actual
all-but-last Gray transport. No basis-transport or spectator-fixing hypothesis
is supplied by the caller: both designated columns follow from the updates. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators Matrix.Norms.L2Operator

def nativeDifferentWires {n : ℕ} (x y : Fin n → Fin 2) : List (Fin n) :=
  (List.finRange n).filter (fun w => decide (x w ≠ y w))

theorem nativeDifferentWires_mem {n : ℕ} (x y : Fin n → Fin 2) (w : Fin n) :
    w ∈ nativeDifferentWires x y ↔ x w ≠ y w := by
  simp [nativeDifferentWires]

theorem nativeDifferentWires_nodup {n : ℕ} (x y : Fin n → Fin 2) :
    (nativeDifferentWires x y).Nodup := (List.nodup_finRange n).filter _

theorem nativeDifferentWires_ne_nil {n : ℕ} (x y : Fin n → Fin 2) (hxy : x ≠ y) :
    nativeDifferentWires x y ≠ [] := by
  intro he
  apply hxy
  funext w
  by_contra hw
  have hm := (nativeDifferentWires_mem x y w).mpr hw
  rw [he] at hm
  cases hm

def nativeGrayTargets {n : ℕ} (x y : Fin n → Fin 2) : List (Fin n) → List (Fin (2^n))
  | [] => []
  | w::ws =>
    nativeBigEndianEquiv n (Function.update x w (y w))::
      nativeGrayTargets (Function.update x w (y w)) y ws

def nativeGrayEndpoint {n : ℕ} (x y : Fin n → Fin 2) : List (Fin n) → (Fin n → Fin 2)
  | [] => x
  | w::ws => nativeGrayEndpoint (Function.update x w (y w)) y ws

theorem nativeGrayEndpoint_apply {n : ℕ} (x y : Fin n → Fin 2) (ws : List (Fin n)) (i : Fin n) :
    nativeGrayEndpoint x y ws i=if i ∈ ws then y i else x i := by
  induction ws generalizing x with
  | nil => simp [nativeGrayEndpoint]
  | cons w ws ih =>
    rw [nativeGrayEndpoint,ih]
    by_cases hi : i ∈ ws
    · simp [hi]
    · by_cases hiw : i=w
      · subst i
        simp [hi]
      · simp [hi,hiw]

theorem nativeGrayTargets_end {n : ℕ} (x y : Fin n → Fin 2) (ws : List (Fin n)) :
    signedTransportEnd (nativeBigEndianEquiv n x) (nativeGrayTargets x y ws)=
      nativeBigEndianEquiv n (nativeGrayEndpoint x y ws) := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih => exact ih (Function.update x w (y w))

theorem nativeGrayTargets_legal {n : ℕ} (x y : Fin n → Fin 2) (ws : List (Fin n))
    (hws : ws.Nodup) (hdiff : ∀ w ∈ ws, x w ≠ y w) :
    signedTransportLegal (nativeBigEndianEquiv n x) (nativeGrayTargets x y ws) := by
  induction ws generalizing x with
  | nil => trivial
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp hws
    constructor
    · intro he
      have hh := congrFun ((nativeBigEndianEquiv n).injective he) w
      exact hdiff w (List.mem_cons_self) (by simpa only [Function.update_self] using! hh)
    · apply ih (Function.update x w (y w)) hnd.2
      intro u hu
      have huw : u ≠ w := fun he => hnd.1 (he ▸ hu)
      simpa only [Function.update_of_ne huw] using! hdiff u (List.mem_cons_of_mem w hu)

/-- A remaining differing bit excludes the destination from every actual
intermediate basis pair; other basis configurations may be moved. -/
theorem nativeGrayTargets_avoid {n : ℕ} (x y : Fin n → Fin 2) (ws : List (Fin n))
    (j : Fin n) (hj : j ∉ ws) (hdiff : x j ≠ y j) :
    nativeBigEndianEquiv n y ∉ nativeBigEndianEquiv n x::nativeGrayTargets x y ws := by
  induction ws generalizing x with
  | nil =>
    intro hm
    have he := (List.mem_singleton.mp hm)
    exact hdiff (congrFun ((nativeBigEndianEquiv n).injective he).symm j)
  | cons w ws ih =>
    have hjw : j ≠ w := fun he => hj (List.mem_cons.mpr (Or.inl he))
    have hjws : j ∉ ws := fun hm => hj (List.mem_cons_of_mem w hm)
    have hnext : (Function.update x w (y w)) j ≠ y j := by
      simpa only [Function.update_of_ne hjw] using! hdiff
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact hdiff (congrFun ((nativeBigEndianEquiv n).injective he).symm j)
    · exact ih (Function.update x w (y w)) hjws hnext hm

def nativeGrayLastWire {n : ℕ} (x y : Fin n → Fin 2) (hxy : x ≠ y) : Fin n :=
  (nativeDifferentWires x y).getLast (nativeDifferentWires_ne_nil x y hxy)

def nativeGrayPrefix {n : ℕ} (x y : Fin n → Fin 2) : List (Fin n) :=
  (nativeDifferentWires x y).dropLast

theorem nativeGrayPrefix_append_last {n : ℕ} (x y : Fin n → Fin 2) (hxy : x ≠ y) :
    nativeGrayPrefix x y++[nativeGrayLastWire x y hxy]=nativeDifferentWires x y :=
  List.dropLast_concat_getLast _

theorem nativeGrayLastWire_not_prefix {n : ℕ} (x y : Fin n → Fin 2) (hxy : x ≠ y) :
    nativeGrayLastWire x y hxy ∉ nativeGrayPrefix x y := by
  have hnd : (nativeGrayPrefix x y++[nativeGrayLastWire x y hxy]).Nodup := by
    rw [nativeGrayPrefix_append_last]
    exact nativeDifferentWires_nodup x y
  intro hm
  exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl

theorem nativeGrayPrefix_legal {n : ℕ} (x y : Fin n → Fin 2) :
    signedTransportLegal (nativeBigEndianEquiv n x)
      (nativeGrayTargets x y (nativeGrayPrefix x y)) := by
  apply nativeGrayTargets_legal
  · exact List.Nodup.sublist (List.dropLast_sublist _) (nativeDifferentWires_nodup x y)
  · intro w hw
    exact (nativeDifferentWires_mem x y w).mp (List.mem_of_mem_dropLast hw)

theorem nativeGrayPrefix_avoid {n : ℕ} (x y : Fin n → Fin 2) (hxy : x ≠ y) :
    nativeBigEndianEquiv n y ∉
      nativeBigEndianEquiv n x::nativeGrayTargets x y (nativeGrayPrefix x y) := by
  apply nativeGrayTargets_avoid x y _ (nativeGrayLastWire x y hxy)
    (nativeGrayLastWire_not_prefix x y hxy)
  exact (nativeDifferentWires_mem x y _).mp (List.getLast_mem _)

/-- The last differing wire alone remains different after the real prefix. -/
theorem nativeGrayEndpoint_agrees {n : ℕ} (x y : Fin n → Fin 2) (hxy : x ≠ y) (i : Fin n)
    (hi : i ≠ nativeGrayLastWire x y hxy) :
    nativeGrayEndpoint x y (nativeGrayPrefix x y) i=y i := by
  rw [nativeGrayEndpoint_apply]
  by_cases hm : i ∈ nativeGrayPrefix x y
  · exact if_pos hm
  · rw [if_neg hm]
    by_contra hne
    have hd := (nativeDifferentWires_mem x y i).mpr hne
    rw [← nativeGrayPrefix_append_last x y hxy,List.mem_append,List.mem_singleton] at hd
    exact hd.elim hm hi

def nativeGrayFrameProduct {n : ℕ} (x y : Fin n → Fin 2) :
    Matrix (Fin (2^n)) (Fin (2^n)) ℂ :=
  matrixFrameProduct (signedTransportFrames (nativeBigEndianEquiv n x)
    (nativeGrayTargets x y (nativeGrayPrefix x y)))

theorem nativeGrayFrameProduct_conjugation {n : ℕ} (x y : Fin n → Fin 2) (hxy : x ≠ y)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (nativeGrayFrameProduct x y)ᴴ*
      matrixFrameMatrix ⟨nativeBigEndianEquiv n (nativeGrayEndpoint x y (nativeGrayPrefix x y)),
        nativeBigEndianEquiv n y,A⟩*nativeGrayFrameProduct x y=
      matrixFrameMatrix ⟨nativeBigEndianEquiv n x,nativeBigEndianEquiv n y,A⟩ := by
  have hh := signedTransport_frame_conjugation (nativeBigEndianEquiv n x)
    (nativeBigEndianEquiv n y) (nativeGrayTargets x y (nativeGrayPrefix x y))
    (nativeGrayPrefix_legal x y) (nativeGrayPrefix_avoid x y hxy) A
  rw [nativeGrayTargets_end] at hh
  exact hh

#print axioms nativeDifferentWires
#print axioms nativeDifferentWires_mem
#print axioms nativeDifferentWires_nodup
#print axioms nativeDifferentWires_ne_nil
#print axioms nativeGrayTargets
#print axioms nativeGrayEndpoint
#print axioms nativeGrayEndpoint_apply
#print axioms nativeGrayTargets_end
#print axioms nativeGrayTargets_legal
#print axioms nativeGrayTargets_avoid
#print axioms nativeGrayLastWire
#print axioms nativeGrayPrefix
#print axioms nativeGrayPrefix_append_last
#print axioms nativeGrayLastWire_not_prefix
#print axioms nativeGrayPrefix_legal
#print axioms nativeGrayPrefix_avoid
#print axioms nativeGrayEndpoint_agrees
#print axioms nativeGrayFrameProduct
#print axioms nativeGrayFrameProduct_conjugation
end TrotterLongRangeResearch
