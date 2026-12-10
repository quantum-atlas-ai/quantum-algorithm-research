import QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedSingletPreparation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryComplexity.Amplification
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Exact assembly of UPM macro targets on the physical register

The local opcode lists and phases are supplied separately from their target
matrices. Pair macros act on arbitrary spectator amplitudes; disjoint matching
assembly preserves the existing explicit blockVector. Numerical selection and
certification of the local words are not constructed here.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroAssembly
open PhysicalGlobalState MatchingAugmentedSDP BlockProductPure
open FixedGateExecution LocalMacroCompiler UPMMacroPreparation ActualPureHybridTarget

noncomputable section

abbrev Codes (n : ℕ) := Fin n → Matrix (Fin 2) (Fin 2) ℂ → List OneQubitOpcode
abbrev Phases (n : ℕ) := Fin n → Matrix (Fin 2) (Fin 2) ℂ → ℂ

def mkOne {n : ℕ} (codes : Codes n) (phases : Phases n) (w : Fin n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : Macro n := .inl ⟨w, A, codes w A, phases w A⟩

theorem embed_apply {n : ℕ} (u : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (x : Fin n → Fin 2) :
    ApplyGate (embedOneQubit u A) ψ x = ∑ b : Fin 2, A (x u) b * ψ (setOneQubit u x b) := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  simp_rw [embedOneQubit_apply_eq_sum_setOneQubit, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def pairLift {n : ℕ} (u v : Fin n) (φ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2))
    (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2) := fun x => φ (x u, x v) * g x

theorem pairLift_left {n : ℕ} (u v : Fin n) (hne : u ≠ v)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2))
    (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hg : ∀ x b, g (setOneQubit u x b) = g x) :
    ApplyGate (embedOneQubit u A) (pairLift u v φ g) =
      pairLift u v (ApplyGate (TensorGate A 1) φ) g := by
  funext x
  rw [embed_apply]
  simp only [pairLift, setOneQubit_same, setOneQubit_of_ne u v hne.symm, hg]
  simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorGate_apply,
    Matrix.one_apply]
  ring

theorem pairLift_right {n : ℕ} (u v : Fin n) (hne : u ≠ v)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2))
    (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hg : ∀ x b, g (setOneQubit v x b) = g x) :
    ApplyGate (embedOneQubit v A) (pairLift u v φ g) =
      pairLift u v (ApplyGate (TensorGate 1 A) φ) g := by
  funext x
  rw [embed_apply]
  simp only [pairLift, setOneQubit_same, setOneQubit_of_ne v u hne, hg]
  simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorGate_apply,
    Matrix.one_apply]
  ring

theorem pairCnot_apply (φ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) (p : Fin 2 × Fin 2) :
    ApplyGate pairCnot φ p = φ (p.1, if p.1 = 0 then p.2 else FixedSingletPreparation.flip p.2) := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      pairCnot, relabelGate, CNOT, permMatrix, cnotFlip, boolEquivFin2, FixedSingletPreparation.flip]

theorem pairLift_cnot {n : ℕ} (u v : Fin n) (hne : u ≠ v)
    (φ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2))
    (hg : ∀ x b, g (setOneQubit v x b) = g x) :
    ApplyGate (localMatrix (.inr ⟨(u, v), hne⟩)) (pairLift u v φ g) =
      pairLift u v (ApplyGate pairCnot φ) g := by
  funext x
  rw [FixedSingletPreparation.cnot_apply]
  simp only [pairLift]
  rw [pairCnot_apply]
  simp only [setOneQubit_same, setOneQubit_of_ne v u hne, hg]

def pairSteps {n : ℕ} (codes : Codes n) (phases : Phases n)
    (a b : Fin 3 → ℝ) (u v : Fin n) (hne : u ≠ v) : List (Macro n) :=
  let η := alignedPhase (spinorWedge (cartesianSpinor a) (cartesianSpinor b))
  mkOne codes phases u (schmidtGate η) :: .inr ⟨(u, v), hne⟩ ::
    mkOne codes phases u (spinorFrame a) :: mkOne codes phases v (spinorFrame b) :: []

theorem run_pairSteps {n : ℕ} (codes : Codes n) (phases : Phases n)
    (a b : Fin 3 → ℝ) (u v : Fin n) (hne : u ≠ v)
    (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2))
    (hgu : ∀ x c, g (setOneQubit u x c) = g x)
    (hgv : ∀ x c, g (setOneQubit v x c) = g x) :
    Run 1 (targetCircuit (pairSteps codes phases a b u v hne))
      (FixedSingletPreparation.zeroPair u v g) = pairLift u v (matchedPairState a b) g := by
  have hz : FixedSingletPreparation.zeroPair u v g =
      pairLift u v (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0)) g := by
    funext x
    simp only [FixedSingletPreparation.zeroPair, pairLift, TensorState, Qatlib.Foundations.PureStateMath.Ket]
    by_cases hu : x u = 0 <;> by_cases hv : x v = 0 <;> simp [hu, hv]
  rw [hz]
  simp only [pairSteps, targetCircuit, List.map_cons, List.map_nil, targetMatrix, mkOne,
    run_gate, run_nil]
  rw [pairLift_left u v hne _ _ g hgu, pairLift_cnot u v hne _ g hgv,
    pairLift_left u v hne _ _ g hgu, pairLift_right u v hne _ _ g hgv]
  change pairLift u v (Run 1 (matchedCircuit a b) (TensorState (Qatlib.Foundations.PureStateMath.Ket 0) (Qatlib.Foundations.PureStateMath.Ket 0))) g = _
  rw [run_matchedCircuit]

theorem embed_product {n : ℕ} (u : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (f : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    ApplyGate (embedOneQubit u A) (PiTensorState f) =
      PiTensorState (Function.update f u (ApplyGate A (f u))) := by
  funext x
  rw [embed_apply]
  have he (b : Fin 2) : PiTensorState f (setOneQubit u x b) =
      f u b * ∏ w ∈ Finset.univ.erase u, f w (x w) := by
    rw [piTensorState_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
    rw [setOneQubit_same]
    congr 1
    apply Finset.prod_congr rfl
    intro w hw
    rw [setOneQubit_of_ne u w (Finset.mem_erase.mp hw).1]
  simp_rw [he, ← mul_assoc]
  rw [← Finset.sum_mul, piTensorState_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]

def singleSteps {n : ℕ} (codes : Codes n) (phases : Phases n)
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : List (Fin n) → List (Macro n)
  | [] => []
  | w :: rest => singleSteps codes phases U rest ++ [mkOne codes phases w (U w)]

theorem run_singleSteps {n : ℕ} (codes : Codes n) (phases : Phases n)
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (wires : List (Fin n)) (hd : wires.Nodup)
    (f : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    Run 1 (targetCircuit (singleSteps codes phases U wires)) (PiTensorState f) =
      PiTensorState (fun v => if v ∈ wires then ApplyGate (U v) (f v) else f v) := by
  induction wires with
  | nil => simp [singleSteps, targetCircuit]
  | cons w rest ih =>
    rcases List.nodup_cons.mp hd with ⟨hw, ht⟩
    simp only [singleSteps, targetCircuit, List.map_append, run_append]
    change Run 1 (targetCircuit [mkOne codes phases w (U w)])
      (Run 1 (targetCircuit (singleSteps codes phases U rest)) (PiTensorState f)) = _
    rw [ih ht]
    simp only [targetCircuit, List.map_cons, List.map_nil, mkOne, targetMatrix, run_gate, run_nil]
    rw [embed_product]
    congr 1
    funext v
    by_cases hv : v = w
    · subst v
      simp [hw]
    · simp [hv]

theorem blockVector_support {n : ℕ} (f : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (φ : (Fin n × Fin n) → Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) (M : List (Fin n × Fin n))
    (w : Fin n) (hw : w ∉ matchingVertices M) (hf : f w = Qatlib.Foundations.PureStateMath.Ket 0)
    (x : Fin n → Fin 2) (hx : x w ≠ 0) : blockVector f φ M x = 0 := by
  have hs : w ∉ matchedSet M := by simpa [matchedSet] using hw
  unfold blockVector
  rw [residual_insert_factor f (matchedSet M) w hs x, hf]
  simp [Qatlib.Foundations.PureStateMath.Ket, hx]

theorem blockVector_cons_zero {n : ℕ} (f : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (φ : (Fin n × Fin n) → Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) (M : List (Fin n × Fin n))
    (u v : Fin n) (hne : u ≠ v) (hu : u ∉ matchingVertices M) (hv : v ∉ matchingVertices M)
    (hfu : f u = Qatlib.Foundations.PureStateMath.Ket 0) (hfv : f v = Qatlib.Foundations.PureStateMath.Ket 0) (x : Fin n → Fin 2) :
    blockVector f φ ((u, v) :: M) x =
      φ (u, v) (x u, x v) * blockVector f φ M (setTwoQubits u v x (0, 0)) := by
  have huS : u ∉ matchedSet M := by simpa [matchedSet] using hu
  have hvS : v ∉ matchedSet M := by simpa [matchedSet] using hv
  have huI : u ∉ insert v (matchedSet M) := by simp [hne, huS]
  have hr : residual f (matchedSet M) (setTwoQubits u v x (0, 0)) =
      residual f (insert u (insert v (matchedSet M))) x := by
    rw [residual_insert_factor f (matchedSet M) v hvS,
      residual_insert_factor f (insert v (matchedSet M)) u huI, hfu, hfv]
    simp only [setTwoQubits_fst u v hne, setTwoQubits_snd, Qatlib.Foundations.PureStateMath.Ket, ite_true, one_mul]
    exact residual_setTwo f _ u v (by simp) (by simp) x (0, 0)
  simp only [blockVector, matchedSet_cons, pairPart_setTwo φ M u v hu hv, hr]
  simp [pairPart, mul_assoc]

def matchingSteps {n : ℕ} (codes : Codes n) (phases : Phases n)
    (vb : Fin n → Fin 3 → ℝ) : List (Fin n × Fin n) → List (Macro n)
  | [] => []
  | (u, v) :: rest => matchingSteps codes phases vb rest ++
      if h : u ≠ v then pairSteps codes phases (vb u) (vb v) u v h else []

theorem run_matchingSteps {n : ℕ} (codes : Codes n) (phases : Phases n)
    (vb : Fin n → Fin 3 → ℝ) (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (f : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hf : ∀ w ∈ matchingVertices M, f w = Qatlib.Foundations.PureStateMath.Ket 0) :
    Run 1 (targetCircuit (matchingSteps codes phases vb M)) (PiTensorState f) =
      blockVector f (fun p => matchedPairState (vb p.1) (vb p.2)) M := by
  induction M with
  | nil => simp [matchingSteps, targetCircuit, blockVector_nil]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hne, hu, hv, hrest⟩
    have hfu : f u = Qatlib.Foundations.PureStateMath.Ket 0 := hf u (by simp [matchingVertices])
    have hfv : f v = Qatlib.Foundations.PureStateMath.Ket 0 := hf v (by simp [matchingVertices])
    have hft : ∀ w ∈ matchingVertices rest, f w = Qatlib.Foundations.PureStateMath.Ket 0 := by
      intro w hw
      exact hf w (List.mem_cons_of_mem u (List.mem_cons_of_mem v hw))
    rw [matchingSteps, dif_pos hne]
    simp only [targetCircuit, List.map_append, run_append]
    change Run 1 (targetCircuit (pairSteps codes phases (vb u) (vb v) u v hne))
      (Run 1 (targetCircuit (matchingSteps codes phases vb rest)) (PiTensorState f)) = _
    rw [ih hrest hft]
    let φ := fun p : Fin n × Fin n => matchedPairState (vb p.1) (vb p.2)
    let g := fun x => blockVector f φ rest (setTwoQubits u v x (0, 0))
    have hgu (x : Fin n → Fin 2) (c : Fin 2) : g (setOneQubit u x c) = g x := by
      dsimp only [g]
      rw [setTwoQubits_setOneQubit_left]
    have hgv (x : Fin n → Fin 2) (c : Fin 2) : g (setOneQubit v x c) = g x := by
      dsimp only [g]
      rw [setTwoQubits_setOneQubit_right]
    have hform : blockVector f φ rest = FixedSingletPreparation.zeroPair u v g := by
      funext x
      by_cases hz : x u = 0 ∧ x v = 0
      · have he : setTwoQubits u v x (0, 0) = x := by
          rw [show (0, 0) = (x u, x v) from Prod.ext hz.1.symm hz.2.symm]
          simp [setTwoQubits]
        simp [FixedSingletPreparation.zeroPair, hz, g, he]
      · simp only [FixedSingletPreparation.zeroPair, hz, ↓reduceIte]
        rcases not_and_or.mp hz with hz | hz
        · exact blockVector_support f φ rest u hu hfu x hz
        · exact blockVector_support f φ rest v hv hfv x hz
    change Run 1 (targetCircuit (pairSteps codes phases (vb u) (vb v) u v hne))
      (blockVector f φ rest) = blockVector f φ ((u, v) :: rest)
    rw [hform, run_pairSteps codes phases (vb u) (vb v) u v hne g hgu hgv]
    funext x
    exact (blockVector_cons_zero f φ rest u v hne hu hv hfu hfv x).symm

def unmatchedWires {n : ℕ} (M : List (Fin n × Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => v ∉ matchedSet M)

def upmSteps {n : ℕ} (codes : Codes n) (phases : Phases n)
    (vb : Fin n → Fin 3 → ℝ) (M : List (Fin n × Fin n)) (d : ℕ) (single : Reg (n * d)) :
    List (Macro n) :=
  singleSteps codes phases
    (fun v => singletonGate (vb v) (DyadicSingletonPreparation.labels n d single v)) (unmatchedWires M) ++
    matchingSteps codes phases vb M

theorem run_upmSteps {n : ℕ} (codes : Codes n) (phases : Phases n)
    (vb : Fin n → Fin 3 → ℝ) (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (d : ℕ) (single : Reg (n * d)) :
    Run 1 (targetCircuit (upmSteps codes phases vb M d single)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0)) =
      upmVector vb M d single := by
  have hd : (unmatchedWires M).Nodup := (List.nodup_finRange n).filter _
  rw [← piTensorState_const_ket (ι := Fin n) (0 : Fin 2)]
  simp only [upmSteps, targetCircuit, List.map_append, run_append]
  change Run 1 (targetCircuit (matchingSteps codes phases vb M))
    (Run 1 (targetCircuit (singleSteps codes phases
      (fun v => singletonGate (vb v) (DyadicSingletonPreparation.labels n d single v)) (unmatchedWires M)))
        (PiTensorState (fun _ => Qatlib.Foundations.PureStateMath.Ket 0))) = _
  rw [run_singleSteps codes phases _ _ hd]
  let f := fun v => if v ∈ unmatchedWires M then
    ApplyGate (singletonGate (vb v) (DyadicSingletonPreparation.labels n d single v)) (Qatlib.Foundations.PureStateMath.Ket 0) else Qatlib.Foundations.PureStateMath.Ket 0
  have hf : ∀ w ∈ matchingVertices M, f w = Qatlib.Foundations.PureStateMath.Ket 0 := by
    intro w hw
    have hs : w ∈ matchedSet M := by simpa [matchedSet] using hw
    simp [f, unmatchedWires, hs]
  rw [run_matchingSteps codes phases vb M hM f hf]
  unfold upmVector blockVector
  funext x
  apply congrArg (fun z : ℂ => pairPart (fun p => matchedPairState (vb p.1) (vb p.2)) M x * z)
  apply Finset.prod_congr rfl
  intro w hw
  have hs := (Finset.mem_sdiff.mp hw).2
  simp [f, unmatchedWires, hs, singletonGate_zero]

theorem singleSteps_property {n : ℕ} (codes : Codes n) (phases : Phases n)
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (wires : List (Fin n)) (P : Macro n → Prop)
    (hP : ∀ w, P (mkOne codes phases w (U w))) :
    ∀ m ∈ singleSteps codes phases U wires, P m := by
  induction wires with
  | nil => simp [singleSteps]
  | cons w rest ih =>
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ih m hm
    · have he : m = mkOne codes phases w (U w) := List.mem_singleton.mp hm
      exact he ▸ hP w

theorem matchingSteps_property {n : ℕ} (codes : Codes n) (phases : Phases n)
    (vb : Fin n → Fin 3 → ℝ) (M : List (Fin n × Fin n)) (P : Macro n → Prop)
    (hP : ∀ u v (h : u ≠ v), ∀ m ∈ pairSteps codes phases (vb u) (vb v) u v h, P m) :
    ∀ m ∈ matchingSteps codes phases vb M, P m := by
  induction M with
  | nil => simp [matchingSteps]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ih m hm
    · by_cases h : u ≠ v
      · exact hP u v h m (by simpa only [dif_pos h] using hm)
      · simp only [dif_neg h, List.not_mem_nil] at hm

theorem upmSteps_legal {n : ℕ} (codes : Codes n) (phases : Phases n)
    (vb : Fin n → Fin 3 → ℝ) (hv : ∀ v, ∑ k, vb v k ^ 2 = 1)
    (M : List (Fin n × Fin n)) (d : ℕ) (single : Reg (n * d)) :
    ∀ m ∈ upmSteps codes phases vb M d single, Legal m := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact singleSteps_property codes phases _ _ Legal
      (fun v => singletonGate_unitary (vb v) (hv v) _) m hm
  · apply matchingSteps_property codes phases vb M Legal ?_ m hm
    intro u v h s hs
    simp only [pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact schmidtGate_unitary _ (alignedPhase_norm _)
    · trivial
    · exact (spinorFrame_correct (vb u) (hv u)).1
    · exact (spinorFrame_correct (vb v) (hv v)).1

theorem upmSteps_phase {n : ℕ} (codes : Codes n) (phases : Phases n)
    (hphases : ∀ w A, ‖phases w A‖ = 1) (vb : Fin n → Fin 3 → ℝ)
    (M : List (Fin n × Fin n)) (d : ℕ) (single : Reg (n * d)) :
    ∀ m ∈ upmSteps codes phases vb M d single, ‖phase m‖ = 1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact singleSteps_property codes phases _ _ (fun m => ‖phase m‖ = 1)
      (fun v => hphases v _) m hm
  · apply matchingSteps_property codes phases vb M (fun m => ‖phase m‖ = 1) ?_ m hm
    intro u v h s hs
    simp only [pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hphases u _
    · simp [phase]
    · exact hphases u _
    · exact hphases v _

theorem oneCount_append {n : ℕ} (a b : List (Macro n)) :
    oneCount (a ++ b) = oneCount a + oneCount b := by
  induction a with
  | nil => simp [oneCount]
  | cons m rest ih => cases m <;> simp [oneCount, ih, Nat.add_comm, Nat.add_left_comm]

theorem singleSteps_oneCount {n : ℕ} (codes : Codes n) (phases : Phases n)
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (wires : List (Fin n)) :
    oneCount (singleSteps codes phases U wires) = wires.length := by
  induction wires with
  | nil => rfl
  | cons w rest ih => simp [singleSteps, oneCount_append, oneCount, mkOne, ih]

theorem matchingSteps_oneCount {n : ℕ} (codes : Codes n) (phases : Phases n)
    (vb : Fin n → Fin 3 → ℝ) (M : List (Fin n × Fin n)) :
    oneCount (matchingSteps codes phases vb M) ≤ 3 * M.length := by
  induction M with
  | nil => simp [matchingSteps, oneCount]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    by_cases h : u ≠ v
    · simp only [matchingSteps, dif_pos h, oneCount_append]
      have he : oneCount (pairSteps codes phases (vb u) (vb v) u v h) = 3 := rfl
      rw [he]
      simp only [List.length_cons]
      omega
    · simp only [matchingSteps, dif_neg h, List.append_nil, List.length_cons]
      omega

theorem upmSteps_oneCount {n : ℕ} (codes : Codes n) (phases : Phases n)
    (vb : Fin n → Fin 3 → ℝ) (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (d : ℕ) (single : Reg (n * d)) : oneCount (upmSteps codes phases vb M d single) ≤ 3 * n := by
  have hs : (unmatchedWires M).length ≤ n := by
    simpa [unmatchedWires] using List.length_filter_le (fun v => v ∉ matchedSet M) (List.finRange n)
  have hm := matchingSteps_oneCount codes phases vb M
  have hp := FixedSingletPreparation.matching_length_le M hM
  rw [upmSteps, oneCount_append, singleSteps_oneCount]
  omega

/-- The whole UPM amplitude error is derived from concrete local opcode
errors, relative to the original explicit target on the same singleton bits. -/
theorem upm_program_state_error {n : ℕ} (codes : Codes n) (phases : Phases n)
    (hphases : ∀ w A, ‖phases w A‖ = 1) (vb : Fin n → Fin 3 → ℝ)
    (hv : ∀ v, ∑ k, vb v k ^ 2 = 1) (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (d : ℕ) (single : Reg (n * d)) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hε : ∀ m : OneMacro n, Sum.inl m ∈ upmSteps codes phases vb M d single → error (.inl m) ≤ ζ) :
    let steps := upmSteps codes phases vb M d single
    ‖(steps.map phase).prod‖ = 1 ∧
      ‖toEuclidean_fromVec (executeState (program steps) -
        (steps.map phase).prod • upmVector vb M d single)‖ ≤ 3 * (n : ℝ) * ζ := by
  intro steps
  have h := program_state_error steps (upmSteps_legal codes phases vb hv M d single)
    (upmSteps_phase codes phases hphases vb M d single)
  rw [← run_targetCircuit, run_upmSteps codes phases vb M hM d single] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hc : (oneCount steps : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast upmSteps_oneCount codes phases vb M hM d single
  exact (program_error_le_oneCount steps ζ hε).trans (mul_le_mul_of_nonneg_right hc hζ)

open ActualHybridOuterMixture ActualSingletonHybridEnergy ActualGaussianProjection
open ActualProjectionIntervals ConservativeMatchingRounding GeneralGraphStateRounding

/-- The UPM macro list reads the original complete tape, including the actual
singleton labels. The final basis-bit block is ignored on this branch. -/
def actualUPMSteps {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (codes : Codes n) (phases : Phases n) (src dst : E → Fin n)
    (T _rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n)) : List (Macro n) :=
  let tapes := pairEquiv (3 * n * b + a + n * d) n bits
  let seeds := tripleEquiv (3 * n * b) a (n * d) tapes.1
  let upper := fun e => (projectionInterval T N K hN b Bhat seeds.1 xi s (src e) (dst e)).2
  upmSteps codes phases (projectedBloch T N K hN b Bhat seeds.1)
    (graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega (jSolver seeds.1)))
    d seeds.2.2

theorem actual_upm_target {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (codes : Codes n) (phases : Phases n) (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n))
    (hf : fallbackNeeded T N K hN b Bhat
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).1 rho = false)
    (ho : (DyadicHybridMixture.mixCounted a
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).2.1).1 = true) :
    Run 1 (targetCircuit (actualUPMSteps codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits))
        (Qatlib.Foundations.PureStateMath.Ket (fun _ => 0)) =
      allCoinVector src dst T rho xi omega N K hN b s Bhat jSolver a d bits := by
  simp only [allCoinVector, hf, ho, Bool.false_eq_true, ↓reduceIte]
  exact run_upmSteps codes phases _ _ (graphMatchingCandidate_isValid src dst hne _) _ _

/-- Same complete-source UPM execution error, derived from local finite
word errors and original selector validity, not a global fidelity input. -/
theorem actual_upm_word_error {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (codes : Codes n) (phases : Phases n) (hphases : ∀ w A, ‖phases w A‖ = 1)
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n))
    (hf : fallbackNeeded T N K hN b Bhat
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).1 rho = false)
    (ho : (DyadicHybridMixture.mixCounted a
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).2.1).1 = true)
    (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hε : ∀ m : OneMacro n,
      Sum.inl m ∈ actualUPMSteps codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits →
        error (.inl m) ≤ ζ) :
    let steps := actualUPMSteps codes phases src dst T rho xi omega N K hN b s Bhat jSolver a d bits
    ‖(steps.map phase).prod‖ = 1 ∧
      ‖toEuclidean_fromVec (executeState (program steps) - (steps.map phase).prod •
        allCoinVector src dst T rho xi omega N K hN b s Bhat jSolver a d bits)‖ ≤ 3 * (n : ℝ) * ζ := by
  intro steps
  have ht := actual_upm_target codes phases src dst hne T rho xi omega N K hN b s Bhat jSolver a d bits hf ho
  rw [← ht]
  rw [run_targetCircuit]
  have hu := projectedBloch_unit T N K hN b Bhat
    ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).1
  have h := upm_program_state_error codes phases hphases _ hu _
    (graphMatchingCandidate_isValid src dst hne _) d
    ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).2.2 ζ hζ hε
  rw [← run_upmSteps codes phases _ _ (graphMatchingCandidate_isValid src dst hne _) d
    ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).2.2,
    run_targetCircuit] at h
  exact h

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroAssembly
