import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedBasisPreparation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementStatisticsDefs
open Qatlib.Concepts.FiniteLocc.LOCCProgram
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Executed fixed singlet gates on physical wires

The H/CNOT/X/Z word and source-controlled X resets act on the original
basis. Their execution equals the same singletVector for valid matchings,
including entangled intermediate spectators. The generator and canonical
encoder are computable, with at most 4*n gates and quadratic tape size.
Actual uniform-machine generation, parsing and matching costs remain open.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedSingletPreparation
open PhysicalGlobalState MatchingAugmentedSDP FixedGateExecution FixedBasisPreparation
open ActualBasisPreparation FiniteAlgorithmContract FiniteSamplingEnergy
open ActualAllCoinHybridEnergy ActualSingletonHybridEnergy ActualHybridOuterMixture
open GeneralGraphStateRounding EndToEndQuantumApproximation

/-- The exact finite alphabet word, in head-first execution order. -/
def pairWord {n : ℕ} (u v : Fin n) (hne : u ≠ v) : List (LocalGate n) :=
  [.inl (.h, u), .inr ⟨(u, v), hne⟩, .inl (.x, v), .inl (.z, u)]

def flip (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

def pairResetWord {n : ℕ} (bits : Reg n) (u v : Fin n) (hne : u ≠ v) : List (LocalGate n) :=
  (wireWord bits u ++ wireWord bits v) ++ pairWord u v hne

def matchingWord {n : ℕ} (bits : Reg n) : List (Fin n × Fin n) → List (LocalGate n)
  | [] => []
  | (u, v) :: rest => matchingWord bits rest ++ if h : u ≠ v then pairResetWord bits u v h else []

def singletWord {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) : List (LocalGate n) :=
  basisWord bits ++ matchingWord bits M

def singletOutput {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (singletWord bits M)

noncomputable section

theorem oneQubit_apply {n : ℕ} (g : OneQubitOpcode) (w : Fin n)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (x : Fin n → Fin 2) :
    ApplyGate (localMatrix (.inl (g, w))) ψ x =
      ∑ b : Fin 2, relabelGate boolEquivFin2 (oneQubitMatrix g) (x w) b * ψ (setOneQubit w x b) := by
  rw [localMatrix_oneQubit]
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  simp_rw [embedOneQubit_apply_eq_sum_setOneQubit, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem x_apply {n : ℕ} (w : Fin n) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (x : Fin n → Fin 2) :
    ApplyGate (localMatrix (.inl (.x, w))) ψ x = ψ (setOneQubit w x (flip (x w))) := by
  rw [oneQubit_apply]
  generalize hb : x w = b
  fin_cases b <;> norm_num [Fin.sum_univ_two, relabelGate, oneQubitMatrix, PauliX,
    permMatrix, boolEquivFin2, flip]

theorem h_apply {n : ℕ} (w : Fin n) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (x : Fin n → Fin 2) :
    ApplyGate (localMatrix (.inl (.h, w))) ψ x =
      (Real.sqrt 2 : ℂ)⁻¹ * ψ (setOneQubit w x 0) +
        (if x w = 0 then (Real.sqrt 2 : ℂ)⁻¹ else -(Real.sqrt 2 : ℂ)⁻¹) * ψ (setOneQubit w x 1) := by
  rw [oneQubit_apply]
  generalize hb : x w = b
  fin_cases b <;> norm_num [Fin.sum_univ_two, relabelGate, oneQubitMatrix, Hadamard, boolEquivFin2]

theorem z_apply {n : ℕ} (w : Fin n) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (x : Fin n → Fin 2) :
    ApplyGate (localMatrix (.inl (.z, w))) ψ x =
      (if x w = 0 then (1 : ℂ) else -1) * ψ x := by
  rw [oneQubit_apply]
  generalize hb : x w = b
  have heq : setOneQubit w x b = x := by rw [← hb]; simp
  fin_cases b <;> norm_num [Fin.sum_univ_two, relabelGate, oneQubitMatrix, PauliZ, boolEquivFin2]
  all_goals exact congrArg ψ heq

theorem cnot_apply {n : ℕ} (u v : Fin n) (hne : u ≠ v)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (x : Fin n → Fin 2) :
    ApplyGate (localMatrix (.inr ⟨(u, v), hne⟩)) ψ x =
      ψ (setOneQubit v x (if x u = 0 then x v else flip (x v))) := by
  let e := registerEquiv n
  have hψ : ψ = relabelState e (relabelState e.symm ψ) := by
    funext y
    simp [relabelState]
  conv_lhs => arg 2; rw [hψ]
  change ApplyGate (relabelGate e (cnotGate n u v)) (relabelState e (relabelState e.symm ψ)) x = _
  rw [applyGate_relabelGate]
  change ApplyGate (cnotGate n u v) (relabelState e.symm ψ) (e.symm x) = _
  rw [cnotGate, applyGate_permMatrix (cnotUpdate_involutive n u v hne)]
  change ψ (e (Function.update (e.symm x) v ((e.symm x) v ^^ (e.symm x) u))) = _
  apply congrArg ψ
  funext w
  by_cases hw : w = v
  · subst w
    simp only [e, registerEquiv_apply, Function.update_self, setOneQubit_same,
      registerEquiv_symm_apply]
    generalize hu : x u = bu
    generalize hv : x v = bv
    fin_cases bu <;> fin_cases bv <;> rfl
  · simp only [e, registerEquiv_apply, Function.update_of_ne hw,
      registerEquiv_symm_apply, Equiv.apply_symm_apply, setOneQubit_of_ne v w hw]

def zeroPair {n : ℕ} (u v : Fin n) (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2) :=
  fun x => if x u = 0 ∧ x v = 0 then g x else 0

/-- The actual four-gate word acts on arbitrary spectator amplitudes, not
only on a two-qubit example or a classically fixed outside register. -/
theorem run_pairWord {n : ℕ} (u v : Fin n) (hne : u ≠ v)
    (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2))
    (hgu : ∀ x b, g (setOneQubit u x b) = g x)
    (hgv : ∀ x b, g (setOneQubit v x b) = g x) :
    Run 1 (fixedCircuit (pairWord u v hne)) (zeroPair u v g) =
      fun x => canonicalSinglet (x u, x v) * g x := by
  simp only [pairWord, fixedCircuit_eq_map, List.map_cons, List.map_nil, run_gate, run_nil]
  funext x
  rw [z_apply, x_apply, cnot_apply, h_apply]
  simp only [zeroPair, setOneQubit_same, setOneQubit_of_ne v u hne,
    setOneQubit_of_ne u v hne.symm, hgu, hgv]
  generalize hu : x u = bu
  generalize hv : x v = bv
  fin_cases bu <;> fin_cases bv <;> norm_num [flip, canonicalSinglet]

def labelledPair {n : ℕ} (u v : Fin n) (c : Fin n → Fin 2)
    (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2) :=
  fun x => if x u = c u ∧ x v = c v then g x else 0

theorem label_apply {n : ℕ} (bits : Reg n) (w : Fin n) :
    labelEquiv n bits w = if bits w then 1 else 0 := by
  change finTwoEquiv.symm (bits w) = if bits w then 1 else 0
  cases bits w <;> rfl

private theorem run_resetWord {n : ℕ} (bits : Reg n) (u v : Fin n) (hne : u ≠ v)
    (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2))
    (hgu : ∀ x b, g (setOneQubit u x b) = g x)
    (hgv : ∀ x b, g (setOneQubit v x b) = g x) :
    Run 1 (fixedCircuit (wireWord bits u ++ wireWord bits v))
      (labelledPair u v (labelEquiv n bits) g) = zeroPair u v g := by
  cases hbu : bits u <;> cases hbv : bits v
  all_goals simp only [wireWord, hbu, hbv, Bool.false_eq_true, ↓reduceIte,
    List.cons_append, List.nil_append, List.append_nil, fixedCircuit_eq_map, List.map_cons, List.map_nil, run_gate, run_nil]
  all_goals funext x
  all_goals simp only [x_apply, labelledPair, zeroPair, label_apply, hbu, hbv,
    Bool.false_eq_true, ↓reduceIte, setOneQubit_same,
    setOneQubit_of_ne v u hne, setOneQubit_of_ne u v hne.symm, hgu, hgv]
  all_goals
    generalize hu : x u = bu
    generalize hv : x v = bv
    fin_cases bu <;> fin_cases bv <;> norm_num [flip]

/-- Classical source labels determine the inverse X reset, so the unitary
word can replace these known factors while preserving entangled spectators. -/
theorem run_pairResetWord_supported {n : ℕ} (bits : Reg n) (u v : Fin n) (hne : u ≠ v)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2))
    (hu : ∀ x, x u ≠ labelEquiv n bits u → ψ x = 0)
    (hv : ∀ x, x v ≠ labelEquiv n bits v → ψ x = 0) :
    Run 1 (fixedCircuit (pairResetWord bits u v hne)) ψ =
      fun x => canonicalSinglet (x u, x v) * ψ (setTwoQubits u v x
        (labelEquiv n bits u, labelEquiv n bits v)) := by
  let g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2) := fun x => ψ (setTwoQubits u v x
    (labelEquiv n bits u, labelEquiv n bits v))
  have hgu (x : Fin n → Fin 2) (b : Fin 2) : g (setOneQubit u x b) = g x := by
    dsimp only [g]
    rw [setTwoQubits_setOneQubit_left]
  have hgv (x : Fin n → Fin 2) (b : Fin 2) : g (setOneQubit v x b) = g x := by
    dsimp only [g]
    rw [setTwoQubits_setOneQubit_right]
  have hform : ψ = labelledPair u v (labelEquiv n bits) g := by
    funext x
    by_cases hx : x u = labelEquiv n bits u ∧ x v = labelEquiv n bits v
    · simp only [labelledPair, hx]
      have he : setTwoQubits u v x (labelEquiv n bits u, labelEquiv n bits v) = x := by
        rw [← hx.1, ← hx.2]
        simp [setTwoQubits]
      exact (congrArg ψ he).symm
    · simp only [labelledPair, hx]
      rcases not_and_or.mp hx with h | h
      · exact hu x h
      · exact hv x h
  change Run 1 (fixedCircuit (pairResetWord bits u v hne)) ψ =
    fun x => canonicalSinglet (x u, x v) * g x
  rw [hform, pairResetWord, fixedCircuit_run_append,
    run_resetWord bits u v hne g hgu hgv, run_pairWord u v hne g hgu hgv]

theorem run_matchingWord {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    Run 1 (fixedCircuit (matchingWord bits M)) (Qatlib.Foundations.PureStateMath.Ket (labelEquiv n bits)) =
      singletVector M (labelEquiv n bits) := by
  induction M with
  | nil =>
    funext x
    simp [matchingWord, fixedCircuit_eq_map, singletVector, Qatlib.Foundations.PureStateMath.Ket, Pi.single_apply]
  | cons pair rest ih =>
    rcases pair with ⟨u, v⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hne, hu, hv, hrest⟩
    rw [matchingWord, dif_pos hne, fixedCircuit_run_append, ih hrest]
    exact run_pairResetWord_supported bits u v hne _
      (fun x hx => singletVector_support rest _ u hu x hx)
      (fun x hx => singletVector_support rest _ v hv x hx)

theorem executeState_singletWord {n : ℕ} (bits : Reg n)
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    executeState (singletWord bits M) = singletVector M (labelEquiv n bits) := by
  unfold executeState singletWord
  rw [fixedCircuit_run_append]
  change Run 1 (fixedCircuit (matchingWord bits M)) (executeState (basisWord bits)) = _
  rw [executeState_basisWord, run_matchingWord bits M hM]

theorem executeDensity_singletWord {n : ℕ} (bits : Reg n)
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    executeDensity (singletWord bits M) = singletPath M bits := by
  rw [executeDensity, executeState_singletWord bits M hM, singletPath_eq_outerProduct M hM bits]

theorem pairResetWord_length {n : ℕ} (bits : Reg n) (u v : Fin n) (hne : u ≠ v) :
    (pairResetWord bits u v hne).length ≤ 6 := by
  cases hu : bits u <;> cases hv : bits v <;> simp [pairResetWord, wireWord, pairWord, hu, hv]

theorem matchingWord_length {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) :
    (matchingWord bits M).length ≤ 6 * M.length := by
  induction M with
  | nil => simp [matchingWord]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    by_cases hne : u ≠ v
    · rw [matchingWord, dif_pos hne, List.length_append, List.length_cons]
      have h := pairResetWord_length bits u v hne
      omega
    · simp only [matchingWord, hne, ↓reduceDIte, List.append_nil, List.length_cons]
      omega

theorem matching_length_le {n : ℕ} (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    2 * M.length ≤ n := by
  have hlen : (matchingVertices M).length = 2 * M.length := by
    clear hM
    induction M with
    | nil => simp [matchingVertices]
    | cons p rest ih =>
      rcases p with ⟨u, v⟩
      change (matchingVertices rest).length + 2 = 2 * (rest.length + 1)
      rw [ih]
      omega
  have h := List.Nodup.length_le_card (show (matchingVertices M).Nodup from hM)
  simpa only [hlen, Fintype.card_fin] using h

theorem singletWord_length {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    (singletWord bits M).length ≤ 4 * n := by
  have hb := basisWord_length bits
  have hm := matchingWord_length bits M
  have hcard := matching_length_le M hM
  simp only [singletWord, List.length_append]
  omega

theorem singletWord_counts {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    QueryCount (fixedCircuit (singletWord bits M)) = 0 ∧
      GateCount (fixedCircuit (singletWord bits M)) ≤ 4 * n :=
  ⟨(fixedCircuit_counts _).1, (fixedCircuit_counts _).2.1.trans_le (singletWord_length bits M hM)⟩

theorem decode_singletOutput {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) :
    decodeWord n (singletOutput bits M) = some (singletWord bits M) := decodeWord_wordBits _

theorem singletOutput_length {n : ℕ} (bits : Reg n) (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    (singletOutput bits M).length ≤ (4 * n + 19) * (4 * n) + 1 :=
  (wordBits_length_le (singletWord bits M)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (singletWord_length bits M hM)) 1)

theorem decoderInput_singletOutput_length {n : ℕ} (bits : Reg n)
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    (decoderInput n (singletOutput bits M)).length ≤ (4 * n + 19) * (4 * n) + n + 2 := by
  have h := singletOutput_length bits M hM
  simp only [decoderInput, List.length_append, List.length_replicate, List.length_singleton]
  nlinarith

theorem decoded_singletOutput_density {n : ℕ} (bits : Reg n)
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    executeDensity (decodedWord n (singletOutput bits M)) = singletPath M bits := by
  simp only [decodedWord, decode_singletOutput, Option.getD_some]
  exact executeDensity_singletWord bits M hM

theorem average_executeDensity_singletWord {n : ℕ} (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    fairBitAverageDensity n (fun bits => executeDensity (singletWord bits M)) = globalSingletDensity M := by
  simp_rw [executeDensity_singletWord _ M hM]
  exact average_singletPath M

/-- The literal complete-source MATCH branch is the execution of the written
fixed word; its matching validity and gate bounds are derived from the index. -/
theorem actual_match_gate_output {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n))
    (hf : ActualGaussianProjection.fallbackNeeded T N K hN b Bhat
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).1 rho = false)
    (ho : (DyadicHybridMixture.mixCounted a
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).2.1).1 = false) :
    let basis := (pairEquiv (3 * n * b + a + n * d) n bits).2
    let M := graphMatchingCandidate src dst
      (selectMaxSingletIndex (fun _ : E => 1) src dst (graphMatchingCandidate src dst)
        (emptyGraphMatchingIndex src dst))
    executeDensity (decodedWord n (singletOutput basis M)) =
      allCoinFlatTarget src dst T rho xi omega N K hN b s Bhat jSolver a d bits ∧
      QueryCount (fixedCircuit (singletWord basis M)) = 0 ∧
      GateCount (fixedCircuit (singletWord basis M)) ≤ 4 * n ∧
      (singletOutput basis M).length ≤ (4 * n + 19) * (4 * n) + 1 := by
  intro basis M
  have hM : IsValidMatching M := graphMatchingCandidate_isValid src dst hne _
  refine ⟨?_, (singletWord_counts basis M hM).1, (singletWord_counts basis M hM).2,
    singletOutput_length basis M hM⟩
  rw [decoded_singletOutput_density basis M hM]
  simp only [allCoinFlatTarget, allCoinTargetDensity, hf, ho, Bool.false_eq_true, ↓reduceIte,
    singletTapeTarget]
  rfl

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedSingletPreparation
