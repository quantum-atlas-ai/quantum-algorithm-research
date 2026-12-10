import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalSchmidtCoordinates
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroAssembly
import Mathlib.Data.Finset.Sort
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Actual raw-data UPM word emission

Runtime functions use only finite rational data, matching lists and the original
singleton bits. Ideal matrices and local phases occur in the proof model only.
No exact-matrix-indexed Codes/Phases oracle is supplied by the caller.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open Matrix

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ExecutableUPM
open FixedGateExecution LocalMacroCompiler RationalDirectionIntervals
open PhysicalGlobalState BlockProductPure ActualPureHybridTarget UPMMacroPreparation MatchingAugmentedSDP WholeGraphMatchingEnergy

def vertices {n : ℕ} (M : List (Fin n × Fin n)) : List (Fin n) := M.flatMap fun p => [p.1, p.2]
def unmatched {n : ℕ} (M : List (Fin n × Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v => v ∉ vertices M

def pairWord {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (p : Fin n × Fin n) : List (LocalGate n) :=
  if h : p.1 ≠ p.2 then
    onWire p.1 (RationalSchmidtCoordinates.codes ζ ρ (X p.1) (X p.2)) ++ [.inr ⟨p, h⟩] ++
      onWire p.1 (RationalFrameCoordinates.codes ζ ρ (X p.1)) ++
      onWire p.2 (RationalFrameCoordinates.codes ζ ρ (X p.2))
  else []

def singleWord {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (labels : Fin n → Fin 2) :
    List (Fin n) → List (LocalGate n)
  | [] => []
  | v :: rest => singleWord X ζ ρ labels rest ++
      onWire v (RationalFrameCoordinates.codes ζ ρ (RationalFrameCoordinates.signedRaw (X v) (labels v)))

def matchingWord {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) :
    List (Fin n × Fin n) → List (LocalGate n)
  | [] => []
  | p :: rest => matchingWord X ζ ρ rest ++ pairWord X ζ ρ p

def word {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (M : List (Fin n × Fin n))
    (d : ℕ) (single : Reg (n * d)) : List (LocalGate n) :=
  singleWord X ζ ρ (DyadicSingletonPreparation.labels n d single) (unmatched M) ++ matchingWord X ζ ρ M

/-- A canonical runtime list; the reference API uses noncomputable S.toList. -/
def canonicalMatching {n m : ℕ} (src dst : Fin m → Fin n)
    (j : GeneralGraphStateRounding.GraphMatchingIndex src dst) : List (Fin n × Fin n) :=
  (j.val.sort (· ≤ ·)).map fun e => (src e, dst e)

noncomputable section

def frameStep {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (v : Fin n) : Macro n :=
  .inl ⟨v, spinorFrame (exactDirection (X v)), RationalFrameCoordinates.codes ζ ρ (X v),
    RationalFrameCoordinates.phase ζ ρ (X v)⟩
def singleStep {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (v : Fin n) (label : Fin 2) : Macro n :=
  .inl ⟨v, singletonGate (exactDirection (X v)) label,
    RationalFrameCoordinates.codes ζ ρ (RationalFrameCoordinates.signedRaw (X v) label),
    RationalFrameCoordinates.phase ζ ρ (RationalFrameCoordinates.signedRaw (X v) label)⟩
def schmidtStep {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (u v : Fin n) : Macro n :=
  .inl ⟨u, schmidtGate (RationalSchmidtCoordinates.targetPhase (X u) (X v)),
    RationalSchmidtCoordinates.codes ζ ρ (X u) (X v), RationalSchmidtCoordinates.phase ζ ρ (X u) (X v)⟩

def pairSteps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (p : Fin n × Fin n) : List (Macro n) :=
  if h : p.1 ≠ p.2 then
    [schmidtStep X ζ ρ p.1 p.2, .inr ⟨p, h⟩, frameStep X ζ ρ p.1, frameStep X ζ ρ p.2]
  else []
def singleSteps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (labels : Fin n → Fin 2) :
    List (Fin n) → List (Macro n)
  | [] => []
  | v :: rest => singleSteps X ζ ρ labels rest ++ [singleStep X ζ ρ v (labels v)]
def matchingSteps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) :
    List (Fin n × Fin n) → List (Macro n)
  | [] => []
  | p :: rest => matchingSteps X ζ ρ rest ++ pairSteps X ζ ρ p
def steps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (M : List (Fin n × Fin n))
    (d : ℕ) (single : Reg (n * d)) : List (Macro n) :=
  singleSteps X ζ ρ (DyadicSingletonPreparation.labels n d single) (unmatched M) ++ matchingSteps X ζ ρ M

theorem unmatched_eq {n : ℕ} (M : List (Fin n × Fin n)) : unmatched M = UPMMacroAssembly.unmatchedWires M := by
  simp [unmatched, UPMMacroAssembly.unmatchedWires, matchedSet, matchingVertices, vertices]

theorem program_pairSteps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (p : Fin n × Fin n) :
    program (pairSteps X ζ ρ p) = pairWord X ζ ρ p := by
  by_cases h : p.1 ≠ p.2 <;>
    simp [pairSteps, pairWord, h, program, schmidtStep, frameStep, compiledWord, List.append_assoc]

theorem program_singleSteps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (labels : Fin n → Fin 2)
    (vs : List (Fin n)) : program (singleSteps X ζ ρ labels vs) = singleWord X ζ ρ labels vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [singleSteps, singleWord, program, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, singleStep, compiledWord] at *
    rw [ih]

theorem program_matchingSteps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (M : List (Fin n × Fin n)) : program (matchingSteps X ζ ρ M) = matchingWord X ζ ρ M := by
  induction M with
  | nil => rfl
  | cons p rest ih =>
    change program (matchingSteps X ζ ρ rest ++ pairSteps X ζ ρ p) = _
    rw [program, List.flatMap_append]
    change program (matchingSteps X ζ ρ rest) ++ program (pairSteps X ζ ρ p) = _
    rw [ih, program_pairSteps]
    rfl

theorem program_steps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (M : List (Fin n × Fin n))
    (d : ℕ) (single : Reg (n * d)) : program (steps X ζ ρ M d single) = word X ζ ρ M d single := by
  rw [steps, program, List.flatMap_append]
  exact congrArg₂ List.append (program_singleSteps X ζ ρ _ _) (program_matchingSteps X ζ ρ M)

def dummyCodes (n : ℕ) : UPMMacroAssembly.Codes n := fun _ _ => []
def dummyPhases (n : ℕ) : UPMMacroAssembly.Phases n := fun _ _ => 1

theorem target_singleSteps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (labels : Fin n → Fin 2)
    (vs : List (Fin n)) : targetCircuit (singleSteps X ζ ρ labels vs) =
      targetCircuit (UPMMacroAssembly.singleSteps (dummyCodes n) (dummyPhases n)
        (fun v => singletonGate (exactDirection (X v)) (labels v)) vs) := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [singleSteps, UPMMacroAssembly.singleSteps, targetCircuit, List.map_append] at *
    rw [ih]
    rfl

theorem target_matchingSteps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (M : List (Fin n × Fin n)) : targetCircuit (matchingSteps X ζ ρ M) =
      targetCircuit (UPMMacroAssembly.matchingSteps (dummyCodes n) (dummyPhases n)
        (fun v => exactDirection (X v)) M) := by
  induction M with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    by_cases h : u ≠ v
    · simp only [matchingSteps, UPMMacroAssembly.matchingSteps, pairSteps, dif_pos h,
        targetCircuit, List.map_append] at *
      rw [ih]
      rfl
    · simpa [matchingSteps, UPMMacroAssembly.matchingSteps, pairSteps, h, targetCircuit] using ih

theorem target_steps {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (M : List (Fin n × Fin n))
    (d : ℕ) (single : Reg (n * d)) : targetCircuit (steps X ζ ρ M d single) =
      targetCircuit (UPMMacroAssembly.upmSteps (dummyCodes n) (dummyPhases n)
        (fun v => exactDirection (X v)) M d single) := by
  simp only [steps, UPMMacroAssembly.upmSteps, targetCircuit, List.map_append] at *
  rw [show unmatched M = UPMMacroAssembly.unmatchedWires M from unmatched_eq M]
  exact congrArg₂ List.append (target_singleSteps X ζ ρ _ _) (target_matchingSteps X ζ ρ M)

/-- Proof-only local invariant, derived for the emitted words themselves. -/
def Certified {n : ℕ} (ζ : ℚ) (m : Macro n) : Prop :=
  Legal m ∧ ‖LocalMacroCompiler.phase m‖ = 1 ∧ error m ≤ (ζ : ℝ) ∧ (cost m : ℚ) ≤ 288 / ζ

theorem frame_certified {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v)) (v : Fin n) :
    Certified ζ (frameStep X ζ ρ v) := by
  have h := RationalFrameCoordinates.compile_frame (X v) ζ ρ hζ hζ1 hρ (hlo v)
  exact ⟨(spinorFrame_correct _ (exactDirection_unit _)).1, h.1, h.2.1.le, h.2.2.le⟩

theorem single_certified {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v)) (v : Fin n) (label : Fin 2) :
    Certified ζ (singleStep X ζ ρ v label) := by
  have h := RationalFrameCoordinates.compile_singleton (X v) ζ ρ hζ hζ1 hρ (hlo v) label
  exact ⟨singletonGate_unitary _ (exactDirection_unit _) _, h.1, h.2.1.le, h.2.2.le⟩

theorem schmidt_certified {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v)) (u v : Fin n)
    (hg : 0 ≤ cardExcessGain (blochInner (exactDirection (X u)) (exactDirection (X v)))) :
    Certified ζ (schmidtStep X ζ ρ u v) := by
  have h := RationalSchmidtCoordinates.compile_schmidt (X u) (X v) ζ ρ hζ hζ1 hρ (hlo u) (hlo v) hg
  exact ⟨schmidtGate_unitary _ (alignedPhase_norm _), h.1, h.2.1.le, h.2.2.le⟩

theorem singleSteps_property {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (labels : Fin n → Fin 2) (vs : List (Fin n)) (P : Macro n → Prop)
    (hP : ∀ v, P (singleStep X ζ ρ v (labels v))) : ∀ m ∈ singleSteps X ζ ρ labels vs, P m := by
  induction vs with
  | nil => simp [singleSteps]
  | cons v rest ih =>
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ih m hm
    · exact (List.mem_singleton.mp hm) ▸ hP v

theorem matchingSteps_property {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (M : List (Fin n × Fin n)) (P : Macro n → Prop)
    (hP : ∀ p ∈ M, ∀ m ∈ pairSteps X ζ ρ p, P m) : ∀ m ∈ matchingSteps X ζ ρ M, P m := by
  induction M with
  | nil => simp [matchingSteps]
  | cons p rest ih =>
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ih (fun q hq => hP q (List.mem_cons_of_mem p hq)) m hm
    · exact hP p (List.mem_cons_self) m hm

theorem steps_certified {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v))
    (M : List (Fin n × Fin n))
    (hg : ∀ p ∈ M, 0 ≤ cardExcessGain (blochInner (exactDirection (X p.1)) (exactDirection (X p.2))))
    (d : ℕ) (single : Reg (n * d)) : ∀ m ∈ steps X ζ ρ M d single, Certified ζ m := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact singleSteps_property X ζ ρ _ _ _ (fun v => single_certified X ζ ρ hζ hζ1 hρ hlo v _) m hm
  · apply matchingSteps_property X ζ ρ M _ ?_ m hm
    intro p hp a ha
    by_cases h : p.1 ≠ p.2
    · simp only [pairSteps, dif_pos h, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact schmidt_certified X ζ ρ hζ hζ1 hρ hlo _ _ (hg p hp)
      · refine ⟨True.intro, ?_, ?_, ?_⟩
        · simp [LocalMacroCompiler.phase]
        · simpa [error] using (show (0 : ℝ) ≤ (ζ : ℝ) by exact_mod_cast hζ.le)
        · change (1 : ℚ) ≤ 288 / ζ
          apply (le_div_iff₀ hζ).2
          linarith
      · exact frame_certified X ζ ρ hζ hζ1 hρ hlo _
      · exact frame_certified X ζ ρ hζ hζ1 hρ hlo _
    · simp [pairSteps, h] at ha

theorem singleSteps_counts {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (labels : Fin n → Fin 2) (vs : List (Fin n)) :
    oneCount (singleSteps X ζ ρ labels vs) = vs.length ∧ (singleSteps X ζ ρ labels vs).length = vs.length := by
  induction vs with
  | nil => exact ⟨rfl, rfl⟩
  | cons v rest ih =>
    simp [singleSteps, UPMMacroAssembly.oneCount_append, singleStep, oneCount, ih.1, ih.2]

theorem matchingSteps_counts {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (M : List (Fin n × Fin n)) :
    oneCount (matchingSteps X ζ ρ M) ≤ 3 * M.length ∧ (matchingSteps X ζ ρ M).length ≤ 4 * M.length := by
  induction M with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons p rest ih =>
    by_cases h : p.1 ≠ p.2 <;>
      simp [matchingSteps, pairSteps, h, UPMMacroAssembly.oneCount_append,
        oneCount, frameStep, schmidtStep] <;> omega

theorem steps_counts {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M) (d : ℕ) (single : Reg (n * d)) :
    oneCount (steps X ζ ρ M d single) ≤ 3 * n ∧ (steps X ζ ρ M d single).length ≤ 3 * n := by
  have hs : (unmatched M).length ≤ n := by
    simpa [unmatched] using List.length_filter_le (fun v => v ∉ vertices M) (List.finRange n)
  have hm := matchingSteps_counts X ζ ρ M
  have hp := FixedSingletPreparation.matching_length_le M hM
  have hc := singleSteps_counts X ζ ρ (DyadicSingletonPreparation.labels n d single) (unmatched M)
  simp only [steps, UPMMacroAssembly.oneCount_append, List.length_append]
  omega

/-- Actual full-register word error. The caller supplies rational stage data,
not local words, phases, coordinate enclosures or operator certificates. -/
theorem word_state_error {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v))
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (hg : ∀ p ∈ M, 0 ≤ cardExcessGain (blochInner (exactDirection (X p.1)) (exactDirection (X p.2))))
    (d : ℕ) (single : Reg (n * d)) :
    let c := ((steps X ζ ρ M d single).map LocalMacroCompiler.phase).prod
    ‖c‖ = 1 ∧ ‖toEuclidean_fromVec (executeState (word X ζ ρ M d single) -
      c • upmVector (fun v => exactDirection (X v)) M d single)‖ ≤ 3 * (n : ℝ) * (ζ : ℝ) := by
  intro c
  have hc := steps_certified X ζ ρ hζ hζ1 hρ hlo M hg d single
  have h := program_state_error (steps X ζ ρ M d single) (fun m hm => (hc m hm).1)
    (fun m hm => (hc m hm).2.1)
  rw [← run_targetCircuit, target_steps,
    UPMMacroAssembly.run_upmSteps (dummyCodes n) (dummyPhases n) _ M hM d single,
    program_steps] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hcount : (oneCount (steps X ζ ρ M d single) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (steps_counts X ζ ρ M hM d single).1
  exact (program_error_le_oneCount _ (ζ : ℝ) (fun m hm => (hc (.inl m) hm).2.2.1)).trans
    (mul_le_mul_of_nonneg_right hcount (by exact_mod_cast hζ.le))

/-- Full trace norm of the actual physical output, not half trace distance. -/
theorem word_density_error {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v))
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (hg : ∀ p ∈ M, 0 ≤ cardExcessGain (blochInner (exactDirection (X p.1)) (exactDirection (X p.2))))
    (d : ℕ) (single : Reg (n * d)) :
    (executeDensity (word X ζ ρ M d single)).PosSemidef ∧
      Matrix.trace (executeDensity (word X ζ ρ M d single)) = 1 ∧
      (executeDensity (word X ζ ρ M d single) -
        outerProduct (upmVector (fun v => exactDirection (X v)) M d single)).traceNorm ≤
          6 * (n : ℝ) * (ζ : ℝ) := by
  have hc := steps_certified X ζ ρ hζ hζ1 hρ hlo M hg d single
  have h := program_traceNorm (steps X ζ ρ M d single) (fun m hm => (hc m hm).1)
    (fun m hm => (hc m hm).2.1)
  rw [← run_targetCircuit, target_steps,
    UPMMacroAssembly.run_upmSteps (dummyCodes n) (dummyPhases n) _ M hM d single,
    program_steps] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  have hcount : (oneCount (steps X ζ ρ M d single) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (steps_counts X ζ ρ M hM d single).1
  have he := (program_error_le_oneCount _ (ζ : ℝ) (fun m hm => (hc (.inl m) hm).2.2.1)).trans
    (mul_le_mul_of_nonneg_right hcount (by exact_mod_cast hζ.le))
  linarith

/-- Static emitted-gate bound only; this is not a TM0 bit-time bound. -/
theorem word_gate_bound {n : ℕ} (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v))
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (hg : ∀ p ∈ M, 0 ≤ cardExcessGain (blochInner (exactDirection (X p.1)) (exactDirection (X p.2))))
    (d : ℕ) (single : Reg (n * d)) :
    QueryCount (fixedCircuit (word X ζ ρ M d single)) = 0 ∧
      (GateCount (fixedCircuit (word X ζ ρ M d single)) : ℚ) ≤ 864 * n / ζ := by
  have hc := steps_certified X ζ ρ hζ hζ1 hρ hlo M hg d single
  have h := program_counts (steps X ζ ρ M d single)
  rw [program_steps] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have sum_bound (ms : List (Macro n)) : (∀ m ∈ ms, (cost m : ℚ) ≤ 288 / ζ) →
      ((ms.map cost).sum : ℚ) ≤ ms.length * (288 / ζ) := by
    induction ms with
    | nil => simp
    | cons m rest ih =>
      intro hb
      have hm := hb m (List.mem_cons_self)
      have ht := ih (fun a ha => hb a (List.mem_cons_of_mem m ha))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith
  have hs := sum_bound (steps X ζ ρ M d single) (fun m hm => (hc m hm).2.2.2)
  have hn : ((steps X ζ ρ M d single).length : ℚ) ≤ 3 * n := by
    exact_mod_cast (steps_counts X ζ ρ M hM d single).2
  calc
    _ ≤ (steps X ζ ρ M d single).length * (288 / ζ) := hs
    _ ≤ (3 * n) * (288 / ζ) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

theorem canonicalMatching_perm {n m : ℕ} (src dst : Fin m → Fin n)
    (j : GeneralGraphStateRounding.GraphMatchingIndex src dst) :
    (canonicalMatching src dst j).Perm (GeneralGraphStateRounding.graphMatchingCandidate src dst j) := by
  exact (Finset.sort_perm_toList j.val (· ≤ ·)).map (fun e => (src e, dst e))

theorem canonicalMatching_valid {n m : ℕ} (src dst : Fin m → Fin n)
    (hne : ∀ e, src e ≠ dst e) (j : GeneralGraphStateRounding.GraphMatchingIndex src dst) :
    IsValidMatching (canonicalMatching src dst j) := by
  have h := (canonicalMatching_perm src dst j).flatMap_right (fun p => [p.1, p.2])
  exact h.nodup_iff.mpr (GeneralGraphStateRounding.graphMatchingCandidate_isValid src dst hne j)

/-- Reordering disjoint blocks leaves the original explicit amplitude unchanged. -/
theorem upmVector_perm {n : ℕ} (vb : Fin n → Fin 3 → ℝ)
    (M L : List (Fin n × Fin n)) (h : M.Perm L) (d : ℕ) (single : Reg (n * d)) :
    upmVector vb M d single = upmVector vb L d single := by
  have hv := h.flatMap_right (fun p => [p.1, p.2])
  have hs : matchedSet M = matchedSet L := List.toFinset_eq_of_perm _ _ hv
  funext x
  unfold upmVector blockVector
  rw [hs]
  unfold pairPart
  exact congrArg (fun z : ℂ => z * _)
    ((h.map (fun p : Fin n × Fin n => matchedPairState (vb p.1) (vb p.2) (x p.1, x p.2))).prod_eq)

/-- The computably sorted list prepares the existing graph selector target,
without executing its noncomputable toList reference. -/
theorem canonical_word_state_error {n m : ℕ} (src dst : Fin m → Fin n)
    (hne : ∀ e, src e ≠ dst e) (j : GeneralGraphStateRounding.GraphMatchingIndex src dst)
    (X : Fin n → Fin 3 → ℚ) (ζ ρ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hρ : 0 < ρ)
    (hlo : ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v))
    (hg : ∀ p ∈ canonicalMatching src dst j,
      0 ≤ cardExcessGain (blochInner (exactDirection (X p.1)) (exactDirection (X p.2))))
    (d : ℕ) (single : Reg (n * d)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ‖toEuclidean_fromVec (executeState (word X ζ ρ (canonicalMatching src dst j) d single) -
        c • upmVector (fun v => exactDirection (X v))
          (GeneralGraphStateRounding.graphMatchingCandidate src dst j) d single)‖ ≤ 3 * (n : ℝ) * (ζ : ℝ) := by
  have h := word_state_error X ζ ρ hζ hζ1 hρ hlo _ (canonicalMatching_valid src dst hne j) hg d single
  rw [upmVector_perm _ _ _ (canonicalMatching_perm src dst j) d single] at h
  exact ⟨_, h⟩

/-- Actual nonfallback projected data and the positive natural-weight filter
supply all local numerical premises, on every tape (not just a coupling event). -/
theorem selected_word_state_error
    (T ρ ζ ω : ℚ) (hρ : 0 < ρ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hω : 0 < ω)
    (N K : ℕ) (hN : 0 < N) (b : ℕ) {n m : ℕ}
    (src dst : Fin m → Fin n) (hne : ∀ e, src e ≠ dst e)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (bits : Reg (3 * n * b))
    (hf : ActualGaussianProjection.fallbackNeeded T N K hN b Bhat bits ρ = false)
    (upper : Fin m → ℚ) (jSolver : GeneralGraphStateRounding.GraphMatchingIndex src dst)
    (hupper : ∀ e, blochInner (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits (src e))
      (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits (dst e)) ≤ (upper e : ℝ))
    (d : ℕ) (single : Reg (n * d)) :
    let X := ActualGaussianProjection.rationalProjection T N K hN b Bhat bits
    let j := ConservativeMatchingRounding.positiveIntegerMatching src dst upper ω jSolver
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ‖toEuclidean_fromVec (executeState (word X ζ ρ (canonicalMatching src dst j) d single) -
        c • upmVector (ActualGaussianProjection.projectedBloch T N K hN b Bhat bits)
          (GeneralGraphStateRounding.graphMatchingCandidate src dst j) d single)‖ ≤ 3 * (n : ℝ) * (ζ : ℝ) := by
  intro X j
  have hlo : ∀ v, ρ ^ 2 / 4 ≤ rationalNormSq (X v) := by
    intro v
    exact le_of_not_gt (fun h => (decide_eq_false_iff_not.mp hf) ⟨v, h⟩)
  apply canonical_word_state_error src dst hne j X ζ ρ hζ hζ1 hρ hlo ?_ d single
  intro p hp
  rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
  have he' : e ∈ j.val := by simpa using he
  have hw := (Finset.mem_filter.mp he').2
  exact (ConservativeMatchingRounding.conservativeGainWeight_pos_excess _ _ _ hω (hupper e) hw).le

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ExecutableUPM
