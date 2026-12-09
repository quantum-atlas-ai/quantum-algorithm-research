import QuantumAlgorithmResearch.DenseHistory.TaylorFlagPhases
import Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs

/-!
Actual finite single-Pauli central words on three wires c,e,t = 0,1,2.
The ordinary word leaves c as a spectator; the controlled word uses c and e.
All e/data values are arbitrary, and no clean-work premise is used.
Only finite tags are constructors. Pauli phases/matrices below are semantic
proof objects.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliCentral

open Matrix Qatlib TaylorFiniteInstructions TaylorFlagPhases

open scoped Classical BigOperators

def bits (c e d : Bool) : Reg 3 := ![c,e,d]

def active (outer c e : Bool) : Bool := if outer then c && e else e

def flipInstructions (outer : Bool) : List (Instruction 3) :=
  if outer then toffoliInstructions 0 1 2 else [.cnot 1 2]

def pauliInstructions (outer : Bool) : Pauli1 → List (Instruction 3)
  | .I => []
  | .X => flipInstructions outer
  | .Y => tauInstructions 2 false ++ flipInstructions outer ++ tauInstructions 2 true
  | .Z => [.h 2] ++ flipInstructions outer ++ [.h 2]

def czInstructions : List (Instruction 3) := [.h 1] ++ [.cnot 0 1] ++ [.h 1]

def signInstructions (outer negative : Bool) : List (Instruction 3) :=
  if negative then
    if outer then czInstructions else paddingInstructions 1
  else []

def ordinary (p : Pauli1) (negative : Bool) : List (Instruction 3) :=
  pauliInstructions false p ++ signInstructions false negative

def controlled (p : Pauli1) (negative : Bool) : List (Instruction 3) :=
  pauliInstructions true p ++ signInstructions true negative

def support : Pauli1 → ℕ
  | .I => 0
  | .X => 1
  | .Y => 1
  | .Z => 1

def pauliCost (outer : Bool) : Pauli1 → ℕ
  | .I => 0
  | .X => if outer then 15 else 1
  | .Y => if outer then 19 else 5
  | .Z => if outer then 17 else 3

theorem pauliInstructions_length (outer : Bool) (p : Pauli1) :
    (pauliInstructions outer p).length=pauliCost outer p := by
  cases outer <;> cases p <;>
    simp [pauliInstructions,flipInstructions,pauliCost,toffoliInstructions_length,
      tauInstructions_length]

theorem ordinary_length (p : Pauli1) (negative : Bool) :
    (ordinary p negative).length=pauliCost false p+(if negative then 4 else 0) := by
  cases negative <;> simp [ordinary,signInstructions,pauliInstructions_length,
    paddingInstructions_length]

theorem controlled_length (p : Pauli1) (negative : Bool) :
    (controlled p negative).length=pauliCost true p+(if negative then 3 else 0) := by
  cases negative <;> simp [controlled,signInstructions,czInstructions,pauliInstructions_length]

theorem controlled_length_le (p : Pauli1) (negative : Bool) :
    (controlled p negative).length≤19*support p+3*(if negative then 1 else 0) := by
  rw [controlled_length]
  cases p <;> cases negative <;> norm_num [pauliCost,support]

theorem ordinary_length_le (p : Pauli1) (negative : Bool) :
    (ordinary p negative).length≤5*support p+4*(if negative then 1 else 0) := by
  rw [ordinary_length]
  cases p <;> cases negative <;> norm_num [pauliCost,support]

private theorem legal_append (u v : List (Instruction 3))
    (hu : reflectionLegal (u.map interpret)) (hv : reflectionLegal (v.map interpret)) :
    reflectionLegal ((u++v).map interpret) := by
  rw [List.map_append,reflectionLegal_append]
  exact ⟨hu,hv⟩

private theorem legal_single (g : Instruction 3) (hg : reflectionGateLegal (interpret g)) :
    reflectionLegal (([g] : List (Instruction 3)).map interpret) := by
  intro z hz
  have he : z=interpret g := by simpa using hz
  subst z
  exact hg

private theorem h_legal (w : Fin 3) :
    reflectionLegal (([.h w] : List (Instruction 3)).map interpret) :=
  legal_single _ hadamard_unitary

theorem flipInstructions_legal (outer : Bool) :
    reflectionLegal ((flipInstructions outer).map interpret) := by
  cases outer
  · exact legal_single _ (by decide : (1 : Fin 3)≠2)
  · rw [flipInstructions,if_pos (by decide),interpret_toffoliInstructions]
    exact (local_toffoli_fifteen_exact 3 0 1 2 (by decide) (by decide) (by decide)).2.1

theorem pauliInstructions_legal (outer : Bool) (p : Pauli1) :
    reflectionLegal ((pauliInstructions outer p).map interpret) := by
  cases p with
  | I => intro g hg; cases hg
  | X => exact flipInstructions_legal outer
  | Y =>
    exact legal_append _ _
      (legal_append _ _ (tauInstructions_legal 2 false) (flipInstructions_legal outer))
      (tauInstructions_legal 2 true)
  | Z =>
    exact legal_append _ _
      (legal_append _ _ (h_legal 2) (flipInstructions_legal outer)) (h_legal 2)

theorem czInstructions_legal : reflectionLegal (czInstructions.map interpret) :=
  legal_append _ _
    (legal_append _ _ (h_legal 1) (legal_single _ (by decide : (0 : Fin 3)≠1))) (h_legal 1)

theorem signInstructions_legal (outer negative : Bool) :
    reflectionLegal ((signInstructions outer negative).map interpret) := by
  cases negative
  · intro g hg; cases hg
  · cases outer
    · exact paddingInstructions_legal 1
    · exact czInstructions_legal

theorem ordinary_legal (p : Pauli1) (negative : Bool) :
    reflectionLegal ((ordinary p negative).map interpret) :=
  legal_append _ _ (pauliInstructions_legal false p) (signInstructions_legal false negative)

theorem controlled_legal (p : Pauli1) (negative : Bool) :
    reflectionLegal ((controlled p negative).map interpret) :=
  legal_append _ _ (pauliInstructions_legal true p) (signInstructions_legal true negative)

noncomputable def wordMatrix (word : List (Instruction 3)) : Matrix (Reg 3) (Reg 3) ℂ :=
  reflectionProgramMatrix (word.map interpret)

noncomputable def act (word : List (Instruction 3)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 3)) : Qatlib.Foundations.PureStateMath.QState (Reg 3) :=
  ApplyGate (wordMatrix word) ψ

private theorem act_append (u v : List (Instruction 3)) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 3)) :
    act (u++v) ψ=act v (act u ψ) := by
  simp only [act,wordMatrix,List.map_append,reflectionProgramMatrix_append,applyGate_mul]

private theorem act_add (w : List (Instruction 3)) (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg 3)) :
    act w (ψ+φ)=act w ψ+act w φ := reflectionApplyGate_add _ _ _

private theorem act_smul (w : List (Instruction 3)) (z : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 3)) :
    act w (z • ψ)=z • act w ψ := reflectionApplyGate_smul _ _ _

private theorem update_target (c e d b : Bool) :
    Function.update (bits c e d) 2 b=bits c e b := by
  funext k
  fin_cases k <;> simp [bits,Function.update]

private theorem update_middle (c e d b : Bool) :
    Function.update (bits c e d) 1 b=bits c b d := by
  funext k
  fin_cases k <;> simp [bits,Function.update]

private theorem bits_eta (x : Reg 3) : bits (x 0) (x 1) (x 2)=x := by
  funext k
  fin_cases k <;> rfl

private theorem flip_basis (outer : Bool) (x : Reg 3) :
    act (flipInstructions outer) (Qatlib.Foundations.PureStateMath.Ket x)=
      Qatlib.Foundations.PureStateMath.Ket (Function.update x 2 (x 2 ^^ active outer (x 0) (x 1))) := by
  cases outer
  · simpa [act,wordMatrix,flipInstructions,active,interpret,reflectionProgramMatrix,
      reflectionGateMatrix] using applyGate_cnotGate_ket 3 1 2 (by decide) x
  · simpa [act,wordMatrix,flipInstructions,active,interpret_toffoliInstructions,
      run_reflectionCompile] using
      (local_toffoli_fifteen_exact 3 0 1 2 (by decide) (by decide) (by decide)).2.2 x

private theorem flip_bits (outer c e d : Bool) :
    act (flipInstructions outer) (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
      Qatlib.Foundations.PureStateMath.Ket (bits c e (d ^^ active outer c e)) := by
  have h := flip_basis outer (bits c e d)
  change act (flipInstructions outer) (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
    Qatlib.Foundations.PureStateMath.Ket (Function.update (bits c e d) 2 (d ^^ active outer c e)) at h
  rw [update_target] at h
  exact h

private theorem tau_target (negative c e d : Bool) :
    act (tauInstructions 2 negative) (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
      (if d then zeta negative else 1) • Qatlib.Foundations.PureStateMath.Ket (bits c e d) := by
  simpa [act,wordMatrix,run_reflectionCompile,bits] using
    tau_basis (2 : Fin 3) negative (bits c e d)

private theorem h_target (c e d : Bool) :
    act [.h 2] (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
      ((Real.sqrt 2:ℂ)⁻¹) • Qatlib.Foundations.PureStateMath.Ket (bits c e false)+
        (if d then -((Real.sqrt 2:ℂ)⁻¹) else (Real.sqrt 2:ℂ)⁻¹) • Qatlib.Foundations.PureStateMath.Ket (bits c e true) := by
  simp only [act,wordMatrix,List.map_cons,List.map_nil,interpret,reflectionProgramMatrix,
    Matrix.one_mul,reflectionGateMatrix]
  rw [applyGate_wireGate_ket,update_target,update_target]
  cases d <;> simp [Hadamard,bits]

private theorem h_middle (c e d : Bool) :
    act [.h 1] (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
      ((Real.sqrt 2:ℂ)⁻¹) • Qatlib.Foundations.PureStateMath.Ket (bits c false d)+
        (if e then -((Real.sqrt 2:ℂ)⁻¹) else (Real.sqrt 2:ℂ)⁻¹) • Qatlib.Foundations.PureStateMath.Ket (bits c true d) := by
  simp only [act,wordMatrix,List.map_cons,List.map_nil,interpret,reflectionProgramMatrix,
    Matrix.one_mul,reflectionGateMatrix]
  rw [applyGate_wireGate_ket,update_middle,update_middle]
  cases e <;> simp [Hadamard,bits]

private theorem cnot_middle (c e d : Bool) :
    act [.cnot 0 1] (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=Qatlib.Foundations.PureStateMath.Ket (bits c (e ^^ c) d) := by
  have h := applyGate_cnotGate_ket 3 0 1 (by decide) (bits c e d)
  change ApplyGate (cnotGate 3 0 1) (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
    Qatlib.Foundations.PureStateMath.Ket (Function.update (bits c e d) 1 (e ^^ c)) at h
  rw [update_middle] at h
  simpa [act,wordMatrix,interpret,reflectionProgramMatrix,reflectionGateMatrix] using h

private theorem inv_sqrt_sq : ((Real.sqrt 2:ℂ)⁻¹)^2=(1/2:ℂ) := by
  rw [inv_pow,sqrt2_sq]
  norm_num

noncomputable def pauliPhase : Pauli1 → Bool → ℂ
  | .I, _ => 1
  | .X, _ => 1
  | .Y, d => if d then -Complex.I else Complex.I
  | .Z, d => if d then -1 else 1

def pauliBit : Pauli1 → Bool → Bool
  | .I, d => d
  | .X, d => !d
  | .Y, d => !d
  | .Z, d => d

/-- The phase/bit description uses the actual Frozen Pauli convention. -/
theorem pauli_column (p : Pauli1) (d : Bool) :
    ApplyGate (P1 p) (Qatlib.Foundations.PureStateMath.Ket d)=pauliPhase p d • Qatlib.Foundations.PureStateMath.Ket (pauliBit p d) := by
  cases p <;> cases d <;> funext b <;> cases b <;>
    simp [ApplyGate,Matrix.mulVec,dotProduct,P1,pauliPhase,pauliBit,Qatlib.Foundations.PureStateMath.Ket]

set_option maxHeartbeats 800000 in
theorem pauli_basis (outer : Bool) (p : Pauli1) (c e d : Bool) :
    act (pauliInstructions outer p) (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
      if active outer c e then
        pauliPhase p d • Qatlib.Foundations.PureStateMath.Ket (bits c e (pauliBit p d)) else Qatlib.Foundations.PureStateMath.Ket (bits c e d) := by
  cases p with
  | I => simp [pauliInstructions,act,wordMatrix,reflectionProgramMatrix,ApplyGate,
      pauliPhase,pauliBit]
  | X =>
    rw [pauliInstructions,flip_bits]
    cases active outer c e <;> simp [pauliPhase,pauliBit]
  | Y =>
    simp only [pauliInstructions,act_append,tau_target,act_smul,flip_bits]
    cases outer <;> cases c <;> cases e <;> cases d <;>
      simp [active,pauliPhase,pauliBit,zeta,smul_smul,Complex.I_mul_I]
  | Z =>
    simp only [pauliInstructions,act_append,h_target,act_add,act_smul,flip_bits]
    cases outer <;> cases c <;> cases e <;> cases d
    all_goals
      funext z
      simp [active,pauliPhase,pauliBit,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      all_goals ring_nf
      all_goals norm_num [inv_sqrt_sq,sqrt2_sq]
      all_goals ring

set_option maxHeartbeats 800000 in
theorem cz_basis (c e d : Bool) :
    act czInstructions (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
      (if c && e then (-1:ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket (bits c e d) := by
  simp only [czInstructions,act_append,h_middle,act_add,act_smul,cnot_middle]
  cases c <;> cases e <;> cases d
  all_goals
    funext z
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    all_goals ring_nf
    all_goals norm_num [inv_sqrt_sq,sqrt2_sq]
    all_goals ring

theorem sign_basis (outer negative c e d : Bool) :
    act (signInstructions outer negative) (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
      (if negative && active outer c e then (-1:ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket (bits c e d) := by
  cases negative
  · simp [signInstructions,act,wordMatrix,reflectionProgramMatrix,ApplyGate]
  · cases outer
    · have h := padding_basis (1 : Fin 3) (bits c e d)
      simpa [signInstructions,active,act,wordMatrix,run_reflectionCompile,bits] using h
    · simpa [signInstructions,active] using cz_basis c e d

noncomputable def signedPhase (p : Pauli1) (negative selected d : Bool) : ℂ :=
  if selected then (if negative then (-1:ℂ) else 1)*pauliPhase p d else 1

def selectedBit (p : Pauli1) (selected d : Bool) : Bool :=
  if selected then pauliBit p d else d

theorem signed_basis (outer : Bool) (p : Pauli1) (negative c e d : Bool) :
    act (pauliInstructions outer p ++ signInstructions outer negative) (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
      signedPhase p negative (active outer c e) d •
        Qatlib.Foundations.PureStateMath.Ket (bits c e (selectedBit p (active outer c e) d)) := by
  rw [act_append,pauli_basis]
  cases ha : active outer c e
  · simp [ha,sign_basis,signedPhase,selectedBit]
  · simp [ha,act_smul,sign_basis,signedPhase,selectedBit]

theorem ordinary_basis (p : Pauli1) (negative c e d : Bool) :
    act (ordinary p negative) (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
      signedPhase p negative e d • Qatlib.Foundations.PureStateMath.Ket (bits c e (selectedBit p e d)) := by
  simpa only [ordinary,active,Bool.false_eq_true,if_false] using
    signed_basis false p negative c e d

theorem controlled_basis (p : Pauli1) (negative c e d : Bool) :
    act (controlled p negative) (Qatlib.Foundations.PureStateMath.Ket (bits c e d))=
      signedPhase p negative (c && e) d • Qatlib.Foundations.PureStateMath.Ket (bits c e (selectedBit p (c && e) d)) := by
  simpa only [controlled,active,if_true] using signed_basis true p negative c e d

/-- The complete false sector is identity, with no condition on e or data. -/
theorem controlled_false_basis (p : Pauli1) (negative e d : Bool) :
    act (controlled p negative) (Qatlib.Foundations.PureStateMath.Ket (bits false e d))=Qatlib.Foundations.PureStateMath.Ket (bits false e d) := by
  rw [controlled_basis]
  simp [signedPhase,selectedBit]

/-- The true sector is the same ordinary signed Pauli, with arbitrary e/data. -/
theorem controlled_true_basis (p : Pauli1) (negative e d : Bool) :
    act (controlled p negative) (Qatlib.Foundations.PureStateMath.Ket (bits true e d))=
      act (ordinary p negative) (Qatlib.Foundations.PureStateMath.Ket (bits true e d)) := by
  rw [controlled_basis,ordinary_basis]
  simp

private theorem act_ket_apply (w : List (Instruction 3)) (x y : Reg 3) :
    act w (Qatlib.Foundations.PureStateMath.Ket y) x=wordMatrix w x y := by
  simp [act,ApplyGate,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

/-- Full matrix sector law, including arbitrary dirty internal control/data.
Together with the basis formula it retains the outer flag coherently. -/
theorem controlled_matrix_entry (p : Pauli1) (negative : Bool) (x y : Reg 3) :
    wordMatrix (controlled p negative) x y=
      if y 0 then wordMatrix (ordinary p negative) x y
      else (1 : Matrix (Reg 3) (Reg 3) ℂ) x y := by
  cases hc : y 0
  · have hy : bits false (y 1) (y 2)=y := by simpa only [hc] using bits_eta y
    have h := congrFun (controlled_false_basis p negative (y 1) (y 2)) x
    rw [hy,act_ket_apply] at h
    simpa [hc,Qatlib.Foundations.PureStateMath.Ket,Matrix.one_apply] using h
  · have hy : bits true (y 1) (y 2)=y := by simpa only [hc] using bits_eta y
    have h := congrFun (controlled_true_basis p negative (y 1) (y 2)) x
    rw [hy,act_ket_apply,act_ket_apply] at h
    simpa only [hc,if_true] using h

theorem ordinary_unitary (p : Pauli1) (negative : Bool) :
    wordMatrix (ordinary p negative) ∈ Matrix.unitaryGroup (Reg 3) ℂ :=
  reflectionProgramMatrix_unitary _ (ordinary_legal p negative)

theorem controlled_unitary (p : Pauli1) (negative : Bool) :
    wordMatrix (controlled p negative) ∈ Matrix.unitaryGroup (Reg 3) ℂ :=
  reflectionProgramMatrix_unitary _ (controlled_legal p negative)

theorem controlled_resources (p : Pauli1) (negative : Bool) :
    QueryCount (reflectionCompile ((controlled p negative).map interpret))=0 ∧
      GateCount (reflectionCompile ((controlled p negative).map interpret))=
        (controlled p negative).length := by
  exact ⟨queryCount_reflectionCompile _,by rw [gateCount_reflectionCompile,List.length_map]⟩

end QuantumAlgorithmResearch.DenseHistory.FinitePauliCentral
