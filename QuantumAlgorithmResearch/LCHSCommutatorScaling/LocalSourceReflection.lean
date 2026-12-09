import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalSourceModel
import Mathlib.Data.List.FinRange
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! # A paid local reflection about a known basis string

The two source-dependent X tables conjugate the existing clean zero reflection.
All gates have a fixed finite one-wire alphabet or are legal CNOTs. The proof
retains the clean workspace and applies to arbitrary coherent input states.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open Matrix
open scoped Classical BigOperators

private def sourceWires (n : ℕ) (x : Reg n) : List (Fin (n + (n - 1))) :=
  ((List.ofFn (fun i : Fin n => i)).filter (fun i => x i)).map (reflectionDataWire n)

private theorem source_flips_eq (n : ℕ) (x : Reg n) :
    localSourceFlips n x = (sourceWires n x).map (fun w => Sum.inl (w, PauliX)) := by
  unfold localSourceFlips sourceWires
  simp only [List.map_map, Function.comp_def]
  generalize List.ofFn (fun i : Fin n => i) = is
  induction is with
  | nil => rfl
  | cons i is ih => cases hx : x i <;> simp [hx, ih]

private theorem source_wires_nodup (n : ℕ) (x : Reg n) : (sourceWires n x).Nodup := by
  apply List.Nodup.map
  · intro i j h
    exact Fin.ext (congrArg (fun w : Fin (n + (n - 1)) => w.val) h)
  · exact (List.nodup_ofFn.mpr (fun _ _ h => h)).filter _

private theorem source_wire_mem (n : ℕ) (x : Reg n) (j : Fin n) :
    reflectionDataWire n j ∈ sourceWires n x ↔ x j = true := by
  simp only [sourceWires, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨i, ⟨_, hi⟩, he⟩
    have hij : i = j := Fin.ext (congrArg (fun w : Fin (n + (n - 1)) => w.val) he)
    simpa only [hij] using hi
  · intro hj
    exact ⟨j, ⟨List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩, rfl⟩

private theorem source_work_not_mem (n : ℕ) (x : Reg n) (j : Fin (n - 1)) :
    reflectionWorkWire n j ∉ sourceWires n x := by
  intro hj
  obtain ⟨i, _, he⟩ := List.mem_map.mp hj
  have hv := congrArg Fin.val he
  simp only [reflectionDataWire, reflectionWorkWire, Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem source_flips_length (n : ℕ) (x : Reg n) :
    (localSourceFlips n x).length ≤ n := by
  have hfilter (is : List (Fin n)) : (is.filter (fun i => x i)).length ≤ is.length := by
    induction is with
    | nil => simp
    | cons i is ih => cases hx : x i <;> simp [hx] <;> omega
  rw [source_flips_eq, List.length_map]
  simpa only [sourceWires, List.length_map, List.length_ofFn] using
    hfilter (List.ofFn (fun i : Fin n => i))

private theorem source_flips_legal (n : ℕ) (x : Reg n) :
    reflectionLegal (localSourceFlips n x) := by
  rw [source_flips_eq]
  intro g hg
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  exact pauliX_unitary

private theorem source_wire_X_ket (n : ℕ) (w : Fin n) (x : Reg n) :
    ApplyGate (wireGate n w PauliX) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (Function.update x w (!(x w))) := by
  rw [applyGate_wireGate_ket]
  cases hx : x w <;> simp [PauliX, permMatrix]

private theorem source_flip_list_action {n : ℕ} (ws : List (Fin n)) (hw : ws.Nodup)
    (y : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ)
      (reflectionCompile (ws.map (fun w => Sum.inl (w, PauliX)))) (Qatlib.Foundations.PureStateMath.Ket y) =
        Qatlib.Foundations.PureStateMath.Ket (fun j => if j ∈ ws then !(y j) else y j) := by
  induction ws generalizing y with
  | nil => simp [reflectionCompile]
  | cons w ws ih =>
    simp only [List.map_cons, reflectionCompile, run_gate, reflectionGateMatrix]
    rw [source_wire_X_ket]
    change Run 1 (reflectionCompile (ws.map (fun w => Sum.inl (w, PauliX))))
      (Qatlib.Foundations.PureStateMath.Ket (Function.update y w (!(y w)))) = _
    rw [ih hw.tail]
    congr 1
    funext j
    by_cases hj : j = w
    · subst j
      simp [(List.nodup_cons.mp hw).1]
    · simp [hj]

private theorem source_flips_basis (n : ℕ) (x y : Reg n) :
    Run (1 : Matrix (Reg (n + (n - 1))) (Reg (n + (n - 1))) ℂ)
      (reflectionCompile (localSourceFlips n x)) (reflectionEmbed n (Qatlib.Foundations.PureStateMath.Ket y)) =
        reflectionEmbed n (Qatlib.Foundations.PureStateMath.Ket (fun i => y i ^^ x i)) := by
  rw [source_flips_eq, reflectionEmbed_ket,
    source_flip_list_action _ (source_wires_nodup n x), reflectionEmbed_ket]
  congr 1
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [source_wire_mem, reflectionJoin_data]
    cases x j <;> cases y j <;> simp
  · simp only [source_work_not_mem, if_false, reflectionJoin_work]

/-- The paid known-source wire flips are bounded by the data register size. -/
theorem local_source_flips_length (n : ℕ) (x : Reg n) :
    (localSourceFlips n x).length ≤ n := source_flips_length n x

/-- Every known-source flip is an allowed unitary local gate. -/
theorem local_source_flips_legal (n : ℕ) (x : Reg n) :
    reflectionLegal (localSourceFlips n x) := source_flips_legal n x

/-- Actual wire flips act by the known source mask and preserve clean work. -/
theorem local_source_flips_basis (n : ℕ) (x y : Reg n) :
    Run (1 : Matrix (Reg (n + (n - 1))) (Reg (n + (n - 1))) ℂ)
      (reflectionCompile (localSourceFlips n x)) (reflectionEmbed n (Qatlib.Foundations.PureStateMath.Ket y)) =
        reflectionEmbed n (Qatlib.Foundations.PureStateMath.Ket (fun i => y i ^^ x i)) := source_flips_basis n x y

private theorem source_reflection_ket {I : Type*} [Fintype I] [DecidableEq I] (z y : I) :
    ApplyGate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket z))) (Qatlib.Foundations.PureStateMath.Ket y) =
      (if y = z then (1 : ℂ) else -1) • Qatlib.Foundations.PureStateMath.Ket y := by
  rw [applyGate_reflectionAbout]
  change (2 : ℂ) • ((outerProduct (Qatlib.Foundations.PureStateMath.Ket z)) *ᵥ Qatlib.Foundations.PureStateMath.Ket y) - Qatlib.Foundations.PureStateMath.Ket y = _
  rw [outerProduct_mulVec, inner_ket_ket]
  by_cases h : y = z
  · subst y
    simp
    module
  · rw [if_neg (Ne.symm h), zero_smul, smul_zero, zero_sub, if_neg h]
    simp

private theorem source_basis_action (n : ℕ) (x y : Reg n) :
    Run (1 : Matrix (Reg (n + (n - 1))) (Reg (n + (n - 1))) ℂ)
      (reflectionCompile (localSourceSteps n x)) (reflectionEmbed n (Qatlib.Foundations.PureStateMath.Ket y)) =
        reflectionEmbed n (ApplyGate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket x))) (Qatlib.Foundations.PureStateMath.Ket y)) := by
  have hcancel : (fun i => (y i ^^ x i) ^^ x i) = y := by
    funext i
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hzero : (fun i => y i ^^ x i) = (fun _ => false) ↔ y = x := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      cases hy : y i <;> cases hx : x i <;> simp_all
    · intro h
      subst y
      funext i
      exact Bool.xor_self _
  simp only [localSourceSteps, reflectionCompile_append, run_append]
  rw [source_flips_basis,
    (local_zero_reflection_clean_semantics_and_cost n).2.2.2,
    source_reflection_ket, reflectionEmbed_smul, run_reflectionCompile_smul,
    source_flips_basis, source_reflection_ket, reflectionEmbed_smul]
  simp only [hcancel, hzero]

private def sourceGateAllowed {n : ℕ} : ReflectionGate n → Prop
  | .inl (_, U) => sourceOneWireAlphabet U
  | .inr _ => True

private def sourceAllowed {n : ℕ} (gs : List (ReflectionGate n)) : Prop :=
  ∀ g ∈ gs, sourceGateAllowed g

private theorem source_allowed_append {n : ℕ} (gs hs : List (ReflectionGate n)) :
    sourceAllowed (gs ++ hs) ↔ sourceAllowed gs ∧ sourceAllowed hs := by
  simp only [sourceAllowed, List.mem_append, or_imp, forall_and]

private theorem source_rz_adjoint (θ : ℝ) : (Rz θ)ᴴ = Rz (-θ) := by
  rw [Rz, Matrix.diagonal_conjTranspose, Rz]
  congr 1
  funext b
  cases b
  · simp
  · change star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp ((-θ : ℝ) * Complex.I)
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp

private theorem source_alphabet_adjoint (U : Matrix Bool Bool ℂ)
    (hU : sourceOneWireAlphabet U) : sourceOneWireAlphabet Uᴴ := by
  have hx : PauliXᴴ = PauliX :=
    permMatrix_conjTranspose (fun b : Bool => by cases b <;> rfl)
  have hz : (Rz Real.pi)ᴴ = Rz Real.pi := by
    ext a b
    cases a <;> cases b <;>
      simp [Rz, Matrix.conjTranspose_apply, Complex.exp_pi_mul_I]
  rcases hU with rfl | rfl | rfl | rfl | rfl
  · simp [sourceOneWireAlphabet, hadamard_conjTranspose]
  · simp [sourceOneWireAlphabet, hx]
  · exact Or.inr (Or.inr (Or.inr (Or.inl (source_rz_adjoint _))))
  · apply Or.inr; apply Or.inr; apply Or.inl
    simp [tGateAdj, tGate, source_rz_adjoint]
  · exact Or.inr (Or.inr (Or.inr (Or.inr hz)))

private theorem source_allowed_adjoint {n : ℕ} (gs : List (ReflectionGate n))
    (hgs : sourceAllowed gs) : sourceAllowed (reflectionAdjoint gs) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  have hh := hgs g' (List.mem_reverse.mp hg')
  rcases g' with ⟨w, U⟩ | ⟨c, t⟩
  · exact source_alphabet_adjoint U hh
  · trivial

private theorem source_toffoli_allowed {n : ℕ} (a b t : Fin n) :
    sourceAllowed (toffoliLocalSteps a b t) := by
  intro g hg
  simp only [toffoliLocalSteps, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals simp [sourceGateAllowed, sourceOneWireAlphabet]

private theorem source_and_stage_allowed (n : ℕ) (i : Fin (n - 1)) :
    sourceAllowed (localAndStage n i) := by
  unfold localAndStage
  split <;> exact source_toffoli_allowed _ _ _

private theorem source_and_prefix_allowed (n m : ℕ) : sourceAllowed (localAndPrefix n m) := by
  induction m with
  | zero => simp [localAndPrefix, sourceAllowed]
  | succ m ih =>
    rw [localAndPrefix, source_allowed_append]
    refine ⟨ih, ?_⟩
    split
    · exact source_and_stage_allowed n _
    · simp [sourceAllowed]

private theorem source_flip_prefix_allowed (n m : ℕ) :
    sourceAllowed (reflectionFlipPrefix n m) := by
  induction m with
  | zero => simp [reflectionFlipPrefix, sourceAllowed]
  | succ m ih =>
    rw [reflectionFlipPrefix, source_allowed_append]
    refine ⟨ih, ?_⟩
    split <;> simp [sourceAllowed, sourceGateAllowed, sourceOneWireAlphabet]

private theorem source_zero_allowed (n : ℕ) : sourceAllowed (localZeroReflectionSteps n) := by
  have hflip : sourceAllowed (reflectionDataFlips n) := source_flip_prefix_allowed n n
  have hand : sourceAllowed (localAndSteps n) := source_and_prefix_allowed n (n - 1)
  have hadj := source_allowed_adjoint _ hand
  unfold localZeroReflectionSteps
  split
  · simp [sourceAllowed]
  · split
    · simp [sourceAllowed, sourceGateAllowed, sourceOneWireAlphabet]
    · simp only [source_allowed_append]
      refine ⟨⟨⟨⟨⟨hflip, hand⟩, ?_⟩, hadj⟩, hflip⟩, ?_⟩
      all_goals simp [sourceAllowed, sourceGateAllowed, sourceOneWireAlphabet]

private theorem source_flips_allowed (n : ℕ) (x : Reg n) :
    sourceAllowed (localSourceFlips n x) := by
  rw [source_flips_eq]
  intro g hg
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  exact Or.inr (Or.inl rfl)

/-- G40: the actual finite local table reflects about the known basis source,
restores the clean workspace, and pays for both source flip tables. -/
theorem local_source_reflection_actual (n : ℕ) (x : Reg n) :
    let gs := localSourceSteps n x
    reflectionLegal gs ∧ gs.length ≤ 34 * n + 4 ∧
    (∀ w U, Sum.inl (w, U) ∈ gs → sourceOneWireAlphabet U) ∧
    QueryCount (reflectionCompile gs) = 0 ∧
    GateCount (reflectionCompile gs) = gs.length ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg n),
      Run (1 : Matrix (Reg (n + (n - 1))) (Reg (n + (n - 1))) ℂ)
        (reflectionCompile gs) (reflectionEmbed n ψ) =
          reflectionEmbed n (ApplyGate (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket x))) ψ)) := by
  dsimp only
  have hfl := source_flips_legal n x
  have hzero := (local_zero_reflection_clean_semantics_and_cost n).1
  have halphabet : sourceAllowed (localSourceSteps n x) := by
    rw [localSourceSteps, source_allowed_append, source_allowed_append]
    exact ⟨⟨source_flips_allowed n x, source_zero_allowed n⟩, source_flips_allowed n x⟩
  refine ⟨?_, ?_, ?_, queryCount_reflectionCompile _, gateCount_reflectionCompile _, ?_⟩
  · rw [localSourceSteps, reflectionLegal_append, reflectionLegal_append]
    exact ⟨⟨hfl, hzero⟩, hfl⟩
  · have hlength := source_flips_length n x
    have hcost : localReflectionCost n ≤ 32 * n + 4 := by
      unfold localReflectionCost
      split_ifs <;> omega
    simp only [localSourceSteps, List.length_append, localZeroReflectionSteps_length]
    omega
  · intro w U hU
    exact halphabet (.inl (w, U)) hU
  · intro ψ
    conv_lhs => rw [state_ket_expansion ψ]
    rw [reflectionEmbed_sum, run_reflectionCompile_sum]
    simp only [reflectionEmbed_smul, run_reflectionCompile_smul, source_basis_action]
    conv_rhs => arg 2; arg 2; rw [state_ket_expansion ψ]
    simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul, reflectionEmbed_sum,
      reflectionEmbed_smul]

end QuantumAlgorithmResearch.LCHSCommutatorScaling
