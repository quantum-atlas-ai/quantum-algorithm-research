import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonPhase
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonOrder
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.RiskEstimation.PolyRotation

/-!
# Actual uniform variable-threshold comparison phase

Forward XOR and static masks expose the unique MSB first difference. The
corrected clean-AND rotation restores its entire workspace; the actual mask
and compute adjoints restore the original input. A final fixed dummy rotation
produces the frozen negative phase exactly when `m ≤ u`, including width zero.
The coherent theorem follows from the same physical basis action by linearity.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators

/-- Same physical layout, allowing arbitrary contents of the difference register. -/
def q1ComparisonPacked (b : ℕ) (m u d : Reg b) (q : Bool) : Reg (4*b+1) :=
  fun w => if h : w.val < 2*b then q1ComparisonInput b m u q w
    else if h : w.val < 3*b then d ⟨w.val-2*b, by omega⟩
    else q1ComparisonInput b m u q w

private theorem packed_m (b : ℕ) (m u d : Reg b) (q : Bool) (i : Fin b) :
    q1ComparisonPacked b m u d q (q1ComparisonMWire b i) = m i := by
  have := i.isLt
  simp [q1ComparisonPacked, q1ComparisonInput, q1ComparisonMWire,
    show i.val < 2*b by omega, i.isLt]
private theorem packed_u (b : ℕ) (m u d : Reg b) (q : Bool) (i : Fin b) :
    q1ComparisonPacked b m u d q (q1ComparisonUWire b i) = u i := by
  have hi := i.isLt
  have h₀ : ¬ b+i.val < b := by omega
  have h₁ : b+i.val < 2*b := by omega
  simp [q1ComparisonPacked, q1ComparisonInput, q1ComparisonUWire, h₀, h₁]
private theorem packed_d (b : ℕ) (m u d : Reg b) (q : Bool) (i : Fin b) :
    q1ComparisonPacked b m u d q (q1ComparisonDiffWire b i) = d i := by
  have hi := i.isLt
  have h₀ : ¬ 2*b+i.val < 2*b := by omega
  have h₁ : 2*b+i.val < 3*b := by omega
  simp [q1ComparisonPacked, q1ComparisonDiffWire, h₀, h₁]
private theorem packed_work (b : ℕ) (m u d : Reg b) (q : Bool) (i : Fin b) :
    q1ComparisonPacked b m u d q (q1ComparisonWorkWire b i) = false := by
  have hi := i.isLt
  have h₀ : ¬ 3*b+i.val < b := by omega
  have h₁ : ¬ 3*b+i.val < 2*b := by omega
  have h₂ : ¬ 3*b+i.val < 3*b := by omega
  have h₃ : 3*b+i.val ≠ 4*b := by omega
  simp [q1ComparisonPacked, q1ComparisonInput, q1ComparisonWorkWire, h₀, h₁, h₂, h₃]
private theorem packed_dummy (b : ℕ) (m u d : Reg b) (q : Bool) :
    q1ComparisonPacked b m u d q (q1ComparisonDummyWire b) = q := by
  have h₀ : ¬ 4*b < 2*b := by omega
  have h₁ : ¬ 4*b < 3*b := by omega
  have h₂ : ¬ 4*b < b := by omega
  simp [q1ComparisonPacked, q1ComparisonInput, q1ComparisonDummyWire, h₀,h₁,h₂]
private theorem packed_zero (b : ℕ) (m u : Reg b) (q : Bool) :
    q1ComparisonPacked b m u (ZeroStr b) q = q1ComparisonInput b m u q := by
  funext w
  by_cases h₀ : w.val < 2*b
  · simp [q1ComparisonPacked, h₀]
  · by_cases h₁ : w.val < 3*b
    · have h₂ : ¬ w.val < b := by omega
      have h₃ : w.val ≠ 4*b := by omega
      simp [q1ComparisonPacked, q1ComparisonInput, h₀, h₁, h₂, h₃, ZeroStr]
    · simp [q1ComparisonPacked, h₀, h₁]

private theorem packed_update_diff (b : ℕ) (m u d : Reg b) (q v : Bool) (i : Fin b) :
    Function.update (q1ComparisonPacked b m u d q) (q1ComparisonDiffWire b i) v =
      q1ComparisonPacked b m u (Function.update d i v) q := by
  funext w
  by_cases hw : w = q1ComparisonDiffWire b i
  · subst w
    simp [packed_d]
  · rw [Function.update_of_ne hw]
    by_cases h₀ : w.val < 2*b
    · simp [q1ComparisonPacked, h₀]
    · by_cases h₁ : w.val < 3*b
      · have he : (⟨w.val-2*b, by omega⟩ : Fin b) ≠ i := by
          intro h
          apply hw
          apply Fin.ext
          have hval : w.val - 2*b = i.val := congrArg Fin.val h
          change w.val = 2*b + i.val
          omega
        simp [q1ComparisonPacked, h₀, h₁, Function.update_of_ne he]
      · simp [q1ComparisonPacked, h₀, h₁]

private theorem comparison_pair_transport (b : ℕ) (m u d : Reg b) (q : Bool) (i : Fin b) :
    Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile [.inr (q1ComparisonMWire b i,q1ComparisonDiffWire b i),
        .inr (q1ComparisonUWire b i,q1ComparisonDiffWire b i)])
      (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonPacked b m u d q)) =
    Qatlib.Foundations.PureStateMath.Ket (q1ComparisonPacked b m u
      (Function.update d i (d i ^^ m i ^^ u i)) q) := by
  have hm : q1ComparisonMWire b i ≠ q1ComparisonDiffWire b i := by
    intro h; have := congrArg Fin.val h; dsimp [q1ComparisonMWire,q1ComparisonDiffWire] at this
    have := i.isLt; omega
  have hu : q1ComparisonUWire b i ≠ q1ComparisonDiffWire b i := by
    intro h; have := congrArg Fin.val h; dsimp [q1ComparisonUWire,q1ComparisonDiffWire] at this
    have := i.isLt; omega
  simp only [reflectionCompile, List.map_cons, List.map_nil, reflectionGateMatrix,
    run_gate, run_nil]
  rw [applyGate_cnotGate_ket _ _ _ hm, packed_d, packed_m, packed_update_diff,
    applyGate_cnotGate_ket _ _ _ hu, packed_d, packed_u, packed_update_diff]
  simp

private theorem comparison_compute_list_transport (b : ℕ) (xs : List (Fin b))
    (hx : xs.Nodup) (m u d : Reg b) (q : Bool) :
    Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile (xs.flatMap fun i =>
        [.inr (q1ComparisonMWire b i,q1ComparisonDiffWire b i),
         .inr (q1ComparisonUWire b i,q1ComparisonDiffWire b i)]))
      (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonPacked b m u d q)) =
    Qatlib.Foundations.PureStateMath.Ket (q1ComparisonPacked b m u
      (fun j => d j ^^ (if j ∈ xs then m j ^^ u j else false)) q) := by
  induction xs generalizing d with
  | nil => simp [reflectionCompile]
  | cons i xs ih =>
    have hi := (List.nodup_cons.mp hx).1
    have ht := (List.nodup_cons.mp hx).2
    rw [List.flatMap_cons, reflectionCompile_append, run_append,
      comparison_pair_transport, ih ht]
    congr 2
    funext j
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp [hji]

/-- Forward execution of all physical CNOTs computes the actual XOR register. -/
theorem q1_comparison_compute_basis (b : ℕ) (m u : Reg b) (q : Bool) :
    Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile (q1ComparisonComputeSteps b))
      (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u q)) =
      Qatlib.Foundations.PureStateMath.Ket (q1ComparisonPacked b m u (fun i => m i ^^ u i) q) := by
  rw [← packed_zero]
  simpa [q1ComparisonComputeSteps, ZeroStr] using
    comparison_compute_list_transport b (List.finRange b) (List.nodup_finRange b)
      m u (ZeroStr b) q

private def flipList {n : ℕ} (ws : List (Fin n)) (x : Reg n) : Reg n :=
  fun w => if w ∈ ws then !(x w) else x w

private theorem wire_x_basis {n : ℕ} (w : Fin n) (x : Reg n) :
    ApplyGate (wireGate n w PauliX) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (Function.update x w (!(x w))) := by
  rw [applyGate_wireGate_ket]
  cases hx : x w <;> simp [PauliX, permMatrix]

private theorem x_list_transport {n : ℕ} (ws : List (Fin n)) (hws : ws.Nodup) (x : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ)
      (reflectionCompile (ws.map fun w => .inl (w,PauliX))) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (flipList ws x) := by
  induction ws generalizing x with
  | nil =>
    have hz : flipList ([] : List (Fin n)) x = x := by
      funext j
      simp [flipList]
    simp [reflectionCompile, hz]
  | cons w ws ih =>
    have hn := (List.nodup_cons.mp hws).1
    simp only [List.map_cons, reflectionCompile, List.map_cons, run_gate,
      reflectionGateMatrix]
    rw [wire_x_basis]
    change Run _ (reflectionCompile (ws.map fun w => .inl (w,PauliX))) _ = _
    rw [ih (List.nodup_cons.mp hws).2]
    congr 1
    funext j
    by_cases hj : j = w
    · subst j
      simp [flipList, hn]
    · simp [flipList, hj]

private theorem mask_bounds (b : ℕ) (i : Fin b) (w : Fin (4*b+1))
    (hw : w ∈ q1ComparisonPrefix b i ++ [q1ComparisonUWire b i]) : w.val < 3*b := by
  rcases List.mem_append.mp hw with hp | hu
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    have := j.isLt; have := i.isLt
    dsimp [q1ComparisonDiffWire]; omega
  · have := List.mem_singleton.mp hu
    subst w
    dsimp [q1ComparisonUWire]
    have := i.isLt; omega

private theorem mask_nodup (b : ℕ) (i : Fin b) :
    (q1ComparisonPrefix b i ++ [q1ComparisonUWire b i]).Nodup := by
  apply List.nodup_append'.2
  refine ⟨?_, by simp, ?_⟩
  · unfold q1ComparisonPrefix
    apply (List.nodup_map_iff ?_).2 (List.nodup_finRange _)
    intro j k h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp [q1ComparisonDiffWire] at this
    omega
  · intro w hw hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
    have he := List.mem_singleton.mp hu
    have := congrArg Fin.val he
    dsimp [q1ComparisonDiffWire,q1ComparisonUWire] at this
    have := j.isLt; have := i.isLt; omega

private theorem prefix_diff_mem (b : ℕ) (i j : Fin b) :
    q1ComparisonDiffWire b j ∈ q1ComparisonPrefix b i ↔ j.val < i.val := by
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := List.mem_map.mp h
    have hv := congrArg Fin.val hk
    dsimp [q1ComparisonDiffWire] at hv
    have := k.isLt
    omega
  · intro h
    apply List.mem_map.mpr
    refine ⟨⟨j.val,h⟩, by simp, ?_⟩
    rfl

private theorem masked_controls_event (b : ℕ) (m u : Reg b) (q : Bool) (i : Fin b) :
    subsetControlTrue (q1ComparisonControls b i)
      (flipList (q1ComparisonPrefix b i ++ [q1ComparisonUWire b i])
        (q1ComparisonPacked b m u (fun j => m j ^^ u j) q)) = true ↔
      q1ComparisonFirstDifference b m u i := by
  have hm : q1ComparisonMWire b i ∉ q1ComparisonPrefix b i ++ [q1ComparisonUWire b i] := by
    intro h
    rcases List.mem_append.mp h with hp | hu
    · obtain ⟨j,_,hj⟩ := List.mem_map.mp hp
      have := congrArg Fin.val hj
      dsimp [q1ComparisonDiffWire,q1ComparisonMWire] at this
      have := i.isLt; omega
    · have := congrArg Fin.val (List.mem_singleton.mp hu)
      dsimp [q1ComparisonMWire,q1ComparisonUWire] at this
      have := i.isLt; omega
  have hd (j : Fin b) : q1ComparisonDiffWire b j ≠ q1ComparisonUWire b i := by
    intro h; have := congrArg Fin.val h
    dsimp [q1ComparisonDiffWire,q1ComparisonUWire] at this
    have := i.isLt; omega
  have hv (j : Fin b) :
      flipList (q1ComparisonPrefix b i ++ [q1ComparisonUWire b i])
        (q1ComparisonPacked b m u (fun j => m j ^^ u j) q)
        (q1ComparisonDiffWire b j) =
      if j.val < i.val then !(m j ^^ u j) else m j ^^ u j := by
    simp [flipList, packed_d, prefix_diff_mem, hd]
  have hmasked_m :
      flipList (q1ComparisonPrefix b i ++ [q1ComparisonUWire b i])
        (q1ComparisonPacked b m u (fun j => m j ^^ u j) q)
        (q1ComparisonMWire b i) = m i := by
    simp only [flipList, if_neg hm, packed_m]
  have hmasked_u :
      flipList (q1ComparisonPrefix b i ++ [q1ComparisonUWire b i])
        (q1ComparisonPacked b m u (fun j => m j ^^ u j) q)
        (q1ComparisonUWire b i) = !(u i) := by
    have hu : q1ComparisonUWire b i ∈
        q1ComparisonPrefix b i ++ [q1ComparisonUWire b i] := by simp
    simp only [flipList, if_pos hu, packed_u]
  -- Keep the prefix-all lambda folded so its difference-wire instances match hv.
  simp only [subsetControlTrue, q1ComparisonControls, List.all_append,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    hmasked_m, hmasked_u, Bool.not_eq_true_eq_eq_false]
  unfold q1ComparisonFirstDifference
  constructor
  · rintro ⟨hp, hm, hu⟩
    refine ⟨?_,hm,hu⟩
    intro j hj
    have ht := List.all_eq_true.mp hp (q1ComparisonDiffWire b j)
      ((prefix_diff_mem b i j).2 hj)
    rw [hv, if_pos hj] at ht
    cases h₁ : m j <;> cases h₂ : u j <;> simp_all
  · rintro ⟨hp,hm,hu⟩
    refine ⟨?_,hm,hu⟩
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
    have hj := j.isLt
    rw [hv, if_pos hj, hp _ hj]
    simp

private theorem adjoint_uncomputes {n : ℕ} (gs : List (ReflectionGate n))
    (hg : reflectionLegal gs) (x y : Reg n)
    (hxy : Run (1 : Matrix (Reg n) (Reg n) ℂ) (reflectionCompile gs) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket y) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (reflectionCompile (reflectionAdjoint gs))
      (Qatlib.Foundations.PureStateMath.Ket y) = Qatlib.Foundations.PureStateMath.Ket x := by
  rw [← hxy, run_reflectionCompile, run_reflectionCompile, reflectionAdjoint_matrix gs hg,
    ← applyGate_mul]
  have hu := Matrix.mem_unitaryGroup_iff'.mp (reflectionProgramMatrix_unitary gs hg)
  simp only [Matrix.star_eq_conjTranspose] at hu
  rw [hu, applyGate_one]

private theorem rotation_two_pi : qubitEulerRotation (2*Real.pi) = -(1 : Matrix Bool Bool ℂ) := by
  ext a b
  cases a <;> cases b <;>
    norm_num [qubitEulerRotation, Matrix.one_apply, show (2*Real.pi)/2 = Real.pi by ring]

private theorem multi_wire_neg {n : ℕ} (t : Fin n) (x : Reg n) (φ : Qatlib.Foundations.PureStateMath.QState Bool) :
    multiWireState t x (-φ) = -multiWireState t x φ := by
  rw [← neg_one_smul ℂ φ, multiWireState_smul, neg_one_smul]

private theorem subset_phase_basis {n : ℕ} (S : List (Fin n)) (t : Fin n)
    (ws : List (Fin n)) (hf : subsetRotationFrameCorrected S t ws)
    (x : Reg n) (hw : ∀ w∈ws,x w=false) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ)
      (reflectionCompile (subsetRotationStepsCorrected S t ws (2*Real.pi))) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if subsetControlTrue S x then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  have hs := (subset_rotation_actual_table_semantics_cost_corrected n S t ws
    (2*Real.pi) hf).2.2 x (Qatlib.Foundations.PureStateMath.Ket (x t)) hw
  rw [multiWireState_ket] at hs
  rw [hs,rotation_two_pi]
  cases ha : subsetControlTrue S x <;>
    simp [ApplyGate, Matrix.neg_mulVec, multi_wire_neg]

private theorem mask_legal_semantics (b : ℕ) (i : Fin b) :
    reflectionLegal (q1ComparisonMask b i) := by
  intro g hg
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
  exact pauliX_unitary

/-- Every actual masked term restores the entire XOR state, including shared AND work. -/
theorem q1_comparison_term_basis (b : ℕ) (m u : Reg b) (q : Bool) (i : Fin b) :
    let x := q1ComparisonPacked b m u (fun j => m j ^^ u j) q
    Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile (q1ComparisonTermSteps b i)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if q1ComparisonFirstDifference b m u i then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  dsimp only
  let x := q1ComparisonPacked b m u (fun j => m j ^^ u j) q
  let y := flipList (q1ComparisonPrefix b i ++ [q1ComparisonUWire b i]) x
  have hm : Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile (q1ComparisonMask b i)) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket y :=
    x_list_transport _ (mask_nodup b i) x
  have hc : ∀ w∈q1ComparisonWorks b,y w=false := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
    have hn : q1ComparisonWorkWire b j ∉
        q1ComparisonPrefix b i ++ [q1ComparisonUWire b i] := by
      intro h
      have hb := mask_bounds b i _ h
      dsimp [q1ComparisonWorkWire] at hb
      omega
    simp [y,flipList,hn,x,packed_work]
  have hi := adjoint_uncomputes (q1ComparisonMask b i) (mask_legal_semantics b i) x y hm
  rw [q1ComparisonTermSteps, reflectionCompile_append, reflectionCompile_append,
    run_append, run_append,hm,
    subset_phase_basis _ _ _ (q1_comparison_subset_frame b i) _ hc,
    run_reflectionCompile_smul,hi]
  congr 1
  have he := masked_controls_event b m u q i
  by_cases hd : q1ComparisonFirstDifference b m u i
  · have ht : subsetControlTrue (q1ComparisonControls b i) y = true := he.mpr hd
    simp [hd, ht]
  · have hn : subsetControlTrue (q1ComparisonControls b i) y = false := by
      cases h : subsetControlTrue (q1ComparisonControls b i) y
      · rfl
      · exact False.elim (hd (he.mp h))
    simp [hd,hn]

private theorem compute_legal_semantics (b : ℕ) : reflectionLegal (q1ComparisonComputeSteps b) := by
  intro g hg
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  all_goals
    intro h
    have hv := congrArg Fin.val h
    dsimp [q1ComparisonMWire,q1ComparisonUWire,q1ComparisonDiffWire] at hv
    have := i.isLt
    omega

private theorem comparison_terms_transport (b : ℕ) (xs : List (Fin b))
    (m u : Reg b) (q : Bool) :
    let x := q1ComparisonPacked b m u (fun j => m j ^^ u j) q
    Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile (xs.flatMap (q1ComparisonTermSteps b))) (Qatlib.Foundations.PureStateMath.Ket x) =
      (xs.map fun i => if q1ComparisonFirstDifference b m u i then (-1 : ℂ) else 1).prod • Qatlib.Foundations.PureStateMath.Ket x := by
  dsimp only
  induction xs with
  | nil => simp [reflectionCompile]
  | cons i xs ih =>
    rw [List.flatMap_cons, reflectionCompile_append, run_append,
      q1_comparison_term_basis,run_reflectionCompile_smul,ih]
    simp only [List.map_cons,List.prod_cons,smul_smul]

/-- Actual variable-threshold basis phase, restoring every work bit; includes width zero. -/
theorem q1_comparison_phase_basis (b : ℕ) (m u : Reg b) (q : Bool) :
    Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile (q1ComparisonPhaseSteps b))
      (Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u q)) =
    (if (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val then (-1 : ℂ) else 1) •
      Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b m u q) := by
  let x := q1ComparisonPacked b m u (fun i => m i ^^ u i) q
  have hi := adjoint_uncomputes (q1ComparisonComputeSteps b) (compute_legal_semantics b)
    (q1ComparisonInput b m u q) x (q1_comparison_compute_basis b m u q)
  have hd : Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile [.inl (q1ComparisonDummyWire b,qubitEulerRotation (2*Real.pi))])
      (Qatlib.Foundations.PureStateMath.Ket x) = (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket x := by
    simp only [reflectionCompile,List.map_cons,List.map_nil,run_gate,run_nil,reflectionGateMatrix]
    rw [← multiWireState_ket (q1ComparisonDummyWire b) x,multiWireState_single,rotation_two_pi]
    simp [ApplyGate, Matrix.neg_mulVec, multi_wire_neg]
  rw [q1ComparisonPhaseSteps,reflectionCompile_append,reflectionCompile_append,
    reflectionCompile_append,run_append,run_append,run_append,
    q1_comparison_compute_basis,comparison_terms_transport,
    run_reflectionCompile_smul,hd]
  simp only [run_reflectionCompile_smul]
  rw [hi]
  simp only [smul_smul]
  rw [← List.ofFn_eq_map,List.prod_ofFn,q1_comparison_first_difference_product]
  by_cases h : (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val <;> simp [h]

/-- Same physical phase action for an arbitrary coherent clean-work input. -/
theorem q1_comparison_phase_coherent (b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState ((Reg b × Reg b) × Bool)) :
    Run (1 : Matrix (Reg (4*b+1)) (Reg (4*b+1)) ℂ)
      (reflectionCompile (q1ComparisonPhaseSteps b)) (q1ComparisonEmbed b ψ) =
    q1ComparisonEmbed b (fun p =>
      (if (bitVecEquiv b p.1.1).val ≤ (bitVecEquiv b p.1.2).val then (-1 : ℂ) else 1) * ψ p) := by
  simp only [q1ComparisonEmbed,run_reflectionCompile_sum,run_reflectionCompile_smul,
    q1_comparison_phase_basis,smul_smul]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun c : ℂ => c • Qatlib.Foundations.PureStateMath.Ket (q1ComparisonInput b p.1.1 p.1.2 p.2))
    (mul_comm _ _)

end QuantumAlgorithmResearch.RitzQuantumAccess
