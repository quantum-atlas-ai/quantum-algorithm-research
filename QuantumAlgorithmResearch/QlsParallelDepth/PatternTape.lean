module

public import QuantumAlgorithmResearch.QlsParallelDepth.RegisterTape

/-!

A fixed gate word XORs a public bit pattern match into a caller flag.
Its controls may be quantum data. It restores every temporary bit.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.PatternTape

open FixedGates PhysicalTape RegisterTape

/-- Propagate the conjunction with one literal to the next carry. -/
def cell {n : ℕ} (a c t : Fin n) (b : Bool) : List (Gate n) :=
  if b then toffoli a c t else [.x a] ++ toffoli a c t ++ [.x a]

theorem x_action {n : ℕ} (a : Fin n) (x : Reg n) :
    FixedGates.run [Gate.x a] (Ket x) = Ket (Function.update x a (!x a)) := by
  change ApplyGate (wireGate n a PauliX) (Ket x) = _
  rw [applyGate_wireGate_ket]
  cases x a <;> simp [PauliX, permMatrix]

theorem cx_action {n : ℕ} (a t : Fin n) (hat : a ≠ t) (x : Reg n) :
    FixedGates.run [Gate.cx a t] (Ket x) = Ket (Function.update x t (x t ^^ x a)) :=
  applyGate_cnotGate_ket n a t hat x

theorem toffoli_action {n : ℕ} (a c t : Fin n) (hac : a ≠ c) (hat : a ≠ t) (hct : c ≠ t)
    (x : Reg n) :
    FixedGates.run (toffoli a c t) (Ket x) =
      Ket (Function.update x t (x t ^^ (x a && x c))) := by
  unfold FixedGates.run
  rw [toffoli_denote]
  exact (local_toffoli_fifteen_exact _ _ _ _ hac hat hct).2.2 x

theorem cell_action {n : ℕ} (a c t : Fin n) (b : Bool)
    (hac : a ≠ c) (hat : a ≠ t) (hct : c ≠ t) (x : Reg n) :
    FixedGates.run (cell a c t b) (Ket x) =
      Ket (Function.update x t (x t ^^ ((x a == b) && x c))) := by
  cases b with
  | true =>
    change FixedGates.run (toffoli a c t) (Ket x) = _
    rw [toffoli_action a c t hac hat hct]
    simp
  | false =>
    change FixedGates.run ([Gate.x a] ++ toffoli a c t ++ [Gate.x a]) (Ket x) = _
    rw [FixedGates.run_append, FixedGates.run_append, x_action,
      toffoli_action a c t hac hat hct, x_action]
    congr 1
    funext i
    by_cases hi : i = t
    · subst i
      simp [Function.update_of_ne hat, Function.update_of_ne hat.symm, Function.update_of_ne hac.symm]
    · by_cases ha : i = a
      · subst i
        simp [Function.update_of_ne hat]
      · simp [Function.update_of_ne ha, Function.update_of_ne hi]

theorem cell_legal {n : ℕ} (a c t : Fin n) (b : Bool) (hac : a ≠ c) (hat : a ≠ t) (hct : c ≠ t) :
    reflectionLegal ((cell a c t b).map denote) := by
  have h := toffoliLocalSteps_legal a c t hac hat hct
  cases b
  · have hx : reflectionLegal ([Gate.x a].map denote) := by
      simp [reflectionLegal, reflectionGateLegal, denote, pauliX_unitary]
    change reflectionLegal (([Gate.x a] ++ toffoli a c t ++ [Gate.x a]).map denote)
    simp only [List.map_append, reflectionLegal_append, toffoli_denote]
    exact ⟨⟨hx, h⟩, hx⟩
  · change reflectionLegal ((toffoli a c t).map denote)
    simpa only [toffoli_denote] using h

theorem cell_length {n : ℕ} (a c t : Fin n) (b : Bool) : (cell a c t b).length ≤ 17 := by
  cases b
  · change 17 ≤ 17
    exact le_rfl
  · change 15 ≤ 17
    omega

/-- Match the first given number of literal positions. -/
def matchesBefore {n k : ℕ} (ctl : Register n k) (bits : BitVec k) (x : Reg n) (stop : ℕ) : Prop :=
  ∀ i : Fin k, i.val < stop → x (ctl i) = bits.getLsb i

theorem prefix_zero {n k : ℕ} (ctl : Register n k) (bits : BitVec k) (x : Reg n) :
    matchesBefore ctl bits x 0 := fun _ hi => (Nat.not_lt_zero _ hi).elim

theorem prefix_succ {n k : ℕ} (ctl : Register n k) (bits : BitVec k) (x : Reg n)
    (i : Fin k) :
    matchesBefore ctl bits x (i.val + 1) ↔ matchesBefore ctl bits x i.val ∧ x (ctl i) = bits.getLsb i := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h, he⟩ j hj
    by_cases hj' : j.val < i.val
    · exact h j hj'
    · have e : j = i := Fin.ext (by omega)
      simpa only [e] using he

/-- The public scan emits one fixed cell per literal. -/
def forward {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (bits : BitVec k) (start : ℕ) : ℕ → List (Gate n)
  | 0 => []
  | count + 1 =>
    if h : start < k then
      cell (ctl ⟨start, h⟩) (work ⟨start, by omega⟩) (work ⟨start + 1, by omega⟩)
        (bits.getLsb ⟨start, h⟩) ++ forward ctl work bits (start + 1) count
    else []

/-- A compute-copy-uncompute pattern decoder on the physical wire bank. -/
def word {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (bits : BitVec k) (flag : Fin n) : List (Gate n) :=
  let f := [Gate.x (work 0)] ++ forward ctl work bits 0 k
  f ++ [Gate.cx (work (Fin.last k)) flag] ++ FixedGates.adjoint f

/-- A partial calculation has a carry on each visited wire. Unvisited
workspace is zero and spectator wires are taken from the original input. -/
noncomputable def frame {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (bits : BitVec k) (x : Reg n) (stop : ℕ) : Reg n :=
  insert work x (fun i => if i.val ≤ stop then decide (matchesBefore ctl bits x i.val) else false)

private theorem not_work {n k : ℕ} {ctl : Register n k} {work : Register n (k + 1)}
    (hd : Disjoint (Set.range ctl) (Set.range work)) (i : Fin k) :
    ctl i ∉ Set.range work := fun he => Set.disjoint_left.mp hd ⟨i, rfl⟩ he

theorem frame_ctl {n k : ℕ} {ctl : Register n k} {work : Register n (k + 1)}
    (hd : Disjoint (Set.range ctl) (Set.range work))
    (bits : BitVec k) (x : Reg n) (stop : ℕ) (i : Fin k) :
    frame ctl work bits x stop (ctl i) = x (ctl i) :=
  insert_outside _ _ _ _ (not_work hd i)

theorem frame_work {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (bits : BitVec k) (x : Reg n) (stop : ℕ) (i : Fin (k + 1)) :
    frame ctl work bits x stop (work i) =
      if i.val ≤ stop then decide (matchesBefore ctl bits x i.val) else false :=
  insert_inside _ _ _ _

private theorem frame_step {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (bits : BitVec k) (x : Reg n) (i : Fin k) :
    Function.update (frame ctl work bits x i.val) (work i.succ)
      ((x (ctl i) == bits.getLsb i) && decide (matchesBefore ctl bits x i.val)) =
        frame ctl work bits x (i.val + 1) := by
  funext u
  by_cases h : u = work i.succ
  · subst u
    rw [Function.update_self, frame_work]
    simp [prefix_succ, Bool.and_comm]
    cases x (ctl i) <;> cases bits.getLsb i <;> rfl
  · rw [Function.update_of_ne h]
    by_cases hu : u ∈ Set.range work
    · obtain ⟨j, rfl⟩ := hu
      have hj : j.val ≠ i.val + 1 := fun he => h (congrArg work (Fin.ext he))
      have hk : j.val ≤ i.val + 1 ↔ j.val ≤ i.val := by omega
      simp only [frame_work, hk]
    · unfold frame
      rw [insert_outside _ _ _ _ hu, insert_outside _ _ _ _ hu]

/-- Each visited cell is legal and costs at most seventeen gates. -/
theorem forward_correct {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (hd : Disjoint (Set.range ctl) (Set.range work))
    (bits : BitVec k) (x : Reg n) (start count : ℕ) (h : start + count ≤ k) :
    let f := forward ctl work bits start count
    reflectionLegal (f.map denote) ∧ f.length ≤ 17 * count ∧
      FixedGates.run f (Ket (frame ctl work bits x start)) =
        Ket (frame ctl work bits x (start + count)) := by
  induction count generalizing start with
  | zero => simp [forward, FixedGates.run, reflectionCompile, reflectionLegal]
  | succ count ih =>
    have hs : start < k := by omega
    let i : Fin k := ⟨start, hs⟩
    let a := ctl i
    let c := work i.castSucc
    let t := work i.succ
    have hac : a ≠ c := fun he => not_work hd i ⟨i.castSucc, he.symm⟩
    have hat : a ≠ t := fun he => not_work hd i ⟨i.succ, he.symm⟩
    have hct : c ≠ t := fun he => by
      have hv := congrArg Fin.val (work.injective he)
      change start = start + 1 at hv
      omega
    obtain ⟨hl, hc, hr⟩ := ih (start + 1) (by omega)
    simp only [forward, dite_eq_left hs, List.map_append, reflectionLegal_append, List.length_append]
    change (_ ∧ _) ∧ (cell a c t (bits.getLsb i)).length + _ ≤ _ ∧
      FixedGates.run (cell a c t (bits.getLsb i) ++ _) (Ket (frame ctl work bits x start)) = _
    refine ⟨⟨cell_legal _ _ _ _ hac hat hct, hl⟩, ?_, ?_⟩
    · have hCell := cell_length a c t (bits.getLsb i)
      omega
    · rw [FixedGates.run_append, cell_action a c t (bits.getLsb i) hac hat hct]
      change FixedGates.run (forward ctl work bits (start + 1) count)
        (Ket (Function.update _ (work i.succ)
          (frame ctl work bits x start (work i.succ) ^^
            ((frame ctl work bits x start (ctl i) == bits.getLsb i) &&
              frame ctl work bits x start (work i.castSucc))))) = _
      have hzero : frame ctl work bits x start (work i.succ) = false := by
        rw [frame_work]
        change (if start + 1 ≤ start then _ else _) = false
        exact ite_eq_right (by omega)
      have hcarry : frame ctl work bits x start (work i.castSucc) =
          decide (matchesBefore ctl bits x i.val) := by
        rw [frame_work]
        exact ite_eq_left (show i.val ≤ start from le_rfl)
      rw [frame_ctl hd, hzero, hcarry, Bool.false_xor]
      rw [frame_step ctl work bits x i, hr, show start + 1 + count = start + (count + 1) by omega]

private theorem root_frame {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (bits : BitVec k) (x : Reg n) (hz : ∀ i, x (work i) = false) :
    Function.update x (work 0) true = frame ctl work bits x 0 := by
  funext u
  by_cases hu : u ∈ Set.range work
  · obtain ⟨i, rfl⟩ := hu
    rw [frame_work]
    by_cases hi : i = 0
    · subst i
      simp [prefix_zero]
    · have hn : ¬ i.val ≤ 0 := fun he => hi (Fin.ext (Nat.eq_zero_of_le_zero he))
      rw [Function.update_of_ne (work.injective.ne hi), ite_eq_right hn, hz]
  · have he : u ≠ work 0 := fun he => hu ⟨0, he.symm⟩
    rw [Function.update_of_ne he]
    exact (insert_outside _ _ _ _ hu).symm

private theorem prefix_update {n k : ℕ} (ctl : Register n k) (bits : BitVec k) (x : Reg n)
    (flag : Fin n) (h : flag ∉ Set.range ctl) (b : Bool) (stop : ℕ) :
    matchesBefore ctl bits (Function.update x flag b) stop ↔ matchesBefore ctl bits x stop := by
  unfold matchesBefore
  have he (i : Fin k) : Function.update x flag b (ctl i) = x (ctl i) :=
    Function.update_of_ne (fun e => h ⟨i, e⟩) _ _
  simp only [he]

private theorem frame_update {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (bits : BitVec k) (x : Reg n) (flag : Fin n) (h₁ : flag ∉ Set.range ctl)
    (h₂ : flag ∉ Set.range work) (b : Bool) (stop : ℕ) :
    Function.update (frame ctl work bits x stop) flag b =
      frame ctl work bits (Function.update x flag b) stop := by
  funext u
  by_cases hu : u ∈ Set.range work
  · obtain ⟨i, rfl⟩ := hu
    rw [Function.update_of_ne (show work i ≠ flag from fun he => h₂ ⟨i, he⟩), frame_work, frame_work]
    simp [prefix_update ctl bits x flag h₁]
  · rw [show frame ctl work bits (Function.update x flag b) stop u = Function.update x flag b u
      from insert_outside _ _ _ _ hu]
    by_cases h : u = flag
    · subst u
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact insert_outside _ _ _ _ hu

/-- The actual emitted word implements a multi-controlled matching
test, including on an arbitrary dirty output flag. -/
theorem word_correct {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (hd : Disjoint (Set.range ctl) (Set.range work))
    (bits : BitVec k) (flag : Fin n) (h₁ : flag ∉ Set.range ctl)
    (h₂ : flag ∉ Set.range work) (x : Reg n) (hz : ∀ i, x (work i) = false) :
    FixedGates.run (word ctl work bits flag) (Ket x) =
      Ket (Function.update x flag (x flag ^^ decide (matchesBefore ctl bits x k))) := by
  let f := [Gate.x (work 0)] ++ forward ctl work bits 0 k
  let t := work (Fin.last k)
  have ht : t ≠ flag := fun he => h₂ ⟨Fin.last k, he⟩
  let y := Function.update x flag (x flag ^^ decide (matchesBefore ctl bits x k))
  have hy (i : Fin (k + 1)) : y (work i) = false := by
    dsimp only [y]
    rw [Function.update_of_ne (show work i ≠ flag from fun he => h₂ ⟨i, he⟩), hz]
  have hF (z : Reg n) (hz' : ∀ i, z (work i) = false) :
      FixedGates.run f (Ket z) = Ket (frame ctl work bits z k) := by
    simp only [f, FixedGates.run_append, x_action, hz' 0, Bool.not_false, root_frame ctl work bits z hz']
    simpa only [Nat.zero_add] using (forward_correct ctl work hd bits z 0 k (by omega)).2.2
  have hlegal : reflectionLegal (f.map denote) := by
    simp only [f, List.map_append, reflectionLegal_append]
    exact ⟨by simp [denote, reflectionLegal, reflectionGateLegal, pauliX_unitary],
      (forward_correct ctl work hd bits x 0 k (by omega)).1⟩
  change FixedGates.run (f ++ [Gate.cx t flag] ++ FixedGates.adjoint f) (Ket x) = Ket y
  rw [FixedGates.run_append, FixedGates.run_append, hF x hz, cx_action t flag ht]
  have hf : frame ctl work bits x k flag = x flag := insert_outside _ _ _ _ h₂
  rw [hf, frame_work]
  simp only [Fin.val_last, le_rfl, ite_true]
  rw [frame_update ctl work bits x flag h₁ h₂, ← hF y hy, run_adjoint _ hlegal]

/-- Count both directions of the literal compiler and its one output copy. -/
theorem word_length {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (bits : BitVec k) (flag : Fin n)
    (hd : Disjoint (Set.range ctl) (Set.range work)) :
    (word ctl work bits flag).length ≤ 34 * k + 3 := by
  have hh := (forward_correct ctl work hd bits (fun _ => false) 0 k (by omega)).2.1
  simp only [word, List.length_append, List.length_cons, List.length_nil, FixedGates.adjoint, List.length_map,
    List.length_reverse]
  omega

/-- Initialize the empty-pattern carry and evaluate the entire pattern. -/
def prepare {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (bits : BitVec k) : List (Gate n) :=
  [Gate.x (work 0)] ++ forward ctl work bits 0 k

theorem prepare_legal {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (hd : Disjoint (Set.range ctl) (Set.range work)) (bits : BitVec k) :
    reflectionLegal ((prepare ctl work bits).map denote) := by
  simp only [prepare, List.map_append, reflectionLegal_append]
  exact ⟨by simp [denote, reflectionLegal, reflectionGateLegal, pauliX_unitary],
    (forward_correct ctl work hd bits (fun _ => false) 0 k (by omega)).1⟩

theorem prepare_correct {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (hd : Disjoint (Set.range ctl) (Set.range work)) (bits : BitVec k)
    (x : Reg n) (hz : ∀ i, x (work i) = false) :
    FixedGates.run (prepare ctl work bits) (Ket x) = Ket (frame ctl work bits x k) := by
  rw [prepare, FixedGates.run_append, x_action, hz 0, Bool.not_false, root_frame ctl work bits x hz]
  simpa only [Nat.zero_add] using (forward_correct ctl work hd bits x 0 k (by omega)).2.2

theorem prepare_length {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (hd : Disjoint (Set.range ctl) (Set.range work)) (bits : BitVec k) :
    (prepare ctl work bits).length ≤ 17 * k + 1 := by
  have hh := (forward_correct ctl work hd bits (fun _ => false) 0 k (by omega)).2.1
  simp only [prepare, List.length_append, List.length_cons, List.length_nil]
  omega

theorem word_legal {n k : ℕ} (ctl : Register n k) (work : Register n (k + 1))
    (bits : BitVec k) (flag : Fin n)
    (hd : Disjoint (Set.range ctl) (Set.range work)) (hf : flag ∉ Set.range work) :
    reflectionLegal ((word ctl work bits flag).map denote) := by
  let f := prepare ctl work bits
  have hF : reflectionLegal (f.map denote) := prepare_legal ctl work hd bits
  have ht : work (Fin.last k) ≠ flag := fun he => hf ⟨Fin.last k, he⟩
  change reflectionLegal ((f ++ [Gate.cx (work (Fin.last k)) flag] ++ FixedGates.adjoint f).map denote)
  rw [List.map_append, reflectionLegal_append, List.map_append, reflectionLegal_append, adjoint_denote]
  exact ⟨⟨hF, by simp [denote, reflectionLegal, reflectionGateLegal, ht]⟩, reflectionAdjoint_legal _ hF⟩

end QuantumAlgorithmResearch.QlsParallelDepth.PatternTape
