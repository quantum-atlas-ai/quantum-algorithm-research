module

public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PrefixControl

/-!

An executable X, CNOT and Toffoli lowering for the pinned arithmetic
DAGs. Graph evaluation uses a fresh work bit per node, followed by
coordinate copies and the adjoint evaluation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.BooleanNative

open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath (Reg)
open PrefixControl (WireValues)

inductive Gate
  | x (target : ℕ)
  | cx (source target : ℕ)
  | ccx (left right target : ℕ)

def Gate.target : Gate → ℕ
  | .x t | .cx _ t | .ccx _ _ t => t

def Gate.enable (s : WireValues) : Gate → Bool
  | .x _ => true
  | .cx a _ => s a
  | .ccx a b _ => s a && s b

def Gate.legal : Gate → Prop
  | .x _ => True
  | .cx a t => a ≠ t
  | .ccx a b t => a ≠ b ∧ a ≠ t ∧ b ≠ t

noncomputable def applyGate (s : WireValues) (g : Gate) : WireValues :=
  Function.update s g.target (s g.target ^^ g.enable s)

noncomputable def run (word : List Gate) (s : WireValues) : WireValues := word.foldl applyGate s

/-- An indexed mutable register gives one lookup per source and one
    update at the target. -/
def applyArray (s : Array Bool) (g : Gate) : Array Bool :=
  let t := g.target
  let v := s[t]?.getD false
  let enabled := match g with
    | .x _ => true
    | .cx a _ => s[a]?.getD false
    | .ccx a b _ => s[a]?.getD false && s[b]?.getD false
  s.setIfInBounds t (v ^^ enabled)

def runArray (word : List Gate) (s : Array Bool) : Array Bool := word.foldl applyArray s

def Gate.fits (limit : ℕ) : Gate → Prop
  | .x t => t < limit
  | .cx a t => a < limit ∧ t < limit
  | .ccx a b t => a < limit ∧ b < limit ∧ t < limit

def arrayValue (a : Array Bool) (i : ℕ) : Bool := a[i]?.getD false

private theorem applyArray_size (a : Array Bool) (g : Gate) :
    (applyArray a g).size = a.size := by
  cases g <;> simp [applyArray]

private theorem applyArray_value (a : Array Bool) (g : Gate) (hg : g.fits a.size) :
    arrayValue (applyArray a g) = applyGate (arrayValue a) g := by
  funext i
  have ht : g.target < a.size := by cases g <;> simp_all [Gate.target,Gate.fits]
  have hh (b : Bool) : arrayValue (a.setIfInBounds g.target b) i =
      Function.update (arrayValue a) g.target b i := by
    by_cases h : i = g.target
    · subst i
      rw [arrayValue,Array.getElem?_setIfInBounds_self_of_lt ht]
      exact Eq.symm (Function.update_self ..)
    · have hh : g.target ≠ i := fun e => h e.symm
      change (a.setIfInBounds g.target b)[i]?.getD false = _
      rw [Array.getElem?_setIfInBounds_ne hh,Function.update_of_ne h]
      rfl
  cases g <;> simp only [applyArray,applyGate,Gate.enable,arrayValue] <;> exact hh _

/-- The array interpreter implements the same state transformation.
    Its running state stores bits directly, rather than a chain of edits. -/
theorem runArray_value (word : List Gate) (a : Array Bool) (h : ∀ g ∈ word, g.fits a.size) :
    arrayValue (runArray word a) = run word (arrayValue a) := by
  induction word generalizing a with
  | nil => rfl
  | cons g word ih =>
    change arrayValue (runArray word (applyArray a g)) = run word (applyGate (arrayValue a) g)
    rw [ih (applyArray a g) (fun j hj => by
      rw [applyArray_size]
      exact h j (List.mem_cons_of_mem _ hj)), applyArray_value a g (h g (by simp))]

theorem run_append (a b : List Gate) (s : WireValues) :
    run (a++b) s = run b (run a s) := List.foldl_append

/-- Legal addressed gates are their own inverses. -/
theorem gate_involutive (g : Gate) (hg : g.legal) : Function.Involutive (fun s => applyGate s g) := by
  intro s
  have h : g.enable (applyGate s g) = g.enable s := by
    cases g <;> simp_all [Gate.enable, Gate.legal, applyGate, Gate.target]
  funext j
  by_cases hj : j = g.target
  · subst j
    change applyGate (applyGate s g) g g.target = _
    have hh (r : WireValues) : applyGate r g g.target = (r g.target ^^ g.enable r) :=
      Function.update_self ..
    rw [hh, h, hh, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · change applyGate (applyGate s g) g j = _
    simp [applyGate,hj]

/-- Reversing a word of legal gates restores every register. -/
theorem run_reverse (l : List Gate) (hl : ∀ g ∈ l, g.legal) (s : WireValues) :
    run l.reverse (run l s) = s := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih =>
    rw [List.reverse_cons, run_append]
    change applyGate (run l.reverse (run l (applyGate s g))) g = s
    rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
    exact gate_involutive g (hl g (by simp)) s

/-- A bit outside the target set is unaffected by the word. -/
theorem run_keep (l : List Gate) (s : WireValues) (i : ℕ) (hi : ∀ g ∈ l, i ≠ g.target) :
    run l s i = s i := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih =>
    change run l (applyGate s g) i = _
    rw [ih _ (fun j hj => hi j (List.mem_cons_of_mem _ hj))]
    simp [applyGate,hi g (by simp)]

/-- The register bit updated by each emitted arithmetic-node gate. -/
def nodeReverse {n : ℕ} (node : BooleanNode n) : List Gate :=
  match node with
  | .constant true => [.x n]
  | .constant false => []
  | .neg a => [.x n,.cx a n]
  | .xor a b => [.cx b n,.cx a n]
  | .conj a b => if a = b then [.cx a n] else [.ccx a b n]

theorem node_properties {n : ℕ} (node : BooleanNode n) :
    (nodeReverse node).length ≤ 2 ∧
    ∀ g ∈ nodeReverse node, g.target = n ∧ g.legal := by
  cases node with
  | constant b => cases b <;> simp [nodeReverse,Gate.target,Gate.legal]
  | neg a => simp [nodeReverse,Gate.target,Gate.legal,Nat.ne_of_lt a.isLt]
  | xor a b => simp [nodeReverse,Gate.target,Gate.legal,Nat.ne_of_lt a.isLt,Nat.ne_of_lt b.isLt]
  | conj a b =>
    by_cases h : a = b
    · simp [nodeReverse,h,Gate.target,Gate.legal,Nat.ne_of_lt b.isLt]
    · have hn : a.val ≠ b.val := fun e => h (Fin.ext e)
      simp [nodeReverse,h,Gate.target,Gate.legal,hn,Nat.ne_of_lt a.isLt,Nat.ne_of_lt b.isLt]

private theorem node_run {n : ℕ} (node : BooleanNode n) (s : WireValues) :
    run (nodeReverse node).reverse s n =
      (s n ^^ booleanNodeValue node (fun j => s j)) := by
  cases node with
  | constant b => cases b <;> simp [nodeReverse,run,applyGate,Gate.target,Gate.enable,booleanNodeValue]
  | neg a =>
    simp [nodeReverse,run,applyGate,Gate.target,Gate.enable,booleanNodeValue]
  | xor a b =>
    simp [nodeReverse,run,applyGate,Gate.target,Gate.enable,booleanNodeValue,
      Nat.ne_of_lt b.isLt]
  | conj a b =>
    by_cases h : a = b
    · simp [nodeReverse,h,run,applyGate,Gate.target,Gate.enable,booleanNodeValue]
    · simp [nodeReverse,h,run,applyGate,Gate.target,Gate.enable,booleanNodeValue]

/-- Emit the reverse of the forward graph word in one pass, avoiding
    a repeated append to a growing forward tape. -/
def computeReverse {m : ℕ} : {n : ℕ} → BooleanDAG m n → List Gate
  | _, .nil => []
  | _, .snoc prev node => nodeReverse node ++ computeReverse prev

theorem compute_properties {m n : ℕ} (dag : BooleanDAG m n) :
    (computeReverse dag).length ≤ 2*n ∧
    ∀ g ∈ computeReverse dag, m ≤ g.target ∧ g.target < m+n ∧ g.legal := by
  induction dag with
  | nil => simp [computeReverse]
  | @snoc n prev node ih =>
    obtain ⟨hlen,hg⟩ := node_properties node
    simp only [computeReverse,List.length_append]
    refine ⟨by omega,fun g h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨ht,hlegal⟩ := hg g h
      exact ⟨by omega,by omega,hlegal⟩
    · obtain ⟨h₁,h₂,h₃⟩ := ih.2 g h
      exact ⟨h₁,by omega,h₃⟩

private theorem compute_eval {m n : ℕ} (dag : BooleanDAG m n) (s : WireValues)
    (hs : ∀ i, m ≤ i → i < m+n → s i = false) (j : Fin (m+n)) :
    run (computeReverse dag).reverse s j = booleanDAGValue dag (fun i => s i) j := by
  induction dag with
  | nil => rfl
  | @snoc n prev node ih =>
    let state := run (computeReverse prev).reverse s
    have hp := (compute_properties prev).2
    have h₁ : state (m+n) = false := by
      dsimp [state]
      rw [run_keep]
      · exact hs _ (by omega) (by omega)
      · intro g hg
        have hh := (hp g (List.mem_reverse.mp hg)).2.1
        omega
    have hv (i : Fin (m+n)) : state i = booleanDAGValue prev (fun i => s i) i :=
      ih (fun i h₁ h₂ => hs i h₁ (by omega)) i
    simp only [computeReverse,List.reverse_append,run_append]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change run (nodeReverse node).reverse state (m+n) = _
      rw [node_run,h₁,Bool.false_xor]
      have hh : (fun i : Fin (m+n) => state i) = booleanDAGValue prev (fun i => s i) :=
        funext hv
      rw [hh]
      simp [booleanDAGValue]
    · rw [run_keep]
      · simpa [booleanDAGValue,Fin.val_castSucc] using hv i
      · intro g hg
        have h := ((node_properties node).2 g (List.mem_reverse.mp hg)).1
        exact Nat.ne_of_lt (h ▸ i.isLt)

/-- Each output address is distinct and sits outside the computed graph. -/
def copies (m n o : ℕ) (out : Fin o → Fin (m+n)) : List Gate :=
  (List.finRange o).map (fun j => .cx (out j) (m+n+j.val))

private theorem copies_run (m n o : ℕ) (out : Fin o → Fin (m+n)) (s : WireValues) (i : ℕ) :
    run (copies m n o out) s i =
      if h : m+n ≤ i ∧ i < m+n+o then s i ^^ s (out ⟨i-(m+n),by omega⟩) else s i := by
  let C := fun j : Fin o => Gate.cx (out j) (m+n+j.val)
  have keep (l : List (Fin o)) (s : WireValues) (i : ℕ) (hi : ∀ j ∈ l, i ≠ m+n+j.val) :
      run (l.map C) s i = s i := by
    apply run_keep
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    exact hi j hj
  have turn (j : Fin o) (l : List (Fin o)) (hl : l.Nodup) (hj : j ∈ l) (s : WireValues) :
      run (l.map C) s (m+n+j.val) = (s (m+n+j.val) ^^ s (out j)) := by
    induction l generalizing s with
    | nil => simp at hj
    | cons a l ih =>
      obtain ⟨ha,ht⟩ := List.nodup_cons.mp hl
      change run (l.map C) (applyGate s (C a)) (m+n+j.val) = _
      rcases List.mem_cons.mp hj with rfl | hj
      · have hkeep (k : Fin o) (hk : k ∈ l) : m+n+j.val ≠ m+n+k.val := by
          intro he
          have he' : k = j := Fin.ext (by omega)
          exact ha (he' ▸ hk)
        rw [keep _ _ _ hkeep]
        simp [C,applyGate,Gate.target,Gate.enable]
      · rw [ih ht hj]
        have hne : m+n+j.val ≠ m+n+a.val := by
          intro hh
          exact ha ((Fin.ext (by omega) : j = a) ▸ hj)
        have hout : (out j).val ≠ m+n+a.val := by have := (out j).isLt; omega
        simp only [C,applyGate,Gate.target,Gate.enable,Function.update_of_ne hne,Function.update_of_ne hout]
  change run ((List.finRange o).map C) s i = _
  by_cases h : m+n ≤ i ∧ i < m+n+o
  · rw [dite_eq_left h]
    let j : Fin o := ⟨i-(m+n),by omega⟩
    have he : m+n+j.val = i := by dsimp [j]; omega
    have hh := turn j _ (List.nodup_finRange o) (by simp) s
    rw [he] at hh
    exact hh
  · rw [dite_eq_right h]
    apply keep
    intro j _ hj
    exact h ⟨by omega,by have := j.isLt; omega⟩

/-- Compute, copy, then uncompute. Public arithmetic needs no query. -/
def compile {m n o : ℕ} (dag : BooleanDAG m n) (out : Fin o → Fin (m+n)) : List Gate :=
  let back := computeReverse dag
  back.reverse ++ copies m n o out ++ back

theorem compile_length {m n o : ℕ} (dag : BooleanDAG m n) (out : Fin o → Fin (m+n)) :
    (compile dag out).length ≤ 4*n+o := by
  have h := (compute_properties dag).1
  simp only [compile,copies,List.length_append,List.length_map,List.length_finRange,List.length_reverse]
  omega

private theorem node_fits {n lim : ℕ} (hn : n < lim) (node : BooleanNode n)
    (g : Gate) (hg : g ∈ nodeReverse node) : g.fits lim := by
  cases node with
  | constant b => cases b <;> simp_all [nodeReverse,Gate.fits]
  | neg a =>
    simp only [nodeReverse,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · exact hn
    · exact ⟨a.isLt.trans hn, hn⟩
  | xor a b =>
    simp only [nodeReverse,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨b.isLt.trans hn, hn⟩
    · exact ⟨a.isLt.trans hn, hn⟩
  | conj a b =>
    by_cases h : a = b
    · simp only [nodeReverse,ite_eq_left h,List.mem_singleton] at hg
      subst g
      exact ⟨a.isLt.trans hn,hn⟩
    · simp only [nodeReverse,ite_eq_right h,List.mem_singleton] at hg
      subst g
      exact ⟨a.isLt.trans hn,b.isLt.trans hn,hn⟩

private theorem compute_fits {m n lim : ℕ} (dag : BooleanDAG m n) (hl : m+n ≤ lim)
    (g : Gate) (hg : g ∈ computeReverse dag) : g.fits lim := by
  induction dag with
  | nil => simp [computeReverse] at hg
  | @snoc n pre node ih =>
    simp only [computeReverse,List.mem_append] at hg
    rcases hg with h | h
    · exact node_fits (by omega) node g h
    · exact ih (by omega) h

/-- Only the declared input, work and output wires can be touched. -/
theorem compile_fits {m n o : ℕ} (dag : BooleanDAG m n) (out : Fin o → Fin (m+n))
    (g : Gate) (hg : g ∈ compile dag out) : g.fits (m+n+o) := by
  simp only [compile,List.mem_append,List.mem_reverse] at hg
  rcases hg with (h | h) | h
  · exact compute_fits dag (by omega) g h
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact ⟨(out j).isLt.trans_le (by omega), Nat.add_lt_add_left j.isLt _⟩
  · exact compute_fits dag (by omega) g h

/-- Emitted arithmetic uses distinct hardware operands wherever the
    primitive requires them. -/
theorem compile_legal {m n o : ℕ} (dag : BooleanDAG m n) (out : Fin o → Fin (m+n))
    (g : Gate) (hg : g ∈ compile dag out) : g.legal := by
  simp only [compile,List.mem_append,List.mem_reverse] at hg
  rcases hg with (h | h) | h
  · exact ((compute_properties dag).2 g h).2.2
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    have hj := (out j).isLt
    exact (by omega : (out j).val ≠ m+n+j.val)
  · exact ((compute_properties dag).2 g h).2.2

private theorem prefix_eq (l : List Gate) (limit : ℕ) (h : ∀ g ∈ l, g.fits limit)
    (s t : WireValues) (he : ∀ i < limit, s i = t i) (i : ℕ) (hi : i < limit) :
    run l s i = run l t i := by
  induction l generalizing s t with
  | nil => exact he i hi
  | cons g l ih =>
    change run l (applyGate s g) i = run l (applyGate t g) i
    apply ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _ _
    intro j hj
    have hg := h g (by simp)
    cases g <;> simp_all [Gate.fits,Gate.enable,Gate.target,applyGate,Function.update_apply]

/-- On a clean work bank the emitted word XORs the selected arithmetic
    values into the output and leaves every other wire unchanged. -/
theorem compile_execute {m n o : ℕ} (dag : BooleanDAG m n) (out : Fin o → Fin (m+n))
    (s : WireValues) (hs : ∀ i, m ≤ i → i < m+n → s i = false) (i : ℕ) :
    run (compile dag out) s i =
      if h : m+n ≤ i ∧ i < m+n+o then
        s i ^^ booleanDAGValue dag (fun j => s j) (out ⟨i-(m+n),by omega⟩)
      else s i := by
  let back := computeReverse dag
  let fwd := run back.reverse s
  let u := run (copies m n o out) fwd
  have hg := (compute_properties dag).2
  have legal (g : Gate) (hm : g ∈ back.reverse) : g.legal :=
    (hg g (List.mem_reverse.mp hm)).2.2
  have inv : run back fwd = s := by
    have hh := run_reverse back.reverse legal s
    rw [List.reverse_reverse] at hh
    exact hh
  have source (j : ℕ) (hj : j < m+n) : u j = fwd j := by
    dsimp [u]
    rw [copies_run, dite_eq_right (by omega)]
  have outside (s : WireValues) (j : ℕ) (hj : m+n ≤ j) :
      run back s j = s j := by
    apply run_keep
    intro g hm
    have ht := (hg g hm).2.1
    omega
  change run (back.reverse ++ copies m n o out ++ back) s i = _
  simp only [run_append]
  by_cases hi : i < m+n
  · rw [dite_eq_right (by omega)]
    change run back u i = s i
    rw [prefix_eq back (m+n) (fun g hg => compute_fits dag le_rfl g hg) u fwd source i hi,inv]
  · change run back u i = _
    rw [outside u i (by omega)]
    dsimp [u]
    rw [copies_run]
    have hs' : fwd i = s i := by
      apply run_keep
      intro g hm
      have ht := (hg g (List.mem_reverse.mp hm)).2.1
      omega
    by_cases h : m+n ≤ i ∧ i < m+n+o
    · rw [dite_eq_left h,dite_eq_left h,hs']
      exact congrArg (s i ^^ ·) (compute_eval dag s hs _)
    · rw [dite_eq_right h,dite_eq_right h,hs']

/-- Relabel gate operands in one pass while retaining the primitive. -/
def Gate.rename (wire : ℕ → ℕ) : Gate → Gate
  | .x t => .x (wire t)
  | .cx a t => .cx (wire a) (wire t)
  | .ccx a b t => .ccx (wire a) (wire b) (wire t)

theorem rename_target (wire : ℕ → ℕ) (g : Gate) :
    (g.rename wire).target = wire g.target := by cases g <;> rfl

theorem rename_legal (wire : ℕ → ℕ) (limit : ℕ)
    (h : ∀ x < limit, ∀ y < limit, wire x = wire y ↔ x = y)
    (g : Gate) (hf : g.fits limit) (hg : g.legal) : (g.rename wire).legal := by
  cases g with
  | x t => exact trivial
  | cx a t => exact fun e => hg ((h a hf.1 t hf.2).mp e)
  | ccx a b t =>
    exact ⟨fun e => hg.1 ((h a hf.1 b hf.2.1).mp e),
      fun e => hg.2.1 ((h a hf.1 t hf.2.2).mp e),
      fun e => hg.2.2 ((h b hf.2.1 t hf.2.2).mp e)⟩

/-- A local gate word can share the larger register's storage when its
    addressed interval maps injectively to physical wires. -/
theorem run_rename (wire : ℕ → ℕ) (limit : ℕ)
    (h : ∀ x < limit, ∀ y < limit, wire x = wire y ↔ x = y)
    (word : List Gate) (hf : ∀ g ∈ word, g.fits limit) (s : WireValues) (i : ℕ)
    (hi : i < limit) :
    run (word.map (Gate.rename wire)) s (wire i) =
      run word (fun j => s (wire j)) i := by
  induction word generalizing s with
  | nil => rfl
  | cons g word ih =>
    let t := applyGate s (g.rename wire)
    change run (word.map (Gate.rename wire)) t (wire i) =
      run word (applyGate (fun j => s (wire j)) g) i
    rw [ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))]
    apply prefix_eq word limit (fun g hg => hf g (List.mem_cons_of_mem _ hg)) _ _ _ i hi
    intro j hj
    have ht : g.target < limit := by have := hf g (by simp); cases g <;> simp_all [Gate.fits,Gate.target]
    have ht' := h j hj g.target ht
    change applyGate s (g.rename wire) (wire j) = applyGate (fun t => s (wire t)) g j
    cases g <;> simp_all [applyGate,Gate.rename,Gate.enable,Gate.target,Function.update_apply]

/-- An untouched physical wire is independent of the local execution. -/
theorem run_rename_keep (wire : ℕ → ℕ) (limit : ℕ) (word : List Gate)
    (hf : ∀ g ∈ word, g.fits limit) (s : WireValues) (i : ℕ)
    (hi : ∀ j < limit, i ≠ wire j) :
    run (word.map (Gate.rename wire)) s i = s i := by
  apply run_keep
  intro g hg
  obtain ⟨g,hm,rfl⟩ := List.mem_map.mp hg
  rw [rename_target]
  exact hi _ (by have := hf g hm; cases g <;> simp_all [Gate.target,Gate.fits])

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.BooleanNative
