import QuantumAlgorithmResearch.CouplingWarmStart.FiniteBooleanWords
import QuantumAlgorithmResearch.CouplingWarmStart.FiniteWordAlgebra
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Literal clean multi-control ladder used by the comparator factory's good
flag. The reverse path repeats the actual fifteen-tag Toffoli blocks, as in
the Python generator, rather than silently replacing them by adjoint syntax. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The actual recursive expansion of a clean positive-control MCX. Invalid
scratch inputs have a total default; semantic consumers require sufficient
pairwise-distinct clean wires. -/
private def factoryMCXWord {N : ℕ} (cs : List (Fin N)) (t : Fin N) (ws : List (Fin N)) :
    List FiniteGateCode :=
  match cs with
  | [] => [.x t.val]
  | [a] => [.cx a.val t.val]
  | [a,b] => finiteToffoliWord a.val b.val t.val
  | a::b::c::rest => match ws with
    | [] => []
    | w::ws' => finiteToffoliWord a.val b.val w.val ++
      factoryMCXWord (w::c::rest) t ws' ++ finiteToffoliWord a.val b.val w.val
termination_by cs.length

private theorem finiteX_basis {N : ℕ} (t : Fin N) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (finiteCodeCircuit N [.x t.val]) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!(x t))) := by
  simp only [finiteCodeCircuit, List.map_cons, List.map_nil, finiteCodeMatrix,
    dif_pos t.isLt, run_gate, run_nil]
  rw [applyGate_wireGate_ket]
  cases ht : x t <;> simp [PauliX, permMatrix]

private theorem finiteCX_basis {N : ℕ} (a t : Fin N) (hat : a ≠ t) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (finiteCodeCircuit N [.cx a.val t.val]) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ x a)) := by
  have hatV : a.val ≠ t.val := fun h => hat (Fin.ext h)
  simp only [finiteCodeCircuit, List.map_cons, List.map_nil, finiteCodeMatrix,
    dif_pos (show a.val < N ∧ t.val < N ∧ a.val ≠ t.val from ⟨a.isLt,t.isLt,hatV⟩),
    run_gate, run_nil]
  exact applyGate_cnotGate_ket N a t hat x

private theorem mcx_all_update {N : ℕ} (cs : List (Fin N)) (x : Reg N)
    (w : Fin N) (v : Bool) (hw : w ∉ cs) : cs.all (Function.update x w v)=cs.all x := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    have ha : a ≠ w := by intro he; apply hw; simp [he]
    have ht : w ∉ cs := fun he => hw (by simp [he])
    simp only [List.all_cons, Function.update_of_ne ha, ih ht]

/-- Every clean scratch bit is restored and the target receives the conjunction
by XOR, for arbitrary target input and every source bitstring. -/
private theorem factoryMCXWord_basis {N : ℕ} (cs : List (Fin N)) (t : Fin N) (ws : List (Fin N))
    (hnd : (cs++[t]++ws).Nodup) (hlen : cs.length-2 ≤ ws.length)
    (x : Reg N) (hclean : ∀ w ∈ ws, x w=false) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (finiteCodeCircuit N (factoryMCXWord cs t ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all x)) := by
  induction cs using (measure (fun cs : List (Fin N) => cs.length)).wf.induction generalizing ws x with
  | _ cs ih =>
    cases cs with
    | nil =>
      simpa [factoryMCXWord] using finiteX_basis t x
    | cons a cs =>
      cases cs with
      | nil =>
        have hat : a ≠ t := by intro h; subst t; simp at hnd
        simpa [factoryMCXWord] using finiteCX_basis a t hat x
      | cons b cs =>
        cases cs with
        | nil =>
          have hab : a ≠ b := by intro h; subst b; simp at hnd
          have hat : a ≠ t := by intro h; subst t; simp at hnd
          have hbt : b ≠ t := by intro h; subst t; simp at hnd
          simpa [factoryMCXWord] using finiteToffoliWord_basis a b t hab hat hbt x
        | cons c rest =>
          cases ws with
          | nil => simp at hlen
          | cons w ws =>
            have hab : a ≠ b := by intro h; subst b; simp at hnd
            have haw : a ≠ w := by intro h; subst w; simp at hnd
            have hbw : b ≠ w := by intro h; subst w; simp at hnd
            have hat : a ≠ t := by intro h; subst t; simp at hnd
            have hbt : b ≠ t := by intro h; subst t; simp at hnd
            have htail : (t::w::ws).Nodup :=
              (List.nodup_append.mp (by simpa only [List.append_assoc, List.singleton_append] using hnd :
                ((a::b::c::rest)++(t::w::ws)).Nodup)).2.1
            have hwt : w ≠ t := by
              intro h
              exact (List.nodup_cons.mp htail).1 (by simp [h])
            have hnd' : ((w::c::rest)++[t]++ws).Nodup := by
              simp only [List.cons_append, List.nodup_cons, List.mem_append,
                List.mem_cons, not_or] at hnd ⊢
              grind
            have hclean' : ∀ z ∈ ws,
                (Function.update x w (x w ^^ (x a && x b))) z=false := by
              intro z hz
              have hzw : z ≠ w := by
                intro he
                subst z
                simp_all
              simpa [Function.update_of_ne hzw] using hclean z (by simp [hz])
            have hr := ih (w::c::rest) (by change (w::c::rest).length < (a::b::c::rest).length; simp) ws hnd' (by simpa using hlen)
              (Function.update x w (x w ^^ (x a && x b))) hclean'
            simp only [factoryMCXWord, finiteCodeCircuit, List.map_append, run_append]
            change Run 1 (finiteCodeCircuit N (finiteToffoliWord a.val b.val w.val))
              (Run 1 (finiteCodeCircuit N (factoryMCXWord (w::c::rest) t ws))
                (Run 1 (finiteCodeCircuit N (finiteToffoliWord a.val b.val w.val)) (Qatlib.Foundations.PureStateMath.Ket x))) = _
            rw [finiteToffoliWord_basis a b w hab haw hbw, hr,
              finiteToffoliWord_basis a b w hab haw hbw]
            have hw : x w=false := hclean w (by simp)
            have hcw : c ≠ w := fun he => (List.nodup_cons.mp hnd').1 (by simp [he])
            have hwr : w ∉ rest := fun he => (List.nodup_cons.mp hnd').1 (by simp [he])
            have hall := mcx_all_update rest x w (x a && x b) hwr
            congr 1
            funext z
            by_cases hzt : z=t
            · subst z
              simp [Function.update_of_ne, hat, hbt, hwt, hwt.symm, haw, hbw, hw, hcw, hall, Bool.and_assoc]
            · by_cases hzw : z=w
              · subst z
                simp [Function.update_of_ne, hat, hbt, hwt, hwt.symm, haw, hbw, hw]
              · simp [Function.update_of_ne, hzt, hzw]

private theorem mcx_tail_nodup {N : ℕ} (a b w t : Fin N) (cs ws : List (Fin N))
    (h : ((a::b::cs)++[t]++(w::ws)).Nodup) : ((w::cs)++[t]++ws).Nodup := by
  simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at h ⊢
  grind

private theorem factoryMCXWord_legal {N : ℕ} (cs : List (Fin N)) (t : Fin N) (ws : List (Fin N))
    (hnd : (cs++[t]++ws).Nodup) (hlen : cs.length-2 ≤ ws.length) :
    finiteWordLegal N (factoryMCXWord cs t ws)=true := by
  induction cs using (measure (fun cs : List (Fin N) => cs.length)).wf.induction generalizing ws with
  | _ cs ih =>
    cases cs with
    | nil => simp [factoryMCXWord, finiteWordLegal, finiteCodeLegal, t.isLt]
    | cons a cs =>
      cases cs with
      | nil =>
        have hat : a ≠ t := by intro h; subst t; simp at hnd
        have hatV : a.val ≠ t.val := fun h => hat (Fin.ext h)
        simp [factoryMCXWord, finiteWordLegal, finiteCodeLegal, a.isLt, t.isLt, hatV]
      | cons b cs =>
        have hab : a ≠ b := by intro h; subst b; simp at hnd
        cases cs with
        | nil =>
          have hat : a ≠ t := by intro h; subst t; simp at hnd
          have hbt : b ≠ t := by intro h; subst t; simp at hnd
          simpa only [factoryMCXWord] using finiteToffoliWord_legal a b t hab hat hbt
        | cons c rest =>
          cases ws with
          | nil => simp at hlen
          | cons w ws =>
            have haw : a ≠ w := by intro h; subst w; simp at hnd
            have hbw : b ≠ w := by intro h; subst w; simp at hnd
            have hc := ih (w::c::rest)
              (by change (w::c::rest).length < (a::b::c::rest).length; simp) ws
              (mcx_tail_nodup a b w t (c::rest) ws hnd) (by simpa using hlen)
            simp only [factoryMCXWord, hcFiniteWordLegal_append, hc,
              finiteToffoliWord_legal a b w hab haw hbw, Bool.and_self]

private theorem factoryMCXWord_length {N : ℕ} (cs : List (Fin N)) (t : Fin N) (ws : List (Fin N))
    (hlen : cs.length-2 ≤ ws.length) :
    (factoryMCXWord cs t ws).length = if cs.length≤1 then 1 else 15*(2*cs.length-3) := by
  induction cs using (measure (fun cs : List (Fin N) => cs.length)).wf.induction generalizing ws with
  | _ cs ih =>
    cases cs with
    | nil => simp [factoryMCXWord]
    | cons a cs =>
      cases cs with
      | nil => simp [factoryMCXWord]
      | cons b cs =>
        cases cs with
        | nil => simp [factoryMCXWord]
        | cons c rest =>
          cases ws with
          | nil => simp at hlen
          | cons w ws =>
            have hc := ih (w::c::rest)
              (by change (w::c::rest).length < (a::b::c::rest).length; simp) ws (by simpa using hlen)
            simp only [factoryMCXWord, List.length_append, finiteToffoliWord_length, hc,
              List.length_cons] at *
            split_ifs at * <;> omega

private def factoryFlipWord {N : ℕ} (L : List (Fin N)) : List FiniteGateCode := L.map (fun i => .x i.val)
private def factoryFlipState {N : ℕ} : List (Fin N) → Reg N → Reg N
  | [],x => x
  | w::ws,x => factoryFlipState ws (Function.update x w (!(x w)))

private theorem factoryFlipWord_legal {N : ℕ} (L : List (Fin N)) :
    finiteWordLegal N (factoryFlipWord L)=true := by
  simp only [factoryFlipWord, finiteWordLegal, List.all_map]
  apply List.all_eq_true.mpr
  intro w _
  simp [finiteCodeLegal, w.isLt]

private theorem factoryFlipWord_basis {N : ℕ} (L : List (Fin N)) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (finiteCodeCircuit N (factoryFlipWord L)) (Qatlib.Foundations.PureStateMath.Ket x)=
      Qatlib.Foundations.PureStateMath.Ket (factoryFlipState L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons w ws ih =>
    have he : factoryFlipWord (w::ws)=[.x w.val]++factoryFlipWord ws := rfl
    rw [he]
    change Run 1 (finiteCodeCircuit N [.x w.val]++finiteCodeCircuit N (factoryFlipWord ws)) _ = _
    rw [run_append, finiteX_basis, ih]
    rfl

private theorem factoryFlipState_outside {N : ℕ} (L : List (Fin N)) (x : Reg N) (w : Fin N)
    (hw : w ∉ L) : factoryFlipState L x w=x w := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih =>
    have hwa : w ≠ a := by intro he; apply hw; simp [he]
    have hwL : w ∉ L := fun he => hw (by simp [he])
    simp only [factoryFlipState, ih _ hwL, Function.update_of_ne hwa]

private theorem factoryFlipState_inside {N : ℕ} (L : List (Fin N)) (hnd : L.Nodup)
    (x : Reg N) (w : Fin N) (hw : w ∈ L) : factoryFlipState L x w= !(x w) := by
  induction L generalizing x with
  | nil => simp at hw
  | cons a L ih =>
    have hndL := hnd.tail
    rcases List.mem_cons.mp hw with he | he
    · subst w
      have ha : a ∉ L := (List.nodup_cons.mp hnd).1
      rw [factoryFlipState, factoryFlipState_outside L _ a ha, Function.update_self]
    · have hwa : w ≠ a := by intro hw; subst w; exact (List.nodup_cons.mp hnd).1 he
      simp only [factoryFlipState, ih hndL _ he, Function.update_of_ne hwa]

private theorem factoryFlipState_update {N : ℕ} (L : List (Fin N)) (x : Reg N) (t : Fin N)
    (v : Bool) (ht : t ∉ L) :
    factoryFlipState L (Function.update x t v)=Function.update (factoryFlipState L x) t v := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih =>
    have hta : t ≠ a := by intro he; apply ht; simp [he]
    have htL : t ∉ L := fun he => ht (by simp [he])
    simp only [factoryFlipState, Function.update_of_ne hta.symm]
    rw [Function.update_comm hta, ih _ htL]

private theorem factoryFlipWord_inverse {N : ℕ} (L : List (Fin N)) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ)
      (finiteCodeCircuit N (factoryFlipWord L.reverse)) (Qatlib.Foundations.PureStateMath.Ket (factoryFlipState L x))=Qatlib.Foundations.PureStateMath.Ket x := by
  have hi := (finite_gate_word_paid_adjoint_semantics N (factoryFlipWord L) (Qatlib.Foundations.PureStateMath.Ket x)
    (factoryFlipWord_legal L)).2.2.1
  have he : finiteWordAdjoint (factoryFlipWord L)=factoryFlipWord L.reverse := by
    simp [finiteWordAdjoint, factoryFlipWord, List.map_reverse, List.map_map, finiteCodeAdjoint]
  simp only [finiteCodeCircuit, List.map_append, run_append] at hi
  change Run 1 (finiteCodeCircuit N (finiteWordAdjoint (factoryFlipWord L)))
    (Run 1 (finiteCodeCircuit N (factoryFlipWord L)) (Qatlib.Foundations.PureStateMath.Ket x))=Qatlib.Foundations.PureStateMath.Ket x at hi
  rw [factoryFlipWord_basis, he] at hi
  exact hi

/-- Physical Python layout, defined also at h=0 for totality. At h>=1 this
is exactly 2h+2 wires: b, x[0..h), f, g, and h-1 scratch bits. -/
def factoryNativeWidth (h : ℕ) : ℕ := h+3+(h-1)
private def goodRefWire (h : ℕ) (i : Fin h) : Fin (factoryNativeWidth h) :=
  ⟨i.val+1, by have := i.isLt; unfold factoryNativeWidth; omega⟩
private def goodScratchWire (h : ℕ) (i : Fin (h-1)) : Fin (factoryNativeWidth h) :=
  ⟨h+3+i.val, by have := i.isLt; unfold factoryNativeWidth; omega⟩

def factoryNativeFlag (h : ℕ) : Fin (factoryNativeWidth h) :=
  ⟨h+1, by unfold factoryNativeWidth; omega⟩
def factoryNativeGood (h : ℕ) : Fin (factoryNativeWidth h) :=
  ⟨h+2, by unfold factoryNativeWidth; omega⟩
def factoryNativeRefs (h : ℕ) : List (Fin (factoryNativeWidth h)) := List.ofFn (goodRefWire h)
def factoryNativeScratch (h : ℕ) : List (Fin (factoryNativeWidth h)) := List.ofFn (goodScratchWire h)

private theorem good_refs_nodup (h : ℕ) : (factoryNativeRefs h).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j he
  have hv := congrArg Fin.val he
  exact Fin.ext (by dsimp [goodRefWire] at hv; omega)

private theorem good_scratch_nodup (h : ℕ) : (factoryNativeScratch h).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j he
  have hv := congrArg Fin.val he
  exact Fin.ext (by dsimp [goodScratchWire] at hv; omega)

private theorem good_refs_bounds (h : ℕ) (w : Fin (factoryNativeWidth h))
    (hw : w ∈ factoryNativeRefs h) : 1≤w.val ∧ w.val≤h := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  have hi := i.isLt
  dsimp [goodRefWire]
  omega

private theorem good_scratch_bounds (h : ℕ) (w : Fin (factoryNativeWidth h))
    (hw : w ∈ factoryNativeScratch h) : h+3≤w.val := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  dsimp [goodScratchWire]
  omega

private theorem good_wires_nodup (h : ℕ) :
    ((factoryNativeFlag h::factoryNativeRefs h)++[factoryNativeGood h]++factoryNativeScratch h).Nodup := by
  have hcs : (factoryNativeFlag h::factoryNativeRefs h).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,good_refs_nodup h⟩
    intro hm
    have hb := good_refs_bounds h _ hm
    dsimp [factoryNativeFlag] at hb
    omega
  have hws : (factoryNativeGood h::factoryNativeScratch h).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,good_scratch_nodup h⟩
    intro hm
    have hb := good_scratch_bounds h _ hm
    dsimp [factoryNativeGood] at hb
    omega
  rw [List.append_assoc, List.singleton_append]
  apply List.nodup_append.mpr
  refine ⟨hcs,hws,?_⟩
  intro a ha b hb he
  have hA : a.val≤h+1 := by
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [factoryNativeFlag]
    · exact (good_refs_bounds h a ha).2.trans (by omega)
  have hB : h+2≤b.val := by
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [factoryNativeGood]
    · exact (by omega : h+2≤h+3).trans (good_scratch_bounds h b hb)
  have heV := congrArg Fin.val he
  omega

private theorem good_target_outside (h : ℕ) : factoryNativeGood h ∉ factoryNativeRefs h := by
  intro hm
  have hb := good_refs_bounds h _ hm
  dsimp [factoryNativeGood] at hb
  omega

private theorem good_flag_outside (h : ℕ) : factoryNativeFlag h ∉ factoryNativeRefs h := by
  intro hm
  have hb := good_refs_bounds h _ hm
  dsimp [factoryNativeFlag] at hb
  omega

private theorem native_all_congr {N : ℕ} (L : List (Fin N)) (p q : Fin N → Bool)
    (h : ∀ w ∈ L, p w=q w) : L.all p=L.all q := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.all_cons, List.all_cons, h a (by simp), ih (fun w hw => h w (by simp [hw]))]

/-- Exactly the factory's negative-reference controlled good-bit word. All
Toffoli blocks, including the reverse computation, are charged explicitly. -/
def factoryGoodFlagWord (h : ℕ) : List FiniteGateCode :=
  factoryFlipWord (factoryNativeRefs h) ++
    factoryMCXWord (factoryNativeFlag h::factoryNativeRefs h) (factoryNativeGood h)
      (factoryNativeScratch h) ++ factoryFlipWord (factoryNativeRefs h).reverse

/-- Exact all-input native semantics with clean scratch; only g changes. Its
initial value is arbitrary, so setting it to false is a real preparation obligation. -/
theorem factoryGoodFlagWord_basis (h : ℕ) (x : Reg (factoryNativeWidth h))
    (hclean : ∀ w ∈ factoryNativeScratch h, x w=false) :
    Run (1 : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth h) (factoryGoodFlagWord h)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x (factoryNativeGood h)
        (x (factoryNativeGood h) ^^ (x (factoryNativeFlag h) &&
          (factoryNativeRefs h).all (fun w => !(x w))))) := by
  let L := factoryNativeRefs h
  let φ := factoryFlipState L x
  have hc : ∀ w ∈ factoryNativeScratch h, φ w=false := by
    intro w hw
    have hb := good_scratch_bounds h w hw
    have hwL : w ∉ L := by
      intro hm
      have hr := good_refs_bounds h w hm
      omega
    simpa only [φ, factoryFlipState_outside L x w hwL] using hclean w hw
  have hlen : (factoryNativeFlag h::factoryNativeRefs h).length-2 ≤
      (factoryNativeScratch h).length := by simp [factoryNativeRefs, factoryNativeScratch]
  have hm := factoryMCXWord_basis _ _ _ (good_wires_nodup h) hlen φ hc
  have hall : (factoryNativeFlag h::factoryNativeRefs h).all φ =
      (x (factoryNativeFlag h) && (factoryNativeRefs h).all (fun w => !(x w))) := by
    rw [List.all_cons]
    rw [show φ (factoryNativeFlag h)=x (factoryNativeFlag h) from
      factoryFlipState_outside L x _ (good_flag_outside h)]
    congr 1
    exact native_all_congr L φ _ (fun w hw => factoryFlipState_inside L (good_refs_nodup h) x w hw)
  have hg : φ (factoryNativeGood h)=x (factoryNativeGood h) :=
    factoryFlipState_outside L x _ (good_target_outside h)
  have hu := factoryFlipState_update L x (factoryNativeGood h)
    (x (factoryNativeGood h) ^^ (x (factoryNativeFlag h) && L.all (fun w => !(x w))))
    (good_target_outside h)
  simp only [factoryGoodFlagWord, finiteCodeCircuit, List.map_append, run_append]
  change Run 1 (finiteCodeCircuit (factoryNativeWidth h) (factoryFlipWord L.reverse))
    (Run 1 (finiteCodeCircuit (factoryNativeWidth h)
      (factoryMCXWord (factoryNativeFlag h::L) (factoryNativeGood h) (factoryNativeScratch h)))
      (Run 1 (finiteCodeCircuit (factoryNativeWidth h) (factoryFlipWord L)) (Qatlib.Foundations.PureStateMath.Ket x))) = _
  rw [factoryFlipWord_basis, hm, hall, hg, ← hu, factoryFlipWord_inverse]

theorem factoryGoodFlagWord_legal (h : ℕ) :
    finiteWordLegal (factoryNativeWidth h) (factoryGoodFlagWord h)=true := by
  have hlen : (factoryNativeFlag h::factoryNativeRefs h).length-2 ≤
      (factoryNativeScratch h).length := by simp [factoryNativeRefs, factoryNativeScratch]
  simp only [factoryGoodFlagWord, hcFiniteWordLegal_append, factoryFlipWord_legal,
    factoryMCXWord_legal _ _ _ (good_wires_nodup h) hlen, Bool.and_self]

theorem factoryGoodFlagWord_length (h : ℕ) (hh : 1≤h) :
    (factoryGoodFlagWord h).length=32*h-15 := by
  have hlen : (factoryNativeFlag h::factoryNativeRefs h).length-2 ≤
      (factoryNativeScratch h).length := by simp [factoryNativeRefs, factoryNativeScratch]
  simp only [factoryGoodFlagWord, List.length_append]
  rw [factoryMCXWord_length (factoryNativeFlag h::factoryNativeRefs h)
    (factoryNativeGood h) (factoryNativeScratch h) hlen]
  simp only [factoryFlipWord, List.length_map, List.length_reverse,
    factoryNativeRefs, List.length_ofFn, List.length_cons]
  rw [if_neg (by omega)]
  omega

theorem factoryNativeWidth_eq (h : ℕ) (hh : 1≤h) : factoryNativeWidth h=2*h+2 := by
  dsimp [factoryNativeWidth]
  omega

private def goodBaseRef (h : ℕ) (i : Fin h) : Fin (h+3) := ⟨i.val+1,by have := i.isLt; omega⟩
private def goodBaseFlag (h : ℕ) : Fin (h+3) := ⟨h+1,by omega⟩
def factoryGoodBaseTarget (h : ℕ) : Fin (h+3) := ⟨h+2,by omega⟩

/-- Predicate computed by the actual native good-bit word, in the physical
base-wire ordering b,x[0..h),f,g. The reference order is little endian. -/
def factoryGoodBaseEvent (h : ℕ) (x : Reg (h+3)) : Bool :=
  x (goodBaseFlag h) && (List.ofFn (goodBaseRef h)).all (fun w => !(x w))

def factoryGoodBaseCopy (h : ℕ) (x : Reg (h+3)) : Reg (h+3) :=
  Function.update x (factoryGoodBaseTarget h) (x (factoryGoodBaseTarget h) ^^ factoryGoodBaseEvent h x)

/-- Explicit base input with every scratch wire initialized to zero. This
frame is an initialization requirement, never a free native gate. -/
def factoryNativeCleanInput (h : ℕ) (x : Reg (h+3)) : Reg (factoryNativeWidth h) :=
  fun w => if hw : w.val<h+3 then x ⟨w.val,hw⟩ else false

private theorem native_input_source (h : ℕ) (x : Reg (h+3)) (w : Fin (h+3)) :
    factoryNativeCleanInput h x (Fin.castLE (by unfold factoryNativeWidth; omega) w)=x w := by
  simp [factoryNativeCleanInput, w.isLt]

private theorem native_input_scratch (h : ℕ) (x : Reg (h+3)) :
    ∀ w ∈ factoryNativeScratch h, factoryNativeCleanInput h x w=false := by
  intro w hw
  have hb := good_scratch_bounds h w hw
  simp [factoryNativeCleanInput, show ¬w.val<h+3 by omega]

private theorem native_input_event (h : ℕ) (x : Reg (h+3)) :
    (factoryNativeCleanInput h x (factoryNativeFlag h) &&
      (factoryNativeRefs h).all (fun w => !(factoryNativeCleanInput h x w))) =
        factoryGoodBaseEvent h x := by
  have hf : factoryNativeCleanInput h x (factoryNativeFlag h)=x (goodBaseFlag h) := by
    exact native_input_source h x (goodBaseFlag h)
  rw [hf]
  dsimp [factoryGoodBaseEvent]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, factoryNativeRefs, List.mem_ofFn]
  constructor
  · intro H w hw
    obtain ⟨i,rfl⟩ := hw
    have hv := H (goodRefWire h i) ⟨i,rfl⟩
    have hi : i.val+1<h+3 := by have := i.isLt; omega
    simpa only [goodRefWire, goodBaseRef, factoryNativeCleanInput, dif_pos hi] using hv
  · intro H w hw
    obtain ⟨i,rfl⟩ := hw
    have hv := H (goodBaseRef h i) ⟨i,rfl⟩
    have hi : i.val+1<h+3 := by have := i.isLt; omega
    simpa only [goodRefWire, goodBaseRef, factoryNativeCleanInput, dif_pos hi] using hv

private theorem native_input_update (h : ℕ) (x : Reg (h+3)) (v : Bool) :
    Function.update (factoryNativeCleanInput h x) (factoryNativeGood h) v =
      factoryNativeCleanInput h (Function.update x (factoryGoodBaseTarget h) v) := by
  funext w
  by_cases hw : w=factoryNativeGood h
  · subst w
    simp [factoryNativeCleanInput, factoryNativeGood, factoryGoodBaseTarget]
  · have hwV : w.val ≠ h+2 := fun he => hw (Fin.ext he)
    simp only [Function.update_of_ne hw, factoryNativeCleanInput]
    split_ifs with hb
    · have hwg : (⟨w.val,hb⟩ : Fin (h+3)) ≠ factoryGoodBaseTarget h := by
        intro he
        exact hwV (congrArg Fin.val he)
      rw [Function.update_of_ne hwg]
    · rfl

/-- The same actual finite word on every clean basis input. All data and the
arbitrary original good bit are retained, and every scratch returns to zero. -/
theorem factoryGoodFlagWord_clean_basis (h : ℕ) (x : Reg (h+3)) :
    Run (1 : Matrix (Reg (factoryNativeWidth h)) (Reg (factoryNativeWidth h)) ℂ)
      (finiteCodeCircuit (factoryNativeWidth h) (factoryGoodFlagWord h))
        (Qatlib.Foundations.PureStateMath.Ket (factoryNativeCleanInput h x)) =
      Qatlib.Foundations.PureStateMath.Ket (factoryNativeCleanInput h (factoryGoodBaseCopy h x)) := by
  rw [factoryGoodFlagWord_basis h _ (native_input_scratch h x), native_input_event]
  have hg : factoryNativeCleanInput h x (factoryNativeGood h)=x (factoryGoodBaseTarget h) := by
    exact native_input_source h x (factoryGoodBaseTarget h)
  rw [hg, native_input_update]
  rfl

noncomputable def factoryNativeCleanFrame (h : ℕ) :
    Matrix (Reg (factoryNativeWidth h)) (Reg (h+3)) ℂ :=
  fun y x => if y=factoryNativeCleanInput h x then 1 else 0

theorem factoryNativeCleanInput_injective (h : ℕ) : Function.Injective (factoryNativeCleanInput h) := by
  intro x y he
  funext w
  have hv := congrArg (fun z => z (Fin.castLE (by unfold factoryNativeWidth; omega) w)) he
  simpa only [native_input_source] using hv

/-- Appending clean scratch preserves normalization and every complex overlap. -/
theorem factoryNativeCleanFrame_isometry (h : ℕ) :
    (factoryNativeCleanFrame h)ᴴ * factoryNativeCleanFrame h=1 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, factoryNativeCleanFrame,
    Matrix.one_apply, (factoryNativeCleanInput_injective h).eq_iff, eq_comm]

/-- Matrix intertwining, retaining all complex amplitudes and relative phases.
No success probability or basis-only execution restriction is an input. -/
theorem factoryGoodFlagWord_intertwine (h : ℕ) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h) * factoryNativeCleanFrame h =
      factoryNativeCleanFrame h * permMatrix (factoryGoodBaseCopy h) := by
  ext y x
  have he := congrFun (factoryGoodFlagWord_clean_basis h x) y
  simpa [finite_phase_word_run, ApplyGate, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, factoryNativeCleanFrame, permMatrix, ite_mul, mul_ite] using he

/-- The actual native conjugation on arbitrary complex operators in the
explicit clean frame; this includes every off-diagonal term. -/
theorem factoryGoodFlagWord_conjugation (h : ℕ) (X : Matrix (Reg (h+3)) (Reg (h+3)) ℂ) :
    finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h) *
      (factoryNativeCleanFrame h * X * (factoryNativeCleanFrame h)ᴴ) *
      (finiteCodeWordMatrix (factoryNativeWidth h) (factoryGoodFlagWord h))ᴴ =
    factoryNativeCleanFrame h *
      (permMatrix (factoryGoodBaseCopy h) * X * (permMatrix (factoryGoodBaseCopy h))ᴴ) *
      (factoryNativeCleanFrame h)ᴴ := by
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    congrArg (fun F => F * X * Fᴴ) (factoryGoodFlagWord_intertwine h)

theorem factoryGoodFlagWord_counts (h : ℕ) (hh : 1≤h) :
    QueryCount (finiteCodeCircuit (factoryNativeWidth h) (factoryGoodFlagWord h))=0 ∧
      GateCount (finiteCodeCircuit (factoryNativeWidth h) (factoryGoodFlagWord h))=32*h-15 := by
  rw [(finiteCodeCircuit_counts _ _).2, factoryGoodFlagWord_length h hh]
  exact ⟨(finiteCodeCircuit_counts _ _).1,rfl⟩


/-! ## The same native ladder in a local coherent preparation word -/

private def hcPrepBWord {W : ℕ} (t : Fin W) : List FiniteGateCode :=
  [.tdg t.val, .tdg t.val, .h t.val, .t t.val, .h t.val, .t t.val, .t t.val]

private def hcNegativeMCXWord {W : ℕ} (cs : List (Fin W)) (t : Fin W)
    (ws : List (Fin W)) : List FiniteGateCode :=
  factoryFlipWord cs ++ factoryMCXWord cs t ws ++ factoryFlipWord cs.reverse

private theorem hcNegativeMCXWord_basis {W : ℕ} (cs : List (Fin W)) (t : Fin W)
    (ws : List (Fin W)) (hnd : (cs ++ [t] ++ ws).Nodup)
    (hlen : cs.length - 2 ≤ ws.length) (x : Reg W) (hclean : ∀ w ∈ ws, x w = false) :
    Run (1 : Matrix (Reg W) (Reg W) ℂ)
      (finiteCodeCircuit W (hcNegativeMCXWord cs t ws)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ cs.all (fun w => !(x w)))) := by
  have hsplit := List.nodup_append.mp hnd
  have hcst := List.nodup_append.mp hsplit.1
  have ht : t ∉ cs := by
    intro hm
    exact hcst.2.2 t hm t (by simp) rfl
  have hc : ∀ w ∈ ws, factoryFlipState cs x w = false := by
    intro w hw
    have hwc : w ∉ cs := by
      intro hm
      exact hsplit.2.2 w (by simp [hm]) w hw rfl
    rw [factoryFlipState_outside cs x w hwc, hclean w hw]
  have hall : cs.all (factoryFlipState cs x) = cs.all (fun w => !(x w)) := by
    apply native_all_congr
    intro w hw
    exact factoryFlipState_inside cs hcst.1 x w hw
  have htarget : factoryFlipState cs x t = x t := factoryFlipState_outside cs x t ht
  simp only [hcNegativeMCXWord, finiteCodeCircuit, List.map_append, run_append]
  change Run 1 (finiteCodeCircuit W (factoryFlipWord cs.reverse))
    (Run 1 (finiteCodeCircuit W (factoryMCXWord cs t ws))
      (Run 1 (finiteCodeCircuit W (factoryFlipWord cs)) (Qatlib.Foundations.PureStateMath.Ket x))) = _
  rw [factoryFlipWord_basis, factoryMCXWord_basis cs t ws hnd hlen _ hc, hall, htarget]
  rw [← factoryFlipState_update cs x t _ ht, factoryFlipWord_inverse]

/-- Literal chronological local-H preparation: B-adjoint, H, negative-control
MCX, H, B. The zero-neighbor branch emits just H. All tags are fixed native
instructions; clean-work and distinct-wire premises belong to semantic proofs. -/
def hcLocalHadamardWord {W : ℕ} (t : Fin W) (cs ws : List (Fin W)) : List FiniteGateCode :=
  if cs.isEmpty then [.h t.val] else
    finiteWordAdjoint (hcPrepBWord t) ++ [.h t.val] ++ hcNegativeMCXWord cs t ws ++
      [.h t.val] ++ hcPrepBWord t

/-- Every instruction of the same emitted word passes the rejecting interpreter. -/
theorem hcLocalHadamardWord_legal {W : ℕ} (t : Fin W) (cs ws : List (Fin W))
    (hnd : (cs ++ [t] ++ ws).Nodup) (hlen : cs.length - 2 ≤ ws.length) :
    finiteWordLegal W (hcLocalHadamardWord t cs ws) = true := by
  have hb : finiteWordLegal W (hcPrepBWord t) = true := by
    simp [hcPrepBWord, finiteWordLegal, finiteCodeLegal, t.isLt]
  have hba := (finite_gate_word_paid_adjoint_semantics W (hcPrepBWord t) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) hb).1
  have hh : finiteWordLegal W [.h t.val] = true := by simp [finiteWordLegal, finiteCodeLegal, t.isLt]
  simp only [hcLocalHadamardWord]
  split_ifs
  · exact hh
  · simp only [hcNegativeMCXWord, hcFiniteWordLegal_append, factoryFlipWord_legal,
      factoryMCXWord_legal cs t ws hnd hlen, hba, hh, hb, Bool.and_self]

/-- Exact length of the actual word, with every repeated occurrence billed. -/
theorem hcLocalHadamardWord_length {W : ℕ} (t : Fin W) (cs ws : List (Fin W))
    (hlen : cs.length - 2 ≤ ws.length) :
    (hcLocalHadamardWord t cs ws).length =
      if cs.length = 0 then 1 else if cs.length = 1 then 19 else 32 * cs.length - 29 := by
  have hm := factoryMCXWord_length cs t ws hlen
  cases cs with
  | nil => simp [hcLocalHadamardWord]
  | cons a cs =>
    simp only [hcLocalHadamardWord, List.isEmpty_cons, Bool.false_eq_true, if_false,
      hcNegativeMCXWord, hcPrepBWord, List.length_append, List.length_cons,
      List.length_nil, finiteWordAdjoint, List.length_map, List.length_reverse,
      factoryFlipWord]
    rw [hm]
    simp only [List.length_cons] at *
    rcases Nat.eq_zero_or_pos cs.length with hz | hp
    · have he : cs = [] := by simpa using hz
      subst cs
      norm_num
    · split_ifs <;> simp_all
      omega

/-- Zero oracle calls and the exact native gate count of this same program. -/
theorem hcLocalHadamardWord_counts {W : ℕ} (t : Fin W) (cs ws : List (Fin W))
    (hlen : cs.length - 2 ≤ ws.length) :
    QueryCount (finiteCodeCircuit W (hcLocalHadamardWord t cs ws)) = 0 ∧
      GateCount (finiteCodeCircuit W (hcLocalHadamardWord t cs ws)) =
        if cs.length = 0 then 1 else if cs.length = 1 then 19 else 32 * cs.length - 29 := by
  rw [(finiteCodeCircuit_counts _ _).2, hcLocalHadamardWord_length t cs ws hlen]
  exact ⟨(finiteCodeCircuit_counts _ _).1, rfl⟩

private theorem hcPrep_root_inv : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)/2 := by
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)
  field_simp
  simpa only [pow_two] using sqrt2_sq.symm
private theorem hcPrep_phase_pos : Complex.exp (((Real.pi/4:ℝ):ℂ)*Complex.I) =
    (Real.sqrt 2:ℂ)/2 + (Real.sqrt 2:ℂ)/2*Complex.I := by
  rw [Complex.exp_ofReal_mul_I,Real.cos_pi_div_four,Real.sin_pi_div_four]
  push_cast
  rfl
private theorem hcPrep_phase_neg : Complex.exp (((-(Real.pi/4):ℝ):ℂ)*Complex.I) =
    (Real.sqrt 2:ℂ)/2 - (Real.sqrt 2:ℂ)/2*Complex.I := by
  rw [Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_four,Real.sin_pi_div_four]
  push_cast
  ring
private noncomputable def hcPrepBMatrix : Matrix Bool Bool ℂ :=
  (tGate*tGate)*Hadamard*tGate*Hadamard*(tGateAdj*tGateAdj)
private noncomputable def hcPrepBExplicit : Matrix Bool Bool ℂ :=
  let z : ℂ := (Real.sqrt 2:ℂ)/2+(Real.sqrt 2:ℂ)/2*Complex.I
  Matrix.of fun i j => if i=j then (1+z)/2 else if i then Complex.I*(1-z)/2 else -Complex.I*(1-z)/2
private theorem hcPrepBMatrix_eq : hcPrepBMatrix=hcPrepBExplicit := by
  have h3 : (Real.sqrt 2:ℂ)^3=2*(Real.sqrt 2:ℂ) := by
    calc _=(Real.sqrt 2:ℂ)^2*(Real.sqrt 2:ℂ) := by ring
         _=_ := by rw [sqrt2_sq]
  have h4 : (Real.sqrt 2:ℂ)^4=4 := by
    calc _=(Real.sqrt 2:ℂ)^2*(Real.sqrt 2:ℂ)^2 := by ring
         _=_ := by rw [sqrt2_sq];norm_num
  have h5 : (Real.sqrt 2:ℂ)^5=4*(Real.sqrt 2:ℂ) := by
    calc _=(Real.sqrt 2:ℂ)^4*(Real.sqrt 2:ℂ) := by ring
         _=_ := by rw [h4]
  have h6 : (Real.sqrt 2:ℂ)^6=8 := by
    calc _=(Real.sqrt 2:ℂ)^4*(Real.sqrt 2:ℂ)^2 := by ring
         _=_ := by rw [h4,sqrt2_sq];norm_num
  have h7 : (Real.sqrt 2:ℂ)^7=8*(Real.sqrt 2:ℂ) := by
    calc _=(Real.sqrt 2:ℂ)^6*(Real.sqrt 2:ℂ) := by ring
         _=_ := by rw [h6]
  have hi3 : Complex.I^3= -Complex.I := by
    calc _=Complex.I^2*Complex.I := by ring
         _=_ := by rw [Complex.I_sq];ring
  have hi4 : Complex.I^4=1 := by
    calc _=Complex.I^2*Complex.I^2 := by ring
         _=_ := by rw [Complex.I_sq];norm_num
  have hi5 : Complex.I^5=Complex.I := by
    calc _=Complex.I^4*Complex.I := by ring
         _=_ := by rw [hi4];ring
  unfold hcPrepBMatrix tGate tGateAdj Rz Hadamard
  simp_rw [hcPrep_phase_pos,hcPrep_phase_neg,hcPrep_root_inv]
  ext i j
  cases i <;> cases j <;>
    norm_num [hcPrepBExplicit,Matrix.mul_apply,Fintype.sum_bool] <;>
    ring_nf <;> norm_num [sqrt2_sq,h3,h4,h5,h6,h7,Complex.I_sq,hi3,hi4,hi5] <;> ring
private theorem hcPrepBMatrix_unitary : hcPrepBMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  exact (Matrix.unitaryGroup Bool ℂ).mul_mem
    ((Matrix.unitaryGroup Bool ℂ).mul_mem
      ((Matrix.unitaryGroup Bool ℂ).mul_mem
        ((Matrix.unitaryGroup Bool ℂ).mul_mem
          ((Matrix.unitaryGroup Bool ℂ).mul_mem tGate_mem_unitary tGate_mem_unitary)
          hadamard_unitary) tGate_mem_unitary) hadamard_unitary)
    ((Matrix.unitaryGroup Bool ℂ).mul_mem tGateAdj_mem_unitary tGateAdj_mem_unitary)
private theorem hcPrepBMatrix_conj : hcPrepBMatrix * PauliZ * hcPrepBMatrixᴴ = Hadamard := by
  have hi3 : Complex.I^3= -Complex.I := by
    calc _=Complex.I^2*Complex.I := by ring
         _=_ := by rw [Complex.I_sq];ring
  have hi4 : Complex.I^4=1 := by
    calc _=Complex.I^2*Complex.I^2 := by ring
         _=_ := by rw [Complex.I_sq];norm_num
  rw [hcPrepBMatrix_eq]
  ext i j
  cases i <;> cases j <;>
    norm_num [hcPrepBExplicit,Matrix.mul_apply,Fintype.sum_bool,Matrix.conjTranspose_apply,PauliZ,Hadamard,hcPrep_root_inv] <;>
    ring_nf <;> norm_num [map_ofNat,sqrt2_sq,Complex.I_sq,hi3,hi4] <;> ring


private theorem hcPrepBWord_matrix {W : ℕ} (t : Fin W) :
    finiteCodeWordMatrix W (hcPrepBWord t) = wireGate W t hcPrepBMatrix := by
  simp only [hcPrepBWord, finiteCodeWordMatrix, List.foldl_cons, List.foldl_nil,
    finiteCodeMatrix, dif_pos t.isLt, Matrix.mul_one, wireGate_mul]
  congr 1
  simp only [hcPrepBMatrix, Matrix.mul_assoc]

private theorem hcPrep_HXH : Hadamard * PauliX * Hadamard = PauliZ := by
  ext i j
  cases i <;> cases j <;>
    norm_num [Matrix.mul_apply, Fintype.sum_bool, Hadamard, PauliX, permMatrix, PauliZ] <;>
    ring_nf <;> norm_num [sqrt2_sq]

private theorem hcPrep_target_conj :
    (hcPrepBMatrix * Hadamard) * PauliX * (hcPrepBMatrix * Hadamard)ᴴ = Hadamard := by
  rw [Matrix.conjTranspose_mul, hadamard_conjTranspose]
  calc
    _ = hcPrepBMatrix * (Hadamard * PauliX * Hadamard) * hcPrepBMatrixᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcPrep_HXH, hcPrepBMatrix_conj]

private theorem hcPrep_target_inverse :
    (hcPrepBMatrix * Hadamard) * (hcPrepBMatrix * Hadamard)ᴴ = 1 := by
  have h := (Matrix.unitaryGroup Bool ℂ).mul_mem hcPrepBMatrix_unitary hadamard_unitary
  simpa only [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using h

private theorem hcLocalRun_linear {W : ℕ} (gs : List FiniteGateCode)
    (a b : ℂ) (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg W)) :
    Run (1 : Matrix (Reg W) (Reg W) ℂ) (finiteCodeCircuit W gs) (a • ψ + b • φ) =
      a • Run 1 (finiteCodeCircuit W gs) ψ + b • Run 1 (finiteCodeCircuit W gs) φ := by
  simp only [finite_phase_word_run, ApplyGate, Matrix.mulVec_add, Matrix.mulVec_smul]

private theorem hcLocalApply_linear {W : ℕ} (U : Matrix (Reg W) (Reg W) ℂ)
    (a b : ℂ) (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg W)) :
    ApplyGate U (a • ψ + b • φ) = a • ApplyGate U ψ + b • ApplyGate U φ := by
  simp only [ApplyGate, Matrix.mulVec_add, Matrix.mulVec_smul]

private theorem hcLocalRun_append {W : ℕ} (a b : List FiniteGateCode) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg W)) :
    Run (1 : Matrix (Reg W) (Reg W) ℂ) (finiteCodeCircuit W (a ++ b)) ψ =
      Run 1 (finiteCodeCircuit W b) (Run 1 (finiteCodeCircuit W a) ψ) := by
  simp only [finiteCodeCircuit, List.map_append, run_append]

private theorem hcNegativeMCXWord_after_wire {W : ℕ} (cs : List (Fin W)) (t : Fin W)
    (ws : List (Fin W)) (hnd : (cs ++ [t] ++ ws).Nodup)
    (hlen : cs.length - 2 ≤ ws.length) (A : Matrix Bool Bool ℂ)
    (x : Reg W) (hclean : ∀ w ∈ ws, x w = false) :
    Run (1 : Matrix (Reg W) (Reg W) ℂ) (finiteCodeCircuit W (hcNegativeMCXWord cs t ws))
      (ApplyGate (wireGate W t A) (Qatlib.Foundations.PureStateMath.Ket x)) =
      if cs.all (fun w => !(x w)) then
        ApplyGate (wireGate W t PauliX) (ApplyGate (wireGate W t A) (Qatlib.Foundations.PureStateMath.Ket x))
      else ApplyGate (wireGate W t A) (Qatlib.Foundations.PureStateMath.Ket x) := by
  have hsplit := List.nodup_append.mp hnd
  have hcst := List.nodup_append.mp hsplit.1
  have ht : t ∉ cs := by
    intro hm
    exact hcst.2.2 t hm t (by simp) rfl
  have hwt (w : Fin W) (hw : w ∈ ws) : w ≠ t := by
    intro he
    subst w
    exact hsplit.2.2 t (by simp) t hw rfl
  have hu (b : Bool) : cs.all (fun w => !((Function.update x t b) w)) = cs.all (fun w => !(x w)) := by
    apply native_all_congr
    intro w hw
    have hne : w ≠ t := by intro he; subst w; exact ht hw
    rw [Function.update_of_ne hne]
  have hr (b : Bool) :
      Run (1 : Matrix (Reg W) (Reg W) ℂ) (finiteCodeCircuit W (hcNegativeMCXWord cs t ws))
        (Qatlib.Foundations.PureStateMath.Ket (Function.update x t b)) =
        Qatlib.Foundations.PureStateMath.Ket (Function.update x t (b ^^ cs.all (fun w => !(x w)))) := by
    have h := hcNegativeMCXWord_basis cs t ws hnd hlen (Function.update x t b) (by
      intro w hw
      rw [Function.update_of_ne (hwt w hw)]
      exact hclean w hw)
    simpa only [Function.update_self, Function.update_idem, hu] using h
  have hx (b : Bool) : ApplyGate (wireGate W t PauliX) (Qatlib.Foundations.PureStateMath.Ket (Function.update x t b)) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!b)) := by
    have h := finiteX_basis t (Function.update x t b)
    simpa only [finiteCodeCircuit, List.map_cons, List.map_nil, finiteCodeMatrix,
      dif_pos t.isLt, run_gate, run_nil, Function.update_self, Function.update_idem] using h
  rw [applyGate_wireGate_ket, hcLocalRun_linear, hr false, hr true]
  cases hf : cs.all (fun w => !(x w))
  · simp only [Bool.false_eq_true, if_false, Bool.xor_false]
  · simp only [if_true, Bool.xor_true]
    rw [hcLocalApply_linear, hx false, hx true]

/-- The complete native word acts as H on a free neighborhood and as identity
on every blocked basis input, with arbitrary target bit and all clean work
restored. Equality of full amplitudes retains cross-sector relative phases. -/
theorem hcLocalHadamardWord_basis {W : ℕ} (t : Fin W) (cs ws : List (Fin W))
    (hnd : (cs ++ [t] ++ ws).Nodup) (hlen : cs.length - 2 ≤ ws.length)
    (x : Reg W) (hclean : ∀ w ∈ ws, x w = false) :
    Run (1 : Matrix (Reg W) (Reg W) ℂ) (finiteCodeCircuit W (hcLocalHadamardWord t cs ws))
      (Qatlib.Foundations.PureStateMath.Ket x) = if cs.all (fun w => !(x w)) then ApplyGate (wireGate W t Hadamard) (Qatlib.Foundations.PureStateMath.Ket x)
        else Qatlib.Foundations.PureStateMath.Ket x := by
  have hh : finiteCodeWordMatrix W [.h t.val] = wireGate W t Hadamard := by
    simp only [finiteCodeWordMatrix, List.foldl_cons, List.foldl_nil, finiteCodeMatrix,
      dif_pos t.isLt, Matrix.mul_one]
  by_cases he : cs.isEmpty = true
  · have hn : cs = [] := List.isEmpty_iff.mp he
    subst cs
    simp only [hcLocalHadamardWord, List.isEmpty_nil, if_true, List.all_nil]
    rw [finite_phase_word_run, hh]
  · have hb : finiteWordLegal W (hcPrepBWord t) = true := by
      simp [hcPrepBWord, finiteWordLegal, finiteCodeLegal, t.isLt]
    have hpre : finiteCodeWordMatrix W (finiteWordAdjoint (hcPrepBWord t) ++ [.h t.val]) =
        wireGate W t ((hcPrepBMatrix * Hadamard)ᴴ) := by
      rw [hcWordMatrix_append, hcWordMatrix_adjoint W _ hb, hcPrepBWord_matrix, hh,
        wireGate_conjTranspose, wireGate_mul, Matrix.conjTranspose_mul, hadamard_conjTranspose]
    have hpost : finiteCodeWordMatrix W ([.h t.val] ++ hcPrepBWord t) =
        wireGate W t (hcPrepBMatrix * Hadamard) := by
      rw [hcWordMatrix_append, hcPrepBWord_matrix, hh, wireGate_mul]
    have hpreRun : Run (1 : Matrix (Reg W) (Reg W) ℂ)
        (finiteCodeCircuit W (finiteWordAdjoint (hcPrepBWord t) ++ [.h t.val])) (Qatlib.Foundations.PureStateMath.Ket x) =
        ApplyGate (wireGate W t ((hcPrepBMatrix * Hadamard)ᴴ)) (Qatlib.Foundations.PureStateMath.Ket x) := by
      rw [finite_phase_word_run, hpre]
    have hw : hcLocalHadamardWord t cs ws =
        (finiteWordAdjoint (hcPrepBWord t) ++ [.h t.val]) ++
          (hcNegativeMCXWord cs t ws ++ ([.h t.val] ++ hcPrepBWord t)) := by
      simp only [hcLocalHadamardWord, he, Bool.false_eq_true, if_false, List.append_assoc]
    rw [hw, hcLocalRun_append, hcLocalRun_append, hpreRun,
      hcNegativeMCXWord_after_wire cs t ws hnd hlen _ x hclean]
    cases hf : cs.all (fun w => !(x w))
    · simp only [Bool.false_eq_true, if_false]
      rw [finite_phase_word_run, hpost, ← applyGate_mul, wireGate_mul,
        hcPrep_target_inverse, wireGate_one, applyGate_one]
    · simp only [if_true]
      rw [finite_phase_word_run, hpost, ← applyGate_mul, ← applyGate_mul,
        wireGate_mul, wireGate_mul, hcPrep_target_conj]

end QuantumAlgorithmResearch.CouplingWarmStart
