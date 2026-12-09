import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidatePhaseInputs
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixProducts
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixAssembly
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The entire original matrix word from five natural fields. The front end,
three calls of the same fixed phase machine, four products and all eight matrix
copies run consecutively. Original fields, sum, seed and assembly residues are
retained for the parent's actual residual erasure. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixSource
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev F := PaidCandidatePhaseInputs.Slot
abbrev R := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot
abbrev P := PaidCandidateMatrixProducts.Slot
abbrev A := PaidCandidateMatrixAssembly.Slot
inductive Slot where
  | front (k : F) | phase (i : Fin 3) (k : R) | product (k : P) | assembly (k : A)
  deriving DecidableEq, Fintype
inductive Label (qM : ℕ) where
  | front (l : PaidCandidatePhaseInputs.Label) | phase (i : Fin 3) (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qM)
  | product (l : PaidCandidateMatrixProducts.Label) | assembly (l : PaidCandidateMatrixAssembly.Label) | done
  deriving DecidableEq, Fintype
instance (qM : ℕ) : Inhabited (Label qM) := ⟨.front default⟩
abbrev Local := PaidCandidatePhaseInputs.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local ×
  PaidCandidateMatrixProducts.Local × PaidCandidateMatrixAssembly.Local
abbrev Config (qM : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label qM) Local
abbrev rawSlot : Slot := .front PaidCandidatePhaseInputs.rawSlot
abbrev outputSlot : Slot := .assembly PaidCandidateMatrixAssembly.outputSlot

def phaseCode (i : Fin 3) (k : R) : Slot :=
  if k = .raw then .front (PaidCandidatePhaseInputs.outputSlot i) else .phase i k
def productsCode : P → Slot
  | .parse i .raw => .phase i .output | k => .product k
def assemblyCode : A → Slot
  | .part i => .product (PaidCandidateMatrixProducts.outputSlot i) | k => .assembly k

theorem phaseCode_inj (i : Fin 3) : Function.Injective (phaseCode i) := by
  intro a b h; simp only [phaseCode] at h; split_ifs at h <;> simp_all
private def recoverProduct : Slot → P
  | .phase i _ => .parse i .raw | .product k => k | _ => .parse 0 .raw
theorem productsCode_inj : Function.Injective productsCode := by
  have hleft (k : P) : recoverProduct (productsCode k) = k := by
    cases k with
    | parse i k => cases k <;> rfl
    | _ => rfl
  intro a b h
  exact (hleft a).symm.trans ((congrArg recoverProduct h).trans (hleft b))
theorem assemblyCode_inj : Function.Injective assemblyCode := by
  intro a b h; cases a <;> cases b <;> simp_all [assemblyCode]
def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidCandidatePhaseInputs.Local) : Local := (w, v.2)
def getPhase (v : Local) := v.2.1
def putPhase (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1, w, v.2.2)
def getProducts (v : Local) := v.2.2.1
def putProducts (v : Local) (w : PaidCandidateMatrixProducts.Local) : Local := (v.1, v.2.1, w, v.2.2.2)
def getAssembly (v : Local) := v.2.2.2
def putAssembly (v : Local) (w : PaidCandidateMatrixAssembly.Local) : Local := (v.1, v.2.1, v.2.2.1, w)
def afterPhase {qM : ℕ} : Fin 3 → Label qM
  | 0 => .phase 1 default | 1 => .phase 2 default | _ => .product default

def program {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM + 1))) :
    Label qM → TM2.Stmt (fun _ : Slot => Bool) (Label qM) Local
  | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.phase 0 default) getFront putFront (PaidCandidatePhaseInputs.program l)
  | .phase i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (phaseCode i) (Label.phase i) (afterPhase i) getPhase putPhase (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
  | .product l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt productsCode Label.product (.assembly default) getProducts putProducts (PaidCandidateMatrixProducts.program l)
  | .assembly l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt assemblyCode Label.assembly .done getAssembly putAssembly (PaidCandidateMatrixAssembly.program l)
  | .done => .load (fun _ => default) .halt

def input (q r s t d : ℕ) : Bits := PaidCandidatePhaseInputs.input q r s t d
def initialStack (q r s t d : ℕ) : Slot → Bits := Function.update (fun _ => []) rawSlot (input q r s t d).reverse
def initial {qM : ℕ} (q r s t d : ℕ) : Config qM := TM2.init rawSlot (input q r s t d).reverse

def frontState (q r s t d n : ℕ) (k : F) : Bits :=
  if k = PaidCandidatePhaseInputs.outputSlot 0 ∧ 0 < n then []
  else if k = PaidCandidatePhaseInputs.outputSlot 1 ∧ 1 < n then []
  else if k = PaidCandidatePhaseInputs.outputSlot 2 ∧ 2 < n then []
  else PaidCandidatePhaseInputs.finalState q r s t d k
def phaseState (q r s t d n : ℕ) : Slot → Bits
  | .front k => frontState q r s t d n k
  | .phase i k => if k = .output ∧ i.val < n then (GaussianCodec.encode (CandidateMatrixData.phase q r s t d i)).reverse else []
  | _ => []
noncomputable def afterProducts (q r s t d : ℕ) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame productsCode (phaseState q r s t d 3)
    (PaidCandidateMatrixProducts.finalState (CandidateMatrixData.phase q r s t d 0)
      (CandidateMatrixData.phase q r s t d 1) (CandidateMatrixData.phase q r s t d 2))
noncomputable def finalState (q r s t d : ℕ) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame assemblyCode (afterProducts q r s t d)
    (PaidCandidateMatrixAssembly.finalState (CandidateMatrixData.parts q r s t d))

def phaseTime (D K H J G C q r s t d : ℕ) (i : Fin 3) : ℕ :=
  C * PaidCayleyPhaseResources.sizeBudget D K H J G q
    (CandidateMatrixData.firstIndex r s t i) (CandidateMatrixData.secondIndex t i) d
def budget (D K H J G C q r s t d : ℕ) : ℕ :=
  PaidCandidatePhaseInputs.budget q r s t d +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CandidateMatrixData.phaseInput q r s t d 0).length (phaseTime D K H J G C q r s t d 0) +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CandidateMatrixData.phaseInput q r s t d 1).length (phaseTime D K H J G C q r s t d 1) +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CandidateMatrixData.phaseInput q r s t d 2).length (phaseTime D K H J G C q r s t d 2) +
  PaidCandidateMatrixProducts.budget (CandidateMatrixData.phase q r s t d 0)
    (CandidateMatrixData.phase q r s t d 1) (CandidateMatrixData.phase q r s t d 2) +
  PaidCandidateMatrixAssembly.budget (CandidateMatrixData.parts q r s t d) + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj; rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm
private theorem lift {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM + 1)))
    {K Λ σ : Type} [DecidableEq K] [Inhabited σ]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label qM) (ret : Label qM)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P₀ : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program M (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P₀ l))
    (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P₀ ⟨some l, get default, a⟩ ⟨none, default, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j)
    (hd : put default default = default) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (labels l), default, S⟩ ⟨some ret, default, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P₀ (program M) hcode default ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, hs, hi, hf, hd] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc

private theorem phaseInput_eq (q r s t d : ℕ) (i : Fin 3) :
    PaidCandidatePhaseInputs.phaseInput q r s t d i = CandidateMatrixData.phaseInput q r s t d i := by
  fin_cases i <;> rfl

private theorem front_call {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM + 1))) (q r s t d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial q r s t d)
      ⟨some (.phase 0 default), default, phaseState q r s t d 0⟩ (PaidCandidatePhaseInputs.budget q r s t d) := by
  refine lift M Slot.front (fun _ _ h => Slot.front.inj h) Label.front (.phase 0 default) getFront putFront
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidCandidatePhaseInputs.program (fun _ => rfl)
    (initialStack q r s t d) (phaseState q r s t d 0) _ _ default _
    (PaidCandidatePhaseInputs.source_exec q r s t d) ?_ ?_ ?_ rfl
  · intro k; simp [initialStack, rawSlot, input, Function.update]
  · intro k; simp [phaseState, frontState]
  · intro j hj; cases j with
    | front k => exact (hj k rfl).elim
    | phase i k => simp [phaseState, initialStack, rawSlot]
    | _ => rfl

private theorem phase_call {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM + 1)))
    (D K H J G C q r s t d : ℕ) (i : Fin 3)
    (hM : Runs M (CandidateMatrixData.phaseInput q r s t d i)
      (GaussianCodec.encode (CandidateMatrixData.phase q r s t d i))
      (phaseTime D K H J G C q r s t d i) (phaseTime D K H J G C q r s t d i)) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.phase i default), default, phaseState q r s t d i.val⟩
      ⟨some (afterPhase i), default, phaseState q r s t d (i.val + 1)⟩
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CandidateMatrixData.phaseInput q r s t d i).length (phaseTime D K H J G C q r s t d i)) := by
  refine lift M (phaseCode i) (phaseCode_inj i) (Label.phase i) (afterPhase i) getPhase putPhase
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _ => rfl)
    (phaseState q r s t d i.val) (phaseState q r s t d (i.val + 1)) _ _ default _
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M _ _ _ _ hM) ?_ ?_ ?_ rfl
  · intro k; cases k with
    | raw =>
      fin_cases i <;> simp [phaseCode, phaseState, frontState, PaidCandidatePhaseInputs.outputSlot,
        PaidCandidatePhaseInputs.output, phaseInput_eq]
    | _ => simp [phaseCode, phaseState]
  · intro k; cases k <;> fin_cases i <;>
      simp [phaseCode, phaseState, frontState, PaidCandidatePhaseInputs.outputSlot]
  · intro j hj
    cases j with
    | front k =>
      cases k with
      | output j =>
        fin_cases i <;> fin_cases j <;> first
          | exact (hj .raw rfl).elim
          | simp [phaseState, frontState, PaidCandidatePhaseInputs.outputSlot]
      | _ => simp [phaseState, frontState, PaidCandidatePhaseInputs.outputSlot]
    | phase j k =>
      cases k with
      | output =>
        by_cases hij : i = j
        · subst j; exact (hj .output rfl).elim
        · have hv : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
          have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
          simp [phaseState, hlt]
      | _ => simp [phaseState]
    | _ => rfl

private theorem products_input (q r s t d : ℕ) (k : P) :
    phaseState q r s t d 3 (productsCode k) =
      (PaidCandidateMatrixProducts.initial (CandidateMatrixData.phase q r s t d 0)
        (CandidateMatrixData.phase q r s t d 1) (CandidateMatrixData.phase q r s t d 2)).stk k := by
  rw [PaidCandidateMatrixProducts.initial_state]
  cases k with
  | parse i k => fin_cases i <;> cases k <;>
      simp [productsCode, phaseState, PaidCandidateMatrixProducts.inputSlot]
  | copy w k => cases k <;> simp [productsCode, phaseState, PaidCandidateMatrixProducts.inputSlot]
  | hand i k => simp [productsCode, phaseState, PaidCandidateMatrixProducts.inputSlot]
  | multiply i k => simp [productsCode, phaseState, PaidCandidateMatrixProducts.inputSlot]

private theorem assembly_input (q r s t d : ℕ) (k : A) :
    afterProducts q r s t d (assemblyCode k) =
      (PaidCandidateMatrixAssembly.initial (CandidateMatrixData.parts q r s t d)).stk k := by
  cases k with
  | part i =>
    have he : assemblyCode (.part i) = productsCode (PaidCandidateMatrixProducts.outputSlot i) := rfl
    rw [he, afterProducts, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ productsCode_inj, PaidCandidateMatrixProducts.output]
    rfl
  | negAi k =>
    rw [afterProducts, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ (assemblyCode (.negAi k)) (by
      intro j; cases j with
      | parse i j => cases j <;> simp [productsCode, assemblyCode]
      | _ => simp [productsCode, assemblyCode])]
    cases k <;> rfl
  | negBr k =>
    rw [afterProducts, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ (assemblyCode (.negBr k)) (by
      intro j; cases j with
      | parse i j => cases j <;> simp [productsCode, assemblyCode]
      | _ => simp [productsCode, assemblyCode])]
    cases k <;> rfl
  | _ =>
    rw [afterProducts, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ _ (by
      intro j; cases j with
      | parse i j => cases j <;> simp [productsCode, assemblyCode]
      | _ => simp [productsCode, assemblyCode])]
    rfl

theorem source_exec {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM + 1))) (D K H J G C : ℕ)
    (hPhase : ∀ q r t d, Runs M (PaidCayleyInput.input q r t d)
      (GaussianCodec.encode (RedundantCayley.phaseData q ((r : ℤ) - t) d))
      (C * PaidCayleyPhaseResources.sizeBudget D K H J G q r t d)
      (C * PaidCayleyPhaseResources.sizeBudget D K H J G q r t d))
    (q r s t d : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial q r s t d)
      ⟨none, default, finalState q r s t d⟩ (budget D K H J G C q r s t d) := by
  have hm (i : Fin 3) := hPhase q (CandidateMatrixData.firstIndex r s t i) (CandidateMatrixData.secondIndex t i) d
  have e0 := front_call M q r s t d
  have e1 := phase_call M D K H J G C q r s t d 0 (hm 0)
  have e2 := phase_call M D K H J G C q r s t d 1 (hm 1)
  have e3 := phase_call M D K H J G C q r s t d 2 (hm 2)
  have e4 := lift M productsCode productsCode_inj Label.product (.assembly default) getProducts putProducts
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidCandidateMatrixProducts.program (fun _ => rfl)
    (phaseState q r s t d 3) (afterProducts q r s t d) _ _ default _
    (PaidCandidateMatrixProducts.source_exec (CandidateMatrixData.phase q r s t d 0)
      (CandidateMatrixData.phase q r s t d 1) (CandidateMatrixData.phase q r s t d 2))
    (products_input q r s t d) (fun k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ productsCode_inj k)
    (fun j hj => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j hj) rfl
  have e5 := lift M assemblyCode assemblyCode_inj Label.assembly .done getAssembly putAssembly
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidCandidateMatrixAssembly.program (fun _ => rfl)
    (afterProducts q r s t d) (finalState q r s t d) _ _ default _
    (PaidCandidateMatrixAssembly.source_exec (CandidateMatrixData.parts q r s t d))
    (assembly_input q r s t d) (fun k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ assemblyCode_inj k)
    (fun j hj => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j hj) rfl
  have e6 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done, default, finalState q r s t d⟩
      ⟨none, default, finalState q r s t d⟩ 1 := ⟨1, rfl, le_rfl⟩
  simpa only [budget, putFront, putPhase, putProducts, putAssembly, Nat.add_assoc] using
    (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6

theorem output (q r s t d : ℕ) : finalState q r s t d outputSlot =
    (CandidateMatrixData.encode q r s t d).reverse := by
  rw [finalState, show outputSlot = assemblyCode PaidCandidateMatrixAssembly.outputSlot by rfl,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ assemblyCode_inj, PaidCandidateMatrixAssembly.output]
  rfl

theorem front_residual (q r s t d : ℕ) (k : F)
    (h0 : k ≠ PaidCandidatePhaseInputs.outputSlot 0)
    (h1 : k ≠ PaidCandidatePhaseInputs.outputSlot 1)
    (h2 : k ≠ PaidCandidatePhaseInputs.outputSlot 2) :
    finalState q r s t d (.front k) = PaidCandidatePhaseInputs.finalState q r s t d k := by
  rw [finalState, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ (Slot.front k) (by
    intro j; cases j <;> simp [assemblyCode])]
  rw [afterProducts, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ (Slot.front k) (by
    intro j; cases j with
    | parse i j => cases j <;> simp [productsCode]
    | _ => simp [productsCode])]
  simp [phaseState, frontState, h0, h1, h2]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCandidateMatrixSource
