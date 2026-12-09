import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidAngleInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinPiResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalFraction
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidBinaryMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionNegation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantFractionDivision
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! The actual original small-angle program from q/r/t/d fields.
Every stage reads a preceding physical output. The canonical signed difference,
pi approximation, and both divisors are computed rather than supplied.
Arithmetic residuals are retained explicitly for the paid residual compiler. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSmallAngleSource
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
inductive Slot where
  | front (k : PaidAngleInput.Slot)
  | pi (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
  | neg (k : PaidFractionNegation.Slot)
  | index (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
  | den (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
  | mul (k : PaidBinaryMachineCall.Slot)
  | div (k : PaidBinaryMachineCall.Slot)
  deriving DecidableEq, Fintype
inductive Label (qP qI qN qM qV : ℕ) where
  | front (l : PaidAngleInput.Label)
  | pi (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qP)
  | neg (l : PaidFractionNegation.Label)
  | index (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qI)
  | den (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qN)
  | mul (l : PaidBinaryMachineCall.Label qM)
  | div (l : PaidBinaryMachineCall.Label qV)
  | done
  deriving DecidableEq, Fintype
instance (qP qI qN qM qV : ℕ) : Inhabited (Label qP qI qN qM qV) := ⟨.front default⟩
abbrev Local := PaidAngleInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidFractionNegation.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidBinaryMachineCall.Local × PaidBinaryMachineCall.Local
abbrev Config (qP qI qN qM qV : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label qP qI qN qM qV) Local
abbrev outputSlot : Slot := .div PaidBinaryMachineCall.outputSlot

def indexValue (r t : ℕ) : ℤ := (r : ℤ) - t
def indexFrac (r t : ℕ) : Frac := ofInt (indexValue r t)
def numerator (r t d : ℕ) : Frac := mul (neg (RedundantCayley.pi d)) (indexFrac r t)
def divisor (q : ℕ) : Frac := ofNat (8 * q)
def angle (q r t d : ℕ) : Frac := RedundantCayley.smallAngle q (indexValue r t) d
def piTime (D K d : ℕ) : ℕ := K * PaidMachinPiResources.sizeBudget D d
def indexTime (K r t : ℕ) : ℕ := K * (1 + (natBits r ++ natBits t).length) ^ 3
def denTime (K q : ℕ) : ℕ := K * (1 + (natBits q).length) ^ 3
def mulTime (K r t d : ℕ) : ℕ :=
  K * (1 + (RedundantGridTable.encode (neg (RedundantCayley.pi d)) ++ RedundantGridTable.encode (indexFrac r t)).length) ^ 3
def divTime (K q r t d : ℕ) : ℕ :=
  K * (1 + (RedundantGridTable.encode (numerator r t d) ++ RedundantGridTable.encode (divisor q)).length) ^ 3

def piCode (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) : Slot :=
  if k = Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot then .front PaidAngleInput.precisionSlot else .pi k
theorem piCode_inj : Function.Injective piCode := by
  intro a b h; simp only [piCode] at h; split_ifs at h <;> simp_all

def negCode (k : PaidFractionNegation.Slot) : Slot :=
  if k = .source then .pi Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot else .neg k
theorem negCode_inj : Function.Injective negCode := by
  intro a b h; simp only [negCode] at h; split_ifs at h <;> simp_all

def indexCode (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) : Slot :=
  if k = Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot then .front PaidAngleInput.indexSlot else .index k
theorem indexCode_inj : Function.Injective indexCode := by
  intro a b h; simp only [indexCode] at h; split_ifs at h <;> simp_all

def denCode (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) : Slot :=
  if k = Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot then .front PaidAngleInput.qSlot else .den k
theorem denCode_inj : Function.Injective denCode := by
  intro a b h; simp only [denCode] at h; split_ifs at h <;> simp_all

def mulCode (k : PaidBinaryMachineCall.Slot) : Slot :=
  if k = PaidBinaryMachineCall.leftSlot then .neg .output
  else if k = PaidBinaryMachineCall.rightSlot then .index Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot else .mul k
theorem mulCode_inj : Function.Injective mulCode := by
  intro a b h; simp only [mulCode] at h; split_ifs at h <;> simp_all

def divCode (k : PaidBinaryMachineCall.Slot) : Slot :=
  if k = PaidBinaryMachineCall.leftSlot then .mul PaidBinaryMachineCall.outputSlot
  else if k = PaidBinaryMachineCall.rightSlot then .den Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot else .div k
theorem divCode_inj : Function.Injective divCode := by
  intro a b h; simp only [divCode] at h; split_ifs at h <;> simp_all

def get_front (v : Local) := v.1
def put_front (v : Local) (w : PaidAngleInput.Local) : Local := (w, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2)

def get_pi (v : Local) := v.2.1
def put_pi (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1, w, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2)

def get_neg (v : Local) := v.2.2.1
def put_neg (v : Local) (w : PaidFractionNegation.Local) : Local := (v.1, v.2.1, w, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2)

def get_index (v : Local) := v.2.2.2.1
def put_index (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1, v.2.1, v.2.2.1, w, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2)

def get_den (v : Local) := v.2.2.2.2.1
def put_den (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1, v.2.1, v.2.2.1, v.2.2.2.1, w, v.2.2.2.2.2.1, v.2.2.2.2.2.2)

def get_mul (v : Local) := v.2.2.2.2.2.1
def put_mul (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, w, v.2.2.2.2.2.2)

def get_div (v : Local) := v.2.2.2.2.2.2
def put_div (v : Local) (w : PaidBinaryMachineCall.Local) : Local := (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, w)

def program {qP qI qN qM qV : ℕ} (P : TM0.Machine Symbol (Fin (qP + 1))) (I : TM0.Machine Symbol (Fin (qI + 1)))
    (N : TM0.Machine Symbol (Fin (qN + 1))) (M : TM0.Machine Symbol (Fin (qM + 1)))
    (V : TM0.Machine Symbol (Fin (qV + 1))) :
    Label qP qI qN qM qV → TM2.Stmt (fun _ : Slot => Bool) (Label qP qI qN qM qV) Local
  | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.pi default)
      get_front put_front (PaidAngleInput.program l)
  | .pi l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt piCode Label.pi (.neg default)
      get_pi put_pi (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program P l)
  | .neg l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt negCode Label.neg (.index default)
      get_neg put_neg (PaidFractionNegation.program l)
  | .index l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt indexCode Label.index (.den default)
      get_index put_index (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program I l)
  | .den l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt denCode Label.den (.mul default)
      get_den put_den (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program N l)
  | .mul l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt mulCode Label.mul (.div default)
      get_mul put_mul (PaidBinaryMachineCall.program M l)
  | .div l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt divCode Label.div .done
      get_div put_div (PaidBinaryMachineCall.program V l)
  | .done => .load (fun _ => default) .halt

def state (raw qb ib db pb nb jb vb mb ob : Bits) : Slot → Bits
  | .front .raw => raw.reverse
  | .front .q => qb.reverse
  | .front .index => ib.reverse
  | .front .precision => db.reverse
  | .pi .output => pb.reverse
  | .neg .output => nb.reverse
  | .index .output => jb.reverse
  | .den .output => vb.reverse
  | .mul (.call .output) => mb.reverse
  | .div (.call .output) => ob.reverse
  | _ => []

def initialStack (q r t d : ℕ) : Slot → Bits :=
  state (PaidAngleInput.input q r t d) [] [] [] [] [] [] [] [] []

def afterFront (q r t d : ℕ) : Slot → Bits :=
  state [] (natBits q) (natBits r ++ natBits t) (natBits d) [] [] [] [] [] []

def afterPi (q r t d : ℕ) : Slot → Bits :=
  state [] (natBits q) (natBits r ++ natBits t) [] (RedundantGridTable.encode (RedundantCayley.pi d)) [] [] [] [] []

def afterNeg (q r t d : ℕ) : Slot → Bits :=
  state [] (natBits q) (natBits r ++ natBits t) [] (RedundantGridTable.encode (RedundantCayley.pi d)) (RedundantGridTable.encode (neg (RedundantCayley.pi d))) [] [] [] []

def afterIndex (q r t d : ℕ) : Slot → Bits :=
  state [] (natBits q) [] [] (RedundantGridTable.encode (RedundantCayley.pi d)) (RedundantGridTable.encode (neg (RedundantCayley.pi d))) (RedundantGridTable.encode (indexFrac r t)) [] [] []

def afterDen (q r t d : ℕ) : Slot → Bits :=
  state [] [] [] [] (RedundantGridTable.encode (RedundantCayley.pi d)) (RedundantGridTable.encode (neg (RedundantCayley.pi d))) (RedundantGridTable.encode (indexFrac r t)) (RedundantGridTable.encode (divisor q)) [] []

def afterMul (q r t d : ℕ) : Slot → Bits :=
  state [] [] [] [] (RedundantGridTable.encode (RedundantCayley.pi d)) [] [] (RedundantGridTable.encode (divisor q)) (RedundantGridTable.encode (numerator r t d)) []

def finalState (q r t d : ℕ) : Slot → Bits :=
  state [] [] [] [] (RedundantGridTable.encode (RedundantCayley.pi d)) [] [] [] [] (RedundantGridTable.encode (angle q r t d))

def budget (D K q r t d : ℕ) : ℕ :=
  PaidAngleInput.budget q r t d +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits d).length (piTime D K d) +
  PaidFractionNegation.budget (RedundantCayley.pi d) +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits r ++ natBits t).length (indexTime K r t) +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits q).length (denTime K q) +
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (neg (RedundantCayley.pi d))) (RedundantGridTable.encode (indexFrac r t)) (mulTime K r t d) +
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (numerator r t d)) (RedundantGridTable.encode (divisor q)) (divTime K q r t d) + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {Λ₀ σ₀ K Λ σ : Type} [DecidableEq K]
    (parent : Λ₀ → TM2.Stmt (fun _ : Slot => Bool) Λ₀ σ₀)
    (code : K → Slot) (hinj : Function.Injective code)
    (labels : Λ → Λ₀) (ret : Λ₀) (get : σ₀ → σ) (put : σ₀ → σ → σ₀)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, parent (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : σ₀) (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, a⟩ ⟨none, last, b⟩ B)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution parent ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P parent hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc


theorem source_exec {qP qI qN qM qV : ℕ} (P : TM0.Machine Symbol (Fin (qP + 1))) (I : TM0.Machine Symbol (Fin (qI + 1)))
    (N : TM0.Machine Symbol (Fin (qN + 1))) (M : TM0.Machine Symbol (Fin (qM + 1)))
    (V : TM0.Machine Symbol (Fin (qV + 1))) (D K : ℕ)
    (hP : ∀ d, Runs P (natBits d) (RedundantGridTable.encode (RedundantCayley.pi d)) (piTime D K d) (piTime D K d))
    (hI : ∀ r t, Runs I (natBits r ++ natBits t) (RedundantGridTable.encode (indexFrac r t)) (indexTime K r t) (indexTime K r t))
    (hN : ∀ q, Runs N (natBits q) (RedundantGridTable.encode (divisor q)) (denTime K q) (denTime K q))
    (hM : ∀ x y : Frac, Runs M (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (RedundantGridTable.encode (mul x y))
      (K * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (K * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3))
    (hV : ∀ x y : Frac, Runs V (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (RedundantGridTable.encode (div x y))
      (K * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3)
      (K * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3))
    (q r t d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P I N M V)
      (TM2.init (.front .raw) (PaidAngleInput.input q r t d).reverse)
      ⟨none, default, finalState q r t d⟩ (budget D K q r t d) := by
  have e0 := lift (program P I N M V) Slot.front (fun _ _ h => Slot.front.inj h) Label.front (.pi default)
    get_front put_front (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (PaidAngleInput.program) (fun _ => rfl) default
    (initialStack q r t d) (afterFront q r t d)
    (PaidAngleInput.initial q r t d).stk (PaidAngleInput.finalState q r t d)
    default default _ (PaidAngleInput.source_exec q r t d)
    (by intro k; cases k <;> rfl)
    (by intro k; cases k <;> rfl)
    (by
      intro j hj
      cases j with
      | front k => exact (hj k rfl).elim
      | pi k => cases k <;> rfl
      | neg k => cases k <;> rfl
      | index k => cases k <;> rfl
      | den k => cases k <;> rfl
      | mul k => cases k <;> rename_i k <;> cases k <;> rfl
      | div k => cases k <;> rename_i k <;> cases k <;> rfl)
  have e1 := lift (program P I N M V) piCode piCode_inj Label.pi (.neg default)
    get_pi put_pi (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program P) (fun _ => rfl) default
    (afterFront q r t d) (afterPi q r t d)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := qP) (natBits d)).stk (Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot (RedundantGridTable.encode (RedundantCayley.pi d)).reverse)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec P _ _ _ _ (hP d))
    (by intro k; cases k <;> simp [piCode, state, afterFront, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot, TM2.init])
    (by intro k; cases k <;> simp [piCode, state, afterPi, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro j hj; cases j <;> rename_i k <;> cases k <;> (try (rename_i j; cases j)) <;> first
      | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot rfl).elim
      | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot rfl).elim
      | simp [afterFront, afterPi, state])
  have e2 := lift (program P I N M V) negCode negCode_inj Label.neg (.index default)
    get_neg put_neg (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (PaidFractionNegation.program) (fun _ => rfl) default
    (afterPi q r t d) (afterNeg q r t d)
    (PaidFractionNegation.initial (RedundantCayley.pi d)).stk (PaidFractionNegation.finalState (RedundantCayley.pi d))
    default default _ (PaidFractionNegation.source_exec (RedundantCayley.pi d))
    (by intro k; cases k <;> simp [negCode, state, afterPi, PaidFractionNegation.initial, PaidFractionNegation.state])
    (by intro k; cases k <;> simp [negCode, state, afterNeg, PaidFractionNegation.finalState, PaidFractionNegation.state])
    (by intro j hj; cases j <;> rename_i k <;> cases k <;> (try (rename_i j; cases j)) <;> first
      | exact (hj .source rfl).elim
      | exact (hj .output rfl).elim
      | simp [afterPi, afterNeg, state])
  have e3 := lift (program P I N M V) indexCode indexCode_inj Label.index (.den default)
    get_index put_index (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program I) (fun _ => rfl) default
    (afterNeg q r t d) (afterIndex q r t d)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := qI) (natBits r ++ natBits t)).stk (Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot (RedundantGridTable.encode (indexFrac r t)).reverse)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec I _ _ _ _ (hI r t))
    (by intro k; cases k <;> simp [indexCode, state, afterNeg, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot, TM2.init])
    (by intro k; cases k <;> simp [indexCode, state, afterIndex, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro j hj; cases j <;> rename_i k <;> cases k <;> (try (rename_i j; cases j)) <;> first
      | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot rfl).elim
      | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot rfl).elim
      | simp [afterNeg, afterIndex, state])
  have e4 := lift (program P I N M V) denCode denCode_inj Label.den (.mul default)
    get_den put_den (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program N) (fun _ => rfl) default
    (afterIndex q r t d) (afterDen q r t d)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := qN) (natBits q)).stk (Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot (RedundantGridTable.encode (divisor q)).reverse)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec N _ _ _ _ (hN q))
    (by intro k; cases k <;> simp [denCode, state, afterIndex, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot, TM2.init])
    (by intro k; cases k <;> simp [denCode, state, afterDen, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro j hj; cases j <;> rename_i k <;> cases k <;> (try (rename_i j; cases j)) <;> first
      | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot rfl).elim
      | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot rfl).elim
      | simp [afterIndex, afterDen, state])
  have e5 := lift (program P I N M V) mulCode mulCode_inj Label.mul (.div default)
    get_mul put_mul (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (PaidBinaryMachineCall.program M) (fun _ => rfl) default
    (afterDen q r t d) (afterMul q r t d)
    (PaidBinaryMachineCall.initial (q := qM) (RedundantGridTable.encode (neg (RedundantCayley.pi d))) (RedundantGridTable.encode (indexFrac r t))).stk (PaidBinaryMachineCall.finalState (RedundantGridTable.encode (numerator r t d)))
    default default _ (PaidBinaryMachineCall.source_exec M _ _ _ _ _ (hM (neg (RedundantCayley.pi d)) (indexFrac r t)))
    (by intro k; cases k <;> rename_i k <;> cases k <;> simp [mulCode, state, afterDen, PaidBinaryMachineCall.initial, PaidBinaryMachineCall.state, PaidBinaryMachineCall.leftSlot, PaidBinaryMachineCall.rightSlot, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro k; cases k <;> rename_i k <;> cases k <;> simp [mulCode, state, afterMul, PaidBinaryMachineCall.finalState, PaidBinaryMachineCall.state, PaidBinaryMachineCall.leftSlot, PaidBinaryMachineCall.rightSlot, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot])
    (by intro j hj; cases j <;> rename_i k <;> cases k <;> (try (rename_i j; cases j)) <;> first
      | exact (hj PaidBinaryMachineCall.leftSlot rfl).elim
      | exact (hj PaidBinaryMachineCall.rightSlot rfl).elim
      | exact (hj PaidBinaryMachineCall.outputSlot rfl).elim
      | simp [afterDen, afterMul, state])
  have e6 := lift (program P I N M V) divCode divCode_inj Label.div .done
    get_div put_div (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (PaidBinaryMachineCall.program V) (fun _ => rfl) default
    (afterMul q r t d) (finalState q r t d)
    (PaidBinaryMachineCall.initial (q := qV) (RedundantGridTable.encode (numerator r t d)) (RedundantGridTable.encode (divisor q))).stk (PaidBinaryMachineCall.finalState (RedundantGridTable.encode (angle q r t d)))
    default default _ (PaidBinaryMachineCall.source_exec V _ _ _ _ _ (hV (numerator r t d) (divisor q)))
    (by intro k; cases k <;> rename_i k <;> cases k <;> simp [divCode, state, afterMul, PaidBinaryMachineCall.initial, PaidBinaryMachineCall.state, PaidBinaryMachineCall.leftSlot, PaidBinaryMachineCall.rightSlot, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot, PaidBinaryMachineCall.outputSlot])
    (by intro k; cases k <;> rename_i k <;> cases k <;> simp [divCode, state, finalState, PaidBinaryMachineCall.finalState, PaidBinaryMachineCall.state, PaidBinaryMachineCall.leftSlot, PaidBinaryMachineCall.rightSlot, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot, PaidBinaryMachineCall.outputSlot])
    (by intro j hj; cases j <;> rename_i k <;> cases k <;> (try (rename_i j; cases j)) <;> first
      | exact (hj PaidBinaryMachineCall.leftSlot rfl).elim
      | exact (hj PaidBinaryMachineCall.rightSlot rfl).elim
      | exact (hj PaidBinaryMachineCall.outputSlot rfl).elim
      | simp [afterMul, finalState, state])
  have e7 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program P I N M V) ⟨some .done, default, finalState q r t d⟩
      ⟨none, default, finalState q r t d⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hi : (TM2.init (.front .raw) (PaidAngleInput.input q r t d).reverse : Config qP qI qN qM qV) =
      ⟨some (.front default), default, initialStack q r t d⟩ := by
    unfold TM2.init
    congr 1
    funext k
    cases k <;> rename_i j <;> cases j <;> (try (rename_i i; cases i)) <;> simp [initialStack, state]
  rw [hi]
  simpa only [budget, put_front, put_pi, put_neg, put_index, put_den, put_mul, put_div, piTime, indexTime, denTime, mulTime, divTime,
    angle, RedundantCayley.smallAngle, List.length_append] using
      ((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7

theorem output (q r t d : ℕ) :
    finalState q r t d outputSlot = (RedundantGridTable.encode (angle q r t d)).reverse := by
  simp [finalState, state]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidSmallAngleSource
