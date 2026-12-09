import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore
set_option backward.isDefEq.respectTransparency false in
inductive Slot where | raw | reader | markers | payload | first | second | result | temp | output deriving DecidableEq,Fintype
inductive Label where | run (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Label) | done deriving DecidableEq,Fintype
instance : Inhabited Label := ⟨.run (.start 0)⟩
abbrev Local := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
def state (raw reader markers payload first second result temp output : Bits) : Slot → Bits
 | .raw=>raw | .reader=>reader | .markers=>markers | .payload=>payload | .first=>first | .second=>second | .result=>result | .temp=>temp | .output=>output
def code : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot → Slot
 | .raw=>.raw | .reader=>.reader | .markers=>.markers | .payload=>.payload | .first=>.first | .second=>.second | .result=>.result | .temp=>.temp | .output=>.output
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
 | .run l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code Label.run Label.done id (fun _ x=>x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program l)
 | .done => .halt
private theorem code_inj : Function.Injective code := by intro x y h; cases x <;> cases y <;> simp_all [code]
private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot) (hinj : Function.Injective code)
    (S T : Slot → Bits) (data : K → Bits) (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hnc.trans_le hc


theorem source_exec (a b : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init Slot.raw (natBits a ++ natBits b).reverse)
      ⟨none, default, state [] [] [] [] [] [] [] [] (natBits (a+b)).reverse⟩
      (10000 * (1 + (natBits a ++ natBits b).length)^2 + 1) := by
  have e := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.source_exec a b
  have he : (TM2.init Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw (natBits a ++ natBits b).reverse : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Config) =
      ⟨some (.start 0), default, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state (natBits a ++ natBits b).reverse [] [] [] [] [] [] [] []⟩ := by
    have hs : Function.update (fun _ => []) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw (natBits a ++ natBits b).reverse =
        Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state (natBits a ++ natBits b).reverse [] [] [] [] [] [] [] [] := by
      funext j; cases j <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state]
    change (⟨some (.start 0), default, Function.update (fun _ => []) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Slot.raw (natBits a ++ natBits b).reverse⟩ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.Config) = _
    rw [hs]
  rw [he] at e
  have hS : ∀ k, (state (natBits a ++ natBits b).reverse [] [] [] [] [] [] [] []) (code k) =
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state (natBits a ++ natBits b).reverse [] [] [] [] [] [] [] []) k := by intro k; cases k <;> rfl
  have hT : ∀ k, (state [] [] [] [] [] [] [] [] (natBits (a+b)).reverse) (code k) =
      (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state [] [] [] [] [] [] [] [] (natBits (a+b)).reverse) k := by intro k; cases k <;> rfl
  have ho : ∀ j, (∀ k, code k ≠ j) → (state [] [] [] [] [] [] [] [] (natBits (a+b)).reverse) j =
      (state (natBits a ++ natBits b).reverse [] [] [] [] [] [] [] []) j := by
    intro j hj
    cases j <;> first
    | exact (hj .raw rfl).elim
    | exact (hj .reader rfl).elim
    | exact (hj .markers rfl).elim
    | exact (hj .payload rfl).elim
    | exact (hj .first rfl).elim
    | exact (hj .second rfl).elim
    | exact (hj .result rfl).elim
    | exact (hj .temp rfl).elim
    | exact (hj .output rfl).elim
  have r := lift code code_inj (fun l => .run l) .done id (fun _ x=>x) (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _=>rfl)
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.program (fun _=>rfl) default
    (state (natBits a ++ natBits b).reverse [] [] [] [] [] [] [] [])
    (state [] [] [] [] [] [] [] [] (natBits (a+b)).reverse)
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state (natBits a ++ natBits b).reverse [] [] [] [] [] [] [] [])
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.state [] [] [] [] [] [] [] [] (natBits (a+b)).reverse)
    (.start 0) default (10000*(1+(natBits a ++ natBits b).length)^2) e hS hT ho
  have hi : (TM2.init Slot.raw (natBits a ++ natBits b).reverse : Config) =
      ⟨some (.run (.start 0)), default, state (natBits a ++ natBits b).reverse [] [] [] [] [] [] [] []⟩ := by
    change (⟨some (.run (.start 0)),default,Function.update (fun _=>[]) Slot.raw (natBits a ++ natBits b).reverse⟩ : Config)=_
    congr 1
    funext j
    cases j <;> simp [state]
  rw [hi]
  have ef : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, default, state [] [] [] [] [] [] [] [] (natBits (a+b)).reverse⟩
      ⟨none, default, state [] [] [] [] [] [] [] [] (natBits (a+b)).reverse⟩ 1 := ⟨1,rfl,le_rfl⟩
  simpa using r.trans ef


theorem raw_adder :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))), 0<coef ∧ ∀ a b : ℕ,
      Runs M (natBits a ++ natBits b) (natBits (a+b))
        (coef*(1+(natBits a ++ natBits b).length)^2)
        (coef*(1+(natBits a ++ natBits b).length)^2) := by
  obtain ⟨q,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program Slot.raw Slot.output
  refine ⟨q,20000*C,M,Nat.mul_pos (by decide) hC,?_⟩
  intro a b
  obtain ⟨ticks,hr,hc⟩:=source_exec a b
  have he (bits:Bits) : state [] [] [] [] [] [] [] [] bits = Function.update (fun _=>[]) Slot.output bits := by
    funext j; cases j <;> simp [state]
  rw [he] at hr
  have hh:=hM (natBits a ++ natBits b) (natBits (a+b)) ticks default hr
  have ho : 1+(natBits (a+b)).length ≤ 4*(1+(natBits a ++ natBits b).length) := by
    have h:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.sum_bits_length a b
    simp only [List.length_append,natBits_length] at *; omega
  have hb2:=Nat.pow_le_pow_left ho 2
  have hb : C*((1+(natBits a ++ natBits b).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init Slot.raw (natBits a ++ natBits b).reverse)+(1+(natBits (a+b)).length)^2) ≤ 20000*C*(1+(natBits a ++ natBits b).length)^2 := by
    have h4 : (4 * (1+(natBits a ++ natBits b).length))^2 = 16 * (1+(natBits a ++ natBits b).length)^2 := by ring
    rw [h4] at hb2
    have hm : (1+(natBits a ++ natBits b).length)^2+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program ticks (TM2.init Slot.raw (natBits a ++ natBits b).reverse)+(1+(natBits (a+b)).length)^2 ≤ 20000*(1+(natBits a ++ natBits b).length)^2 := by
      have hB : 0 < (1+(natBits a ++ natBits b).length)^2 := by positivity
      nlinarith only [hc,hb2,hB]
    exact (Nat.mul_le_mul_left C hm).trans_eq (by ring)
  exact runs_mono hh hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore
