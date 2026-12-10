import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilderSourceExecution
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
open Turing


/-- Only the eight source-stage working stacks require an initial size bound.
The bound is discharged from the actual preceding W/W-adjoint run. -/
def SourceWorkBound (f : Store) (B : ℕ) : Prop :=
  ∀ w∈[Work.m,.wire,.count,.a,.b,.target,.scan,.test],
    (f (.work w)).length ≤ B

/-- Full physical source checkpoint, before the three fixed finishing records.
Every bank omitted from this expression is preserved byte for byte. -/
def sourceStore {n : ℕ} (f : Store) (i₀ : Reg n) : Store :=
  Function.update
    (Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update f (.work .m) (n+2).bits)
                    (.work .wire) (1 : ℕ).bits)
                    (.work .count) [])
                    (.work .a) [])
                    (.work .b) [])
                    (.work .target) (n+1).bits)
                    (.work .scan) [])
                    (.work .test) [])
                    (.work .source)
                      ((NativeWord.encodeBlock (NativeWord.source i₀)).reverse++
                        f (.work .source))

theorem sourceStore_numeric {n : ℕ} (f : Store) (i₀ : Reg n) (i : Fin 191) :
    sourceStore f i₀ (.numeric i)=f (.numeric i) := by simp [sourceStore]

theorem sourceStore_meta {n : ℕ} (f : Store) (i₀ : Reg n) (i : Fin 5) :
    sourceStore f i₀ (.meta i)=f (.meta i) := by simp [sourceStore]

theorem sourceStore_clean {n : ℕ} (f : Store) (i₀ : Reg n)
    (hf : ScratchClean f) : ScratchClean (sourceStore f i₀) := by
  simpa [sourceStore,ScratchClean] using hf

/-- A mathematical checkpoint store, with all unused banks framed by f.
It is used only to compose executions of the one fixed finite program. -/
def sourceFrame (f : Store) (m wire count a b target scan test : Bits)
    (ops : List NativeWord.Opcode) : Store := fun bank =>
  match bank with
  | .work .m => m
  | .work .wire => wire
  | .work .count => count
  | .work .a => a
  | .work .b => b
  | .work .target => target
  | .work .scan => scan
  | .work .test => test
  | .work .source => (NativeWord.encodeBlock ops).reverse++f (.work .source)
  | _ => f bank

theorem sourceFrame_clean (f : Store) (m wire count a b target scan test : Bits)
    (ops : List NativeWord.Opcode) (hf : ScratchClean f) :
    ScratchClean (sourceFrame f m wire count a b target scan test ops) := hf

def sourceChunks {n : ℕ} (i₀ : Reg n) : List (List NativeWord.Opcode) :=
  [NativeWord.reverseFlips i₀,
   [.x (2+n),.rzPi (2+n),.x (2+n)],
   NativeWord.descendingX (2+n),NativeWord.upStages (2+n),
   [.rzPi (2*n+2)],NativeWord.downStages (2+n),
   NativeWord.descendingX (2+n),NativeWord.reverseFlips i₀]

def sourcePrefix {n : ℕ} (i₀ : Reg n) (k : ℕ) : List NativeWord.Opcode :=
  ((sourceChunks i₀).take k).flatten

theorem sourcePrefix_complete {n : ℕ} (i₀ : Reg n) :
    sourcePrefix i₀ 8=NativeWord.source i₀ := by
  have h := NativeWord.source_expanded n i₀
  dsimp only at h
  have htarget : 2*(2+n)-2=2*n+2 := by omega
  rw [htarget] at h
  simpa [sourcePrefix,sourceChunks,List.append_assoc] using h.symm

theorem sourceFrame_final {n : ℕ} (f : Store) (i₀ : Reg n) :
    sourceFrame f (n+2).bits (1 : ℕ).bits [] [] [] (n+1).bits [] []
      (sourcePrefix i₀ 8)=sourceStore f i₀ := by
  rw [sourcePrefix_complete]
  funext bank
  cases bank with
  | numeric i => simp [sourceFrame,sourceStore]
  | «meta» i => simp [sourceFrame,sourceStore]
  | work w => cases w <;> simp [sourceFrame,sourceStore]

def sourceCheckpointStage (k : Fin 15) : Stage :=
  match k.val with
  | 0 => .sourceStart
  | 1 => .basisStart false
  | 2 => .basisLoop false
  | 3 => .zeroPrefix
  | 4 => .flipStart false
  | 5 => .flipLoop false
  | 6 => .andUpStart
  | 7 => .andUpLoop true
  | 8 => .central
  | 9 => .andDownLoop
  | 10 => .flipStart true
  | 11 => .flipLoop true
  | 12 => .basisStart true
  | 13 => .basisLoop true
  | _ => .finish

def sourceCheckpoint {n : ℕ} (f : Store) (i₀ : Reg n) (k : Fin 15) : Store :=
  let m := (n+2).bits
  let wire := f (.work .wire)
  let count := f (.work .count)
  let a := f (.work .a)
  let b := f (.work .b)
  let target := f (.work .target)
  let scan := f (.work .scan)
  let test := f (.work .test)
  let basis := (NativeWord.basisBits i₀).reverse
  let one := (1 : ℕ).bits
  let top := (n+1).bits
  match k.val with
  | 0 => f
  | 1 => sourceFrame f m wire count a b target scan test []
  | 2 => sourceFrame f m top count a b target basis test []
  | 3 => sourceFrame f m one count a b target [] test (sourcePrefix i₀ 1)
  | 4 => sourceFrame f m one count a b target [] test (sourcePrefix i₀ 2)
  | 5 => sourceFrame f m one m a b target [] test (sourcePrefix i₀ 2)
  | 6 => sourceFrame f m one [] a b target [] test (sourcePrefix i₀ 3)
  | 7 => sourceFrame f m one top [] one m [] test (sourcePrefix i₀ 3)
  | 8 => sourceFrame f m one (List.replicate top.length true)
      m (2*n+2).bits (2*n+3).bits [] test (sourcePrefix i₀ 4)
  | 9 => sourceFrame f m one top top (2*n+1).bits (2*n+2).bits
      [] test (sourcePrefix i₀ 5)
  | 10 => sourceFrame f m one [] [] [] top [] [] (sourcePrefix i₀ 6)
  | 11 => sourceFrame f m one m [] [] top [] [] (sourcePrefix i₀ 6)
  | 12 => sourceFrame f m one [] [] [] top [] [] (sourcePrefix i₀ 7)
  | 13 => sourceFrame f m top [] [] [] top basis [] (sourcePrefix i₀ 7)
  | _ => sourceFrame f m one [] [] [] top [] [] (sourcePrefix i₀ 8)

theorem sourceCheckpoint_meta {n : ℕ} (f : Store) (i₀ : Reg n)
    (k : Fin 15) (j : Fin 5) : sourceCheckpoint f i₀ k (.meta j)=f (.meta j) := by
  fin_cases k <;> rfl

theorem sourceCheckpoint_clean {n : ℕ} (f : Store) (i₀ : Reg n)
    (k : Fin 15) (hf : ScratchClean f) : ScratchClean (sourceCheckpoint f i₀ k) := by
  fin_cases k <;> exact hf

theorem sourceCheckpoint_final {n : ℕ} (f : Store) (i₀ : Reg n) :
    sourceCheckpoint f i₀ 14=sourceStore f i₀ :=
  sourceFrame_final f i₀

def sourceStepBound (n B : ℕ) : ℕ := 10000000*(n+B+2)^2

private theorem source_checkpoint_step {n : ℕ} (f : Store) (i₀ : Reg n)
    (B : ℕ) (hn : f (.meta 0)=n.bits)
    (hbasis : f (.meta 3)=NativeWord.basisBits i₀)
    (hf : ScratchClean f) (hwidth : SourceWorkBound f B)
    (k : Fin 14) (v : Local) :
    ∃ ticks w,ticks ≤ sourceStepBound n B ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
        ⟨some (.main (stagePC (sourceCheckpointStage k.castSucc))),v,
          sourceCheckpoint f i₀ k.castSucc⟩=
      some ⟨some (.main (stagePC (sourceCheckpointStage k.succ))),w,
          sourceCheckpoint f i₀ k.succ⟩ := by
  have hmB := hwidth .m (by simp)
  have hwB := hwidth .wire (by simp)
  have hcB := hwidth .count (by simp)
  have hsB := hwidth .scan (by simp)
  have htB := hwidth .test (by simp)
  have haB := hwidth .a (by simp)
  have hbB := hwidth .b (by simp)
  have htargetB := hwidth .target (by simp)
  have hbits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
  have htop := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (n+1)
  have hm := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (n+2)
  have hbLen : (NativeWord.basisBits i₀).length=n := by simp [NativeWord.basisBits]
  fin_cases k
  · obtain ⟨ticks,hticks,hr⟩ := source_start_execution n f v hn hf
    have hframe : Function.update f (.work .m) (n+2).bits=sourceCheckpoint f i₀ 1 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work w => cases w <;> simp [sourceCheckpoint,sourceFrame,NativeWord.encodeBlock]
    refine ⟨ticks,putIO v none,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,hmB,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC (.basisStart false))),putIO v none,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 1
    have hg := sourceCheckpoint_clean f i₀ 1 hf
    have hgn : g (.meta 0)=n.bits := hn
    have hgb : g (.meta 3)=NativeWord.basisBits i₀ := hbasis
    obtain ⟨ticks,hticks,hr⟩ := basis_start_execution false n
      (NativeWord.basisBits i₀) g v hgn hgb hg
    have hframe : Function.update
        (Function.update g (.work .scan) (NativeWord.basisBits i₀).reverse)
          (.work .wire) (n+1).bits=sourceCheckpoint f i₀ 2 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work w => cases w <;> simp [g,sourceCheckpoint,sourceFrame]
    change ticks ≤ 100*(n+(NativeWord.basisBits i₀).length+
      (f (.work .scan)).length+(f (.work .wire)).length+1) at hticks
    rw [hbLen] at hticks
    refine ⟨ticks,putIO v none,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,hsB,hwB,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC (.basisLoop false))),putIO v none,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 2
    have hg := sourceCheckpoint_clean f i₀ 2 hf
    obtain ⟨ticks,w,hticks,hr⟩ := basis_scan_execution false
      (NativeWord.basisBits i₀).reverse (n+1) g v rfl rfl hg
      (by simp [NativeWord.basisBits])
    have hframe : Function.update
        (Function.update (Function.update g (.work .scan) []) (.work .source)
          ((NativeWord.encodeBlock (basisScanOps (n+1)
            (NativeWord.basisBits i₀).reverse)).reverse++g (.work .source)))
          (.work .wire) (n+1-(NativeWord.basisBits i₀).reverse.length).bits=
        sourceCheckpoint f i₀ 3 := by
      rw [basisScanOps_actual]
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work wrk =>
        cases wrk <;>
          simp [g,sourceCheckpoint,sourceFrame,sourcePrefix,sourceChunks,
            NativeWord.basisBits,NativeWord.encodeBlock]
    simp only [List.length_reverse,hbLen] at hticks
    refine ⟨ticks,w,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC .zeroPrefix)),w,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 3
    have hg := sourceCheckpoint_clean f i₀ 3 hf
    obtain ⟨w,hr⟩ := zero_prefix_execution (n+2) g v rfl hg.1
    have hframe : zeroPrefixStore g (n+2)=sourceCheckpoint f i₀ 4 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work wrk =>
        cases wrk <;>
          simp [g,zeroPrefixStore,sourceCheckpoint,sourceFrame,sourcePrefix,sourceChunks,
            NativeWord.encodeBlock,List.flatMap_append,List.reverse_append,
            List.append_assoc,Nat.add_comm]
    refine ⟨12*(n+2).bits.length+22,w,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hm,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC (.flipStart false))),w,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 4
    have hg := sourceCheckpoint_clean f i₀ 4 hf
    obtain ⟨ticks,hticks,hr⟩ := flip_start_execution false g v hg
    have hframe : Function.update g (.work .count) (g (.work .m))=
        sourceCheckpoint f i₀ 5 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work w => cases w <;> simp [g,sourceCheckpoint,sourceFrame]
    change ticks ≤ 3*(n+2).bits.length+(f (.work .count)).length+7 at hticks
    refine ⟨ticks,putIO v none,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,hm,hcB,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC (.flipLoop false))),putIO v none,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 5
    have hg := sourceCheckpoint_clean f i₀ 5 hf
    obtain ⟨ticks,w,hticks,hr⟩ := flip_loop_execution false (n+2) g v rfl hg
    have hframe : Function.update (Function.update g (.work .count) []) (.work .source)
        ((NativeWord.encodeBlock (NativeWord.descendingX (n+2))).reverse++
          g (.work .source))=sourceCheckpoint f i₀ 6 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work wrk =>
        cases wrk <;>
          simp [g,sourceCheckpoint,sourceFrame,sourcePrefix,sourceChunks,
            NativeWord.encodeBlock,List.flatMap_append,List.reverse_append,
            List.append_assoc,Nat.add_comm]
    refine ⟨ticks,w,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC .andUpStart)),w,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 6
    have hg := sourceCheckpoint_clean f i₀ 6 hf
    have hgn : g (.meta 0)=n.bits := hn
    obtain ⟨ticks,hticks,hr⟩ := and_up_start_execution n (n+2) g v hgn rfl hg
    have hframe : upStartStore g n (n+2)=sourceCheckpoint f i₀ 7 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work wrk => cases wrk <;> simp [g,upStartStore,sourceCheckpoint,sourceFrame]
    change ticks ≤ 100*(n+(n+2)+([] : Bits).length+(f (.work .a)).length+
      (f (.work .b)).length+(f (.work .target)).length+1) at hticks
    simp only [List.length_nil] at hticks
    refine ⟨ticks,putIO v none,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,haB,hbB,htargetB,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC (.andUpLoop true))),putIO v none,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 7
    have hg := sourceCheckpoint_clean f i₀ 7 hf
    have hgc : binaryValue (g (.work .count))=n+1 := by
      simp [g,sourceCheckpoint,sourceFrame,binaryValue_bits]
    have hgm : g (.work .m)=(2+n).bits := by
      simp [g,sourceCheckpoint,sourceFrame,Nat.add_comm]
    have hga : g (.work .a)=[] := rfl
    have hgb : g (.work .b)=(1 : ℕ).bits := rfl
    have hgt : g (.work .target)=(2+n).bits := by
      simp [g,sourceCheckpoint,sourceFrame,Nat.add_comm]
    obtain ⟨ticks,w,hticks,hr⟩ := up_loop_execution n g v hgc hgm hga hgb hgt hg
    have hframe : upLoopStore g n (g (.work .count)).length=
        sourceCheckpoint f i₀ 8 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work wrk =>
        cases wrk <;>
          simp [g,upLoopStore,sourceCheckpoint,sourceFrame,sourcePrefix,sourceChunks,
            NativeWord.encodeBlock,List.flatMap_append,List.reverse_append,
            List.append_assoc,Nat.add_comm]
    have hcap := upLoopBound_le n (n+1).bits.length
    change ticks ≤ upLoopBound n (n+1).bits.length at hticks
    refine ⟨ticks,w,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,hcap,htop,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC .central)),w,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 8
    have hg := sourceCheckpoint_clean f i₀ 8 hf
    have hgn : g (.meta 0)=n.bits := hn
    obtain ⟨ticks,w,hticks,hr⟩ := central_execution n (n+2) (2*n+2) (2*n+3)
      g v hgn rfl rfl rfl hg
    have ha : n+2-1=n+1 := by omega
    have hb : 2*n+2-1=2*n+1 := by omega
    have ht : 2*n+3-1=2*n+2 := by omega
    have hframe : centralStore g n (n+2) (2*n+2) (2*n+3)=
        sourceCheckpoint f i₀ 9 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work wrk =>
        cases wrk <;>
          simp [g,centralStore,sourceCheckpoint,sourceFrame,sourcePrefix,sourceChunks,
            ha,hb,ht,NativeWord.encodeBlock,List.flatMap_append,List.reverse_append,
            List.append_assoc]
    change ticks ≤ 1000*(n+(n+2)+(2*n+2)+(2*n+3)+
      (List.replicate (n+1).bits.length true).length+1) at hticks
    simp only [List.length_replicate] at hticks
    refine ⟨ticks,w,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,htop,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC .andDownLoop)),w,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 9
    have hg := sourceCheckpoint_clean f i₀ 9 hf
    obtain ⟨ticks,w,hticks,hr⟩ := down_loop_execution (n+2) (n+1)
      (2*n+1) (2*n+2) (n+1) g v rfl rfl rfl rfl rfl hg
    have hsource : downLoopOps (n+2) (n+1) (2*n+1) (2*n+2) (n+1)=
        NativeWord.downStages (2+n) := by
      simpa only [Nat.add_comm n 2] using downStages_actual n
    have hframe : downLoopStore g (n+2) (n+1) (2*n+1) (2*n+2) (n+1)=
        sourceCheckpoint f i₀ 10 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work wrk =>
        cases wrk <;>
          simp [g,downLoopStore,sourceCheckpoint,sourceFrame,sourcePrefix,sourceChunks,
            hsource,NativeWord.encodeBlock,List.flatMap_append,List.reverse_append,
            List.append_assoc]
    have hcap := downLoopBound_le (n+2) (n+1) (2*n+1) (2*n+2) (n+1)
      (f (.work .test)).length
    change ticks ≤ downLoopBound (n+2) (n+1) (2*n+1) (2*n+2) (n+1)
      (f (.work .test)).length at hticks
    refine ⟨ticks,w,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,hcap,htB,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC (.flipStart true))),w,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 10
    have hg := sourceCheckpoint_clean f i₀ 10 hf
    obtain ⟨ticks,hticks,hr⟩ := flip_start_execution true g v hg
    have hframe : Function.update g (.work .count) (g (.work .m))=
        sourceCheckpoint f i₀ 11 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work w => cases w <;> simp [g,sourceCheckpoint,sourceFrame]
    change ticks ≤ 3*(n+2).bits.length+([] : Bits).length+7 at hticks
    simp only [List.length_nil] at hticks
    refine ⟨ticks,putIO v none,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,hm,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC (.flipLoop true))),putIO v none,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 11
    have hg := sourceCheckpoint_clean f i₀ 11 hf
    obtain ⟨ticks,w,hticks,hr⟩ := flip_loop_execution true (n+2) g v rfl hg
    have hframe : Function.update (Function.update g (.work .count) []) (.work .source)
        ((NativeWord.encodeBlock (NativeWord.descendingX (n+2))).reverse++
          g (.work .source))=sourceCheckpoint f i₀ 12 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work wrk =>
        cases wrk <;>
          simp [g,sourceCheckpoint,sourceFrame,sourcePrefix,sourceChunks,
            NativeWord.encodeBlock,List.flatMap_append,List.reverse_append,
            List.append_assoc,Nat.add_comm]
    refine ⟨ticks,w,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC (.basisStart true))),w,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 12
    have hg := sourceCheckpoint_clean f i₀ 12 hf
    have hgn : g (.meta 0)=n.bits := hn
    have hgb : g (.meta 3)=NativeWord.basisBits i₀ := hbasis
    obtain ⟨ticks,hticks,hr⟩ := basis_start_execution true n
      (NativeWord.basisBits i₀) g v hgn hgb hg
    have hframe : Function.update
        (Function.update g (.work .scan) (NativeWord.basisBits i₀).reverse)
          (.work .wire) (n+1).bits=sourceCheckpoint f i₀ 13 := by
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work w => cases w <;> simp [g,sourceCheckpoint,sourceFrame]
    change ticks ≤ 100*(n+(NativeWord.basisBits i₀).length+
      ([] : Bits).length+(1 : ℕ).bits.length+1) at hticks
    rw [hbLen] at hticks
    refine ⟨ticks,putIO v none,?_,?_⟩
    · dsimp only [sourceStepBound]
      norm_num only [List.length_nil] at hticks
      change ticks ≤ 100*(n+n+0+1+1) at hticks
      nlinarith only [hticks,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC (.basisLoop true))),putIO v none,out⟩ : Config)) hframe)
  · let g := sourceCheckpoint f i₀ 13
    have hg := sourceCheckpoint_clean f i₀ 13 hf
    obtain ⟨ticks,w,hticks,hr⟩ := basis_scan_execution true
      (NativeWord.basisBits i₀).reverse (n+1) g v rfl rfl hg
      (by simp [NativeWord.basisBits])
    have hframe : Function.update
        (Function.update (Function.update g (.work .scan) []) (.work .source)
          ((NativeWord.encodeBlock (basisScanOps (n+1)
            (NativeWord.basisBits i₀).reverse)).reverse++g (.work .source)))
          (.work .wire) (n+1-(NativeWord.basisBits i₀).reverse.length).bits=
        sourceCheckpoint f i₀ 14 := by
      rw [basisScanOps_actual]
      funext bank
      cases bank with
      | numeric i => rfl
      | «meta» i => rfl
      | work wrk =>
        cases wrk <;>
          simp [g,sourceCheckpoint,sourceFrame,sourcePrefix,sourceChunks,
            NativeWord.basisBits,NativeWord.encodeBlock,List.flatMap_append,
            List.reverse_append,List.append_assoc]
    simp only [List.length_reverse,hbLen] at hticks
    refine ⟨ticks,w,?_,?_⟩
    · dsimp only [sourceStepBound]
      nlinarith only [hticks,Nat.zero_le n,Nat.zero_le B]
    · exact hr.trans (congrArg (fun out =>
        some (⟨some (.main (stagePC .finish)),w,out⟩ : Config)) hframe)

private theorem source_checkpoints_run {n : ℕ} (f : Store) (i₀ : Reg n)
    (B : ℕ)
    (hstep : ∀ (k : Fin 14) (v : Local),
      ∃ ticks w,ticks ≤ sourceStepBound n B ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
          ⟨some (.main (stagePC (sourceCheckpointStage k.castSucc))),v,
            sourceCheckpoint f i₀ k.castSucc⟩=
        some ⟨some (.main (stagePC (sourceCheckpointStage k.succ))),w,
            sourceCheckpoint f i₀ k.succ⟩)
    (v : Local) (k : Fin 15) :
    ∃ ticks w,ticks ≤ k.val*sourceStepBound n B ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC .sourceStart)),v,f⟩=
      some ⟨some (.main (stagePC (sourceCheckpointStage k))),w,
        sourceCheckpoint f i₀ k⟩ := by
  refine Fin.induction ?_ (fun j ih => ?_) k
  · exact ⟨0,v,by simp,rfl⟩
  · obtain ⟨ticks,u,hticks,hr⟩ := ih
    obtain ⟨more,w,hmore,hnext⟩ := hstep j u
    refine ⟨ticks+more,w,?_,?_⟩
    · change ticks+more ≤ (j.val+1)*sourceStepBound n B
      change ticks ≤ j.val*sourceStepBound n B at hticks
      rw [Nat.add_mul,one_mul]
      omega
    · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hr,Option.bind_some]
      exact hnext

private theorem source_run_of_steps {n : ℕ} (f : Store) (i₀ : Reg n)
    (B : ℕ)
    (hstep : ∀ (k : Fin 14) (v : Local),
      ∃ ticks w,ticks ≤ sourceStepBound n B ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks
          ⟨some (.main (stagePC (sourceCheckpointStage k.castSucc))),v,
            sourceCheckpoint f i₀ k.castSucc⟩=
        some ⟨some (.main (stagePC (sourceCheckpointStage k.succ))),w,
            sourceCheckpoint f i₀ k.succ⟩)
    (v : Local) :
    ∃ ticks w,ticks ≤ 100000000*(n+B+2)^3 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC .sourceStart)),v,f⟩=
      some ⟨some (.main (stagePC .finish)),w,sourceStore f i₀⟩ := by
  obtain ⟨ticks,w,hticks,hr⟩ := source_checkpoints_run f i₀ B hstep v 14
  have hbound : 14*sourceStepBound n B ≤ 100000000*(n+B+2)^3 := by
    let N := n+B+2
    have hN : 2 ≤ N := by omega
    have hc : 14*10000000 ≤ 100000000*N := by omega
    change 14*(10000000*N^2) ≤ 100000000*N^3
    calc
      _=(14*10000000)*N^2 := by ring
      _ ≤ (100000000*N)*N^2 := Nat.mul_le_mul_right (N^2) hc
      _=100000000*N^3 := by ring
  refine ⟨ticks,w,hticks.trans hbound,?_⟩
  simpa only [sourceCheckpointStage,sourceCheckpoint_final] using hr

/-- The complete fixed source subprogram, including both real basis scans,
the full upward/downward AND ladders, and every paid branch and cleanup.
The initial work bound is discharged by the preceding actual word execution. -/
theorem source_execution (n : ℕ) (i₀ : Reg n) (B : ℕ) (f : Store) (v : Local)
    (hn : f (.meta 0)=n.bits) (hbasis : f (.meta 3)=NativeWord.basisBits i₀)
    (hf : ScratchClean f) (hwidth : SourceWorkBound f B) :
    ∃ ticks w,ticks ≤ 100000000*(n+B+2)^3 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program ticks ⟨some (.main (stagePC .sourceStart)),v,f⟩=
      some ⟨some (.main (stagePC .finish)),w,sourceStore f i₀⟩ :=
  source_run_of_steps f i₀ B
    (fun k u => source_checkpoint_step f i₀ B hn hbasis hf hwidth k u) v

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeWordBuilder
