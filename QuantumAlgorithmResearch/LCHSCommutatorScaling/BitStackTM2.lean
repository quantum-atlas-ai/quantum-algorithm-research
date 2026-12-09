import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTM2Model
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackAssembly
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Literal finite instruction lowering and the actual first stopped TM2 run.
All clock bounds refer to the shared compiler's actual sweep counters. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTM2
open Turing

open scoped BigOperators

theorem program_nodes {states stackCount : ℕ}
    (P : Fin states → BitStackInstruction states stackCount) (entry : Fin states)
    (label : Label states) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes (program P entry label)≤1 := by
  cases label with
  | none => change 0≤1; decide
  | some pc => cases hi : P pc <;> simp [program,lowerInstruction,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes,hi]

theorem real_step {states stackCount : ℕ}
    (P : Fin states → BitStackInstruction states stackCount) (entry : Fin states)
    (x : BitStackConfig states stackCount) (v : Local) (hx : P x.pc≠.halt) :
    ∃ w : Local,
      TM2.step (program P entry) (real x v)=some (real (bitStackStep P x) w) := by
  cases hi : P x.pc with
  | halt => exact (hx hi).elim
  | push i b next =>
    exact ⟨v,by simp [TM2.step,TM2.stepAux,program,lowerInstruction,real,bitStackStep,hi]⟩
  | pop i empty zero one =>
    cases ht : x.tapes i with
    | nil =>
      have hu : Function.update x.tapes i []=x.tapes := by
        rw [←ht]
        exact Function.update_eq_self i x.tapes
      exact ⟨none,by
        simp [TM2.step,TM2.stepAux,program,lowerInstruction,real,bitStackStep,hi,ht,hu]⟩
    | cons b bs =>
      refine ⟨some b,?_⟩
      cases b <;>
        simp [TM2.step,TM2.stepAux,program,lowerInstruction,real,bitStackStep,hi,ht]

theorem real_halt {states stackCount : ℕ}
    (P : Fin states → BitStackInstruction states stackCount) (entry : Fin states)
    (x : BitStackConfig states stackCount) (v : Local) (hx : P x.pc=.halt) :
    TM2.step (program P entry) (real x v)=some (stopped x v) := by
  simp [TM2.step,TM2.stepAux,program,lowerInstruction,real,stopped,hx]

theorem stopped_step {states stackCount : ℕ}
    (P : Fin states → BitStackInstruction states stackCount) (entry : Fin states)
    (x : BitStackConfig states stackCount) (v : Local) :
    TM2.step (program P entry) (stopped x v)=none := rfl

theorem boot_step {states stackCount : ℕ}
    (P : Fin states → BitStackInstruction states stackCount) (entry : Fin states)
    (tapes : Fin stackCount → List Bool) :
    TM2.step (program P entry) (boot (⟨entry,tapes⟩ : BitStackConfig states stackCount))=
      some (real (⟨entry,tapes⟩ : BitStackConfig states stackCount) none) := rfl

theorem instruction_execution : InstructionSpecification := by
  intro states stackCount P entry
  exact ⟨program_nodes P entry,real_step P entry,real_halt P entry,
    stopped_step P entry,boot_step P entry⟩

/-- Simulation stops before the first source halt; padded source halts are
never identified with live TM2 transitions. -/
theorem live_execution {states stackCount : ℕ}
    (P : Fin states → BitStackInstruction states stackCount) (entry : Fin states)
    (x : BitStackConfig states stackCount) (v : Local) (n : ℕ)
    (hn : ∀ i<n,P (bitStackRun P i x).pc≠.halt) :
    ∃ w : Local, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (program P entry) n (real x v)=
      some (real (bitStackRun P n x) w) := by
  induction n with
  | zero => exact ⟨v,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (fun i hi => hn i (by omega))
    obtain ⟨z,hz⟩ := real_step P entry (bitStackRun P n x) w (hn n (by omega))
    refine ⟨z,?_⟩
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add _ n 1,hw,Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,hz,
      BitStackAssembly.run_succ']

theorem height_le_stored {states stackCount : ℕ} (x : BitStackConfig states stackCount) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight x.tapes≤bitStackStoredBits x := by
  unfold Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight bitStackStoredBits
  apply Finset.sup_le
  intro i _
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (x.tapes j).length) (Finset.mem_univ i)

/-- The finite generic height induction, including the stopped endpoint. -/
theorem max_height_of_prefix {states stackCount : ℕ}
    (M : Label states → Statement states stackCount) (n : ℕ)
    (first : Config states stackCount) (height : ℕ)
    (h : ∀ u,u≤n → ∀ c,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M u first=some c →
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight c.stk≤height) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M n first≤height := by
  induction n generalizing first with
  | zero => exact h 0 (by omega) first rfl
  | succ n ih =>
    have hf := h 0 (by omega) first rfl
    cases hs : TM2.step M first with
    | none => simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight,hs] using hf
    | some next =>
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight,hs]
      refine max_le hf (ih next ?_)
      intro u hu c hc
      apply h (u+1) (by omega) c
      simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hc

/-- A source dispatch plus its one real stack edit pays both sweeps. -/
theorem one_clock_of_height {states stackCount : ℕ}
    (M : Label states → Statement states stackCount)
    (hnodes : ∀ label,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes (M label)≤1)
    (c : Config states stackCount) (height : ℕ) (hc : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight c.stk≤height) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M 1 c≤2*height+5 := by
  rcases c with ⟨label,v,tapes⟩
  cases label with
  | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step]
  | some label =>
    have ht : ∀ k,(tapes k).length≤height := by
      intro k
      have hh : (tapes k).length≤Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight tapes :=
        Finset.le_sup (f:=fun k => (tapes k).length) (Finset.mem_univ k)
      exact hh.trans hc
    have hb := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock_bound (M label) v tapes height ht
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hnodes label))
      (show height+Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes (M label)+1≤height+2 from by
        have hh := hnodes label; omega)
    have hb' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock (M label) v tapes≤2*(height+2) := by
      exact hb.trans (by simpa only [Nat.mul_one] using hm)
    simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,TM2.step,Nat.add_zero]
    omega

theorem max_clock_of_prefix {states stackCount : ℕ}
    (M : Label states → Statement states stackCount) (n : ℕ)
    (first : Config states stackCount) (bound : ℕ)
    (h : ∀ u,u<n → ∀ c,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M u first=some c →
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M 1 c≤bound) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M n first≤bound := by
  induction n generalizing first with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases hs : TM2.step M first with
    | none => simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock,hs]; exact Nat.zero_le _
    | some next =>
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock,hs]
      refine max_le (h 0 (by omega) first rfl) (ih next ?_)
      intro u hu c hc
      apply h (u+1) (by omega) c
      simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,hs,Option.bind_some] using hc

theorem total_clock_le_max {states stackCount : ℕ}
    (M : Label states → Statement states stackCount) (n : ℕ)
    (first : Config states stackCount) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M n first≤n*Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M n first := by
  induction n generalizing first with
  | zero => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock]
  | succ n ih =>
    cases hs : TM2.step M first with
    | none => simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock,hs]
    | some next =>
      rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock_step M n first next hs]
      simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock,hs]
      have ht := (ih next).trans (Nat.mul_le_mul_left n (Nat.le_max_right
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M 1 first) (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M n next)))
      have hl := Nat.le_max_left (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M 1 first)
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M n next)
      nlinarith

theorem first_source_halt {states stackCount : ℕ}
    (P : Fin states → BitStackInstruction states stackCount)
    (x : BitStackConfig states stackCount) (fuel : ℕ)
    (hhalt : P (bitStackRun P fuel x).pc=.halt) :
    ∃ j≤fuel,bitStackRun P j x=bitStackRun P fuel x ∧
      (∀ i<j,P (bitStackRun P i x).pc≠.halt) := by
  classical
  have hex : ∃ i,P (bitStackRun P i x).pc=.halt := ⟨fuel,hhalt⟩
  let j := Nat.find hex
  have hj : P (bitStackRun P j x).pc=.halt := Nat.find_spec hex
  have hjle : j≤fuel := Nat.find_min' hex hhalt
  refine ⟨j,hjle,?_,?_⟩
  · symm
    calc
      bitStackRun P fuel x=bitStackRun P (fuel-j) (bitStackRun P j x) := by
        rw [←BitStackAssembly.run_add]
        congr 1
        omega
      _=bitStackRun P j x := BitStackAssembly.run_halt P _ hj _
  · intro i hi
    exact Nat.find_min hex hi

theorem boot_live_execution {states stackCount : ℕ}
    (P : Fin states → BitStackInstruction states stackCount) (entry : Fin states)
    (tapes : Fin stackCount → List Bool) (n : ℕ)
    (hn : ∀ i<n,P (bitStackRun P i (⟨entry,tapes⟩ : BitStackConfig states stackCount)).pc≠.halt) :
    ∃ w : Local,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun (program P entry) (n+1)
        (boot (⟨entry,tapes⟩ : BitStackConfig states stackCount))=
      some (real (bitStackRun P n (⟨entry,tapes⟩ : BitStackConfig states stackCount)) w) := by
  obtain ⟨w,hw⟩ := live_execution P entry ⟨entry,tapes⟩ none n hn
  refine ⟨w,?_⟩
  rw [show n+1=1+n from by omega,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,
    boot_step,Option.bind_some]
  exact hw

theorem first_stop_execution : FirstStopSpecification := by
  intro states stackCount P entry tapes fuel height
  dsimp only
  intro hhalt hheight
  let x : BitStackConfig states stackCount := ⟨entry,tapes⟩
  let M := program P entry
  change P (bitStackRun P fuel x).pc=.halt at hhalt
  change (∀ i≤fuel,bitStackStoredBits (bitStackRun P i x)≤height) at hheight
  obtain ⟨j,hjle,hjcfg,hfirst⟩ := first_source_halt P x fuel hhalt
  have hprefix (i : ℕ) (hi : i≤j) :
      ∃ w : Local,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M (i+1) (boot x)=some (real (bitStackRun P i x) w) := by
    exact boot_live_execution P entry tapes i (fun k hk => hfirst k (by omega))
  obtain ⟨v,hjrun⟩ := hprefix j le_rfl
  rw [hjcfg] at hjrun
  have hlast := real_halt P entry (bitStackRun P fuel x) v hhalt
  have hstopped := stopped_step P entry (bitStackRun P fuel x) v
  have hrun : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M (j+2) (boot x)=
      some (stopped (bitStackRun P fuel x) v) := by
    rw [show j+2=(j+1)+1 from by omega,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hjrun,
      Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
    exact hlast
  have hproper : ∀ i<j+2,∃ c : Config states stackCount,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M i (boot x)=some c ∧ c.l≠none := by
    intro i hi
    by_cases hz : i=0
    · subst i
      exact ⟨boot x,rfl,by simp [boot]⟩
    · obtain ⟨w,hw⟩ := hprefix (i-1) (by omega)
      have he : i-1+1=i := by omega
      rw [he] at hw
      exact ⟨real (bitStackRun P (i-1) x) w,hw,by simp [real]⟩
  have hnext : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M (j+3) (boot x)=none := by
    rw [show j+3=(j+2)+1 from by omega,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add,hrun,
      Option.bind_some,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one]
    exact hstopped
  have hextra : ∀ extra,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M (j+3+extra) (boot x)=none := by
    intro extra
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_add M (j+3) extra,hnext,Option.bind_none]
  have hpheight : ∀ u,u≤j+2 → ∀ c : Config states stackCount,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M u (boot x)=some c → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackHeight c.stk≤height := by
    intro u hu c hc
    by_cases hend : u=j+2
    · subst u
      have he : stopped (bitStackRun P fuel x) v=c := Option.some.inj (hrun.symm.trans hc)
      subst c
      exact (height_le_stored (bitStackRun P fuel x)).trans (hheight fuel le_rfl)
    · by_cases hz : u=0
      · subst u
        have he : boot x=c := Option.some.inj hc
        subst c
        exact (height_le_stored x).trans (hheight 0 (by omega))
      · obtain ⟨w,hw⟩ := hprefix (u-1) (by omega)
        have hi : u-1+1=u := by omega
        rw [hi] at hw
        have he : real (bitStackRun P (u-1) x) w=c := Option.some.inj (hw.symm.trans hc)
        subst c
        exact (height_le_stored (bitStackRun P (u-1) x)).trans (hheight (u-1) (by omega))
  have hmaxheight := max_height_of_prefix M (j+2) (boot x) height hpheight
  have hmaxclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M (j+2) (boot x)≤2*height+5 := by
    apply max_clock_of_prefix M (j+2) (boot x) (2*height+5)
    intro u hu c hc
    exact one_clock_of_height M (program_nodes P entry) c height
      (hpheight u (by omega) c hc)
  have hclock : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M (j+2) (boot x)≤(j+2)*(2*height+5) :=
    (total_clock_le_max M (j+2) (boot x)).trans (Nat.mul_le_mul_left (j+2) hmaxclock)
  exact ⟨j,v,hjle,hjcfg,hfirst,hrun,hstopped,hproper,hextra,hclock,hmaxclock,hmaxheight⟩

theorem bit_stack_tm2_execution : AdapterSpecification :=
  ⟨instruction_execution,first_stop_execution⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTM2
