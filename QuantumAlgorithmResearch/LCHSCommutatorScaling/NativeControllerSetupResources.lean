import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSetupTransport
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialInitialization
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerWidth
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerRetryResources
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialReentry
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet

/-! Original-input setup and short retry frames. Every bound below concerns
actual persistent tapes or actual setup fees. Native peak storage is never
substituted for a terminal byte length before a quadratic scan or drain.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.SetupResources
open Turing

open scoped Classical BigOperators

attribute [local irreducible] computedRawSchedule RawScheduleProducer.schedulePayloads
  NativeWord.expectedOps NativeWord.expectedOutput

theorem bits_length_le_value (v : ℕ) : v.bits.length ≤ v := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le v

theorem original_field_length_le (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) (i : Fin 5) :
    (originalFields A Ω T E Z n p q i₀ i).length ≤
      (NativeWord.combinedInput A Ω T E Z n p q i₀ rounds).length := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.entry_length
    [rawScheduleInputStream A Ω T E Z,n.bits,NativeWord.pauliBits p,
      NativeWord.pauliBits q,NativeWord.basisBits i₀,rounds.bits] i.val
  fin_cases i <;> simpa [originalFields,NativeWord.combinedInput,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.stream] using h

theorem fields_stream_le_combined (A Ω T E Z : BinaryRationalInput) (n : ℕ)
    (p q : Fin n → Fin 4) (i₀ : Reg n) (rounds : ℕ) :
    (fieldsStream (originalFields A Ω T E Z n p q i₀)).length ≤
      (NativeWord.combinedInput A Ω T E Z n p q i₀ rounds).length := by
  simp [fieldsStream,originalFields,NativeWord.combinedInput,List.ofFn_succ]

/-- The actual window is a precision INDEX bounded by the already proved
all-node width theorem. No condition number or numerical output is supplied. -/
theorem window_value_width_bound :
    ∃ K : ℕ,0 < K ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      (computedRawSchedule A Ω T E Z).value.windowBits ≤
        K*RetryResources.scalarWidth A Ω T E Z := by
  obtain ⟨K,hK,hWidths⟩ := RawScheduleProducer.schedule_payloads_widths
  refine ⟨K,hK,?_⟩
  intro A Ω T E Z
  have h := (hWidths A Ω T E Z).2 (4 : Fin 6)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hw⟩ :=
    RawScheduleProducer.schedule_payloads_output_fields A Ω T E Z
  rw [←RawScheduleProducer.schedule_payloads_output A Ω T E Z,hw]
  simpa only [RetryResources.scalarWidth,RawScheduleProducer.schedule_payloads_output] using h

theorem window_linear :
    ∃ K : ℕ,0 < K ∧ ∀ (A Ω T E Z : BinaryRationalInput) (n : ℕ)
      (p q : Fin n → Fin 4) (i₀ : Reg n) (w : ℕ),
      (computedRawSchedule A Ω T E Z).value.windowBits ≤
        K*TrialResources.maximalBudget A Ω T E Z n p q i₀ w := by
  obtain ⟨K,hK,hW⟩ := window_value_width_bound
  refine ⟨K,hK,?_⟩
  intro A Ω T E Z n p q i₀ w
  exact (hW A Ω T E Z).trans (Nat.mul_le_mul_left K
    (RetryResources.width_le_maximal_budget A Ω T E Z n p q i₀ w))

theorem setup_frame_lengths (fields : Fin 5 → Bits) (w cap n bound : ℕ)
    (hf : ∀ i,(fields i).length ≤ bound)
    (hd : n.bits.length ≤ bound) (hq : (2*n+3).bits.length ≤ bound)
    (hw : w.bits.length ≤ bound) (hc : cap.bits.length ≤ bound) :
    ∀ b,(setupFrame fields w cap n b).length ≤ bound := by
  intro b
  cases b <;> simp only [setupFrame,numericBase,originalsOnly,List.length_reverse,List.length_nil]
  all_goals first | exact hf _ | exact hd | exact hq | exact hw | exact hc | exact Nat.zero_le _

theorem after_mask_coin_lengths (S : Store) (n w bound : ℕ)
    (hS : ∀ b,(S b).length ≤ bound) (hm : S .maskScan = [])
    (hn : (2+n).bits.length ≤ bound) (hw : w.bits.length ≤ bound) :
    ∀ b,((Function.update (TrialReentry.afterMask S n) .coinCount w.bits) b).length ≤ bound := by
  have hclear : Function.update S .maskScan [] = S := by
    rw [←hm]
    exact Function.update_eq_self _ _
  have hmask : TrialReentry.afterMask S n = Function.update S (.operand 0) (2+n).bits := by
    simp only [TrialReentry.afterMask,Mask.finalStore,hclear]
  rw [hmask]
  exact TrialResources.update_lengths_le _ .coinCount w.bits bound
    (TrialResources.update_lengths_le S (.operand 0) (2+n).bits bound hS hn) hw

/-- One coefficient works for the first setup, every retry with the ORIGINAL
cap, and the actual post-mask sampler entrance. Remaining may decrease but
the stored cap and source metadata never change. This is an original-input
bound; all width premises of the generic frame lemmas are discharged here. -/
theorem original_short_frames :
    ∃ K : ℕ,0 < K ∧ ∀ (A Ω T E Z : BinaryRationalInput) (n : ℕ)
      (p q : Fin n → Fin 4) (i₀ : Reg n) (left : ℕ),
      left ≤ (computedRawSchedule A Ω T E Z).value.retryFuel →
    let r := (computedRawSchedule A Ω T E Z).value
    let fields := originalFields A Ω T E Z n p q i₀
    let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ r.windowBits
    (∀ b,(setupFrame fields r.windowBits r.retryFuel n b).length ≤ K*H) ∧
    (∀ b,(TrialReentry.retryFrame fields r.windowBits r.retryFuel left n b).length ≤ K*H) ∧
    (∀ b,((Function.update
      (TrialReentry.afterMask (TrialReentry.retryFrame fields r.windowBits r.retryFuel left n) n)
        .coinCount r.windowBits.bits) b).length ≤ K*H) := by
  obtain ⟨Kw,_hKw,hWindow⟩ := window_linear
  obtain ⟨Kc,_hKc,hCap⟩ := RetryResources.retry_cap_linear
  refine ⟨Kw+Kc+6,by omega,?_⟩
  intro A Ω T E Z n p q i₀ left hleft
  dsimp only
  let r := (computedRawSchedule A Ω T E Z).value
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ r.windowBits
  let K := Kw+Kc+6
  have hBounds := TrialResources.sampled_bounds A Ω T E Z n p q i₀ r.windowBits 0
    (pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hH : 1 ≤ H := hBounds.1
  have hn : n ≤ H := hBounds.2.2.2
  have hfields : ∀ i,(originalFields A Ω T E Z n p q i₀ i).length ≤ K*H := by
    intro i
    have h := (original_field_length_le A Ω T E Z n p q i₀ 0 i).trans hBounds.2.2.1
    have hK : 1 ≤ K := by dsimp only [K];omega
    exact h.trans (by nlinarith only [hK])
  have hw : r.windowBits.bits.length ≤ K*H := by
    have h := (bits_length_le_value r.windowBits).trans (hWindow A Ω T E Z n p q i₀ r.windowBits)
    exact h.trans (Nat.mul_le_mul_right H (by dsimp only [K];omega))
  have hc : r.retryFuel.bits.length ≤ K*H := by
    have h := hCap A Ω T E Z n p q i₀ r.windowBits
    have hl := bits_length_le_value r.retryFuel
    have hK : Kc ≤ K := by dsimp only [K];omega
    nlinarith only [h,hl,Nat.mul_le_mul_right H hK]
  have hd : n.bits.length ≤ K*H := by
    have h := (bits_length_le_value n).trans hn
    have hK : 1 ≤ K := by dsimp only [K];omega
    exact h.trans (by nlinarith only [hK])
  have hq : (2*n+3).bits.length ≤ K*H := by
    have hb := bits_length_le_value (2*n+3)
    have hK : 5 ≤ K := by dsimp only [K];omega
    nlinarith only [hb,hn,hH,Nat.mul_le_mul_right H hK]
  have hs := setup_frame_lengths (originalFields A Ω T E Z n p q i₀)
    r.windowBits r.retryFuel n (K*H) hfields hd hq hw hc
  have hleftBits : left.bits.length ≤ K*H := by
    have h := hCap A Ω T E Z n p q i₀ r.windowBits
    have hl := bits_length_le_value left
    have hK : Kc ≤ K := by dsimp only [K];omega
    nlinarith only [h,hl,hleft,Nat.mul_le_mul_right H hK]
  have hr : ∀ b,(TrialReentry.retryFrame (originalFields A Ω T E Z n p q i₀)
      r.windowBits r.retryFuel left n b).length ≤ K*H :=
    TrialResources.update_lengths_le _ .remaining left.bits (K*H) hs hleftBits
  have hm : TrialReentry.retryFrame (originalFields A Ω T E Z n p q i₀)
      r.windowBits r.retryFuel left n .maskScan = [] := rfl
  have haddr : (2+n).bits.length ≤ K*H := by
    have hb := bits_length_le_value (2+n)
    have hK : 3 ≤ K := by dsimp only [K];omega
    nlinarith only [hb,hn,hH,Nat.mul_le_mul_right H hK]
  exact ⟨hs,hr,after_mask_coin_lengths _ n r.windowBits (K*H) hr hm haddr hw⟩

private theorem frame_list_length_le (xs : List Bits) (bound : ℕ)
    (hx : ∀ x ∈ xs,x.length ≤ bound) :
    (xs.flatMap rawScheduleFrame).length ≤ xs.length*(2*bound+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := hx x (List.mem_cons_self ..)
    have ht := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons,List.length_append,raw_schedule_frame_length,List.length_cons]
    nlinarith only [hh,ht]

/-- This uses the original 22 copied signed payloads and their ACTUAL final
width theorem. It does not use a runtime step bound as an output-size proxy. -/
theorem raw_output_linear :
    ∃ K : ℕ,0 < K ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0 < A.value → A.value < Ω.value →
      (rawScheduleOutputStream (computedRawSchedule A Ω T E Z).value).length ≤
        K*RetryResources.scalarWidth A Ω T E Z := by
  obtain ⟨K,_hK,hWidth⟩ := RawScheduleProducer.final_stage_uniform_tape_lengths
  refine ⟨44*(K+1)+22,by omega,?_⟩
  intro A Ω T E Z ha haw
  let W := RetryResources.scalarWidth A Ω T E Z
  let r := (computedRawSchedule A Ω T E Z).value
  have hW : 1 ≤ W := by dsimp only [W,RetryResources.scalarWidth];omega
  obtain ⟨f,nd,_hnd,_hChain,hStage⟩ :=
    RawScheduleProducer.complete_dag_execution A Ω T E Z ha haw
  have hf : ∀ port,(f port).length ≤ K*W := by
    simpa only [W,RetryResources.scalarWidth,RawScheduleProducer.schedule_payloads_output] using
      hWidth A Ω T E Z f hStage
  have hSigned (i : Fin 22) :
      (rawScheduleSignedEncoding (r.integers.getD i.val 0)).length ≤ (K+1)*W := by
    have h := RawScheduleProducer.copy22_frame_lengths_le f (K*W) hf
      (RawScheduleProducer.reg i.val)
    rw [RawScheduleProducer.final_stage_output_at A Ω T E Z f hStage i] at h
    rw [RawScheduleProducer.schedule_payloads_output A Ω T E Z] at h
    exact h.trans (by nlinarith only [hW])
  have hAll : ∀ z ∈ r.integers,(rawScheduleSignedEncoding z).length ≤ (K+1)*W := by
    intro z hz
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
    let j : Fin 22 := ⟨i.val,by simpa only [raw_schedule_integer_count] using i.isLt⟩
    have h := hSigned j
    change (rawScheduleSignedEncoding (r.integers.getD i.val 0)).length ≤ (K+1)*W at h
    rw [List.getD_eq_get r.integers 0 i,hi] at h
    exact h
  have hstream := frame_list_length_le (r.integers.map rawScheduleSignedEncoding)
    ((K+1)*W) (by
      intro xs hxs
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hxs
      exact hAll z hz)
  simp only [List.length_map,raw_schedule_integer_count] at hstream
  change (rawScheduleOutputStream r).length ≤ (44*(K+1)+22)*W
  exact hstream.trans (by nlinarith only [hW])

/-- Scalar output and setup input are both linearly bounded by the original
maximal native budget. Only true terminal bytes, not a callee peak, enter the
subsequent reader/copy fees. -/
theorem setup_io_linear :
    ∃ K : ℕ,0 < K ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0 < A.value → A.value < Ω.value →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n) (w : ℕ),
      (fieldsStream (originalFields A Ω T E Z n p q i₀)).length ≤
        TrialResources.maximalBudget A Ω T E Z n p q i₀ w ∧
      (rawScheduleOutputStream (computedRawSchedule A Ω T E Z).value).length ≤
        K*TrialResources.maximalBudget A Ω T E Z n p q i₀ w := by
  obtain ⟨K,hK,hOutput⟩ := raw_output_linear
  refine ⟨K,hK,?_⟩
  intro A Ω T E Z ha haw n p q i₀ w
  have hBounds := TrialResources.sampled_bounds A Ω T E Z n p q i₀ w 0
    (pow_pos (by decide : 0 < (2 : ℕ)) _)
  exact ⟨(fields_stream_le_combined A Ω T E Z n p q i₀ 0).trans hBounds.2.2.1,
    (hOutput A Ω T E Z ha haw).trans (Nat.mul_le_mul_left K
      (RetryResources.width_le_maximal_budget A Ω T E Z n p q i₀ w))⟩

private theorem transfer_quadratic (x H : ℕ) (hH : 1 ≤ H) (hx : x ≤ H) :
    x*(2*x+5)+3 ≤ 10*H^2 := by
  have hm := Nat.mul_le_mul hx (show 2*x+5 ≤ 2*H+5 by omega)
  nlinarith only [hm,hH]

private theorem copy_quadratic (x H : ℕ) (hH : 1 ≤ H) (hx : x ≤ H) :
    (5*x+4)*(12*x+9) ≤ 189*H^2 := by
  have ha : 5*x+4 ≤ 9*H := by omega
  have hb : 12*x+9 ≤ 21*H := by omega
  have hm := Nat.mul_le_mul ha hb
  nlinarith only [hm]

private theorem field_parse_cubic (x y H : ℕ) (hH : 1 ≤ H)
    (hx : x ≤ H) (hy : y ≤ H) :
    5000*(x+1)*(1+y)^2 ≤ 40000*H^3 := by
  have ha : x+1 ≤ 2*H := by omega
  have hb : 1+y ≤ 2*H := by omega
  calc
    _ ≤ 5000*(2*H)*(2*H)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 5000 ha) (Nat.pow_le_pow_left hb 2)
    _ = _ := by ring

theorem parsing_cost_cubic (fields : Fin 5 → Bits) (H : ℕ)
    (hH : 1 ≤ H) (hF : (fieldsStream fields).length ≤ H) :
    setupParsingCost fields ≤ 200010*H^3 := by
  have hfield (i : Fin 5) : (fields i).length ≤ H := by
    have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.entry_length [fields 0,fields 1,fields 2,fields 3,fields 4] i.val
    have h' : (fields i).length ≤ (fieldsStream fields).length := by
      fin_cases i <;> simpa [fieldsStream,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.TableGet.stream,List.ofFn_succ] using h
    exact h'.trans hF
  have hreader (i : Fin 5) :
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields i)++
        parsedOriginals fields (i.val+1) .reader).length ≤ H := by
    have h' : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (fields i)++
        parsedOriginals fields (i.val+1) .reader).length ≤ (fieldsStream fields).length := by
      fin_cases i <;> simp [fieldsStream,parsedOriginals,List.ofFn_succ] <;> omega
    exact h'.trans hF
  have hp (i : Fin 5) : parseOriginalCost fields i ≤ 40000*H^3 :=
    field_parse_cubic _ _ H hH (hfield i) (hreader i)
  have ht := transfer_quadratic (fieldsStream fields).length H hH hF
  have h23 : H^2 ≤ H^3 := pow_le_pow_right' hH (by decide : 2 ≤ 3)
  have ht' : (fieldsStream fields).length*(2*(fieldsStream fields).length+5)+3 ≤
      10*H^3 := ht.trans (Nat.mul_le_mul_left 10 h23)
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  unfold setupParsingCost
  omega

private theorem raw_field_quadratic (xs rest : Bits) :
    rawFieldCost xs rest ≤ 189*(1+(rawScheduleFrame xs++rest).length)^2 := by
  let L := (rawScheduleFrame xs++rest).length
  have hx : xs.length ≤ L := by
    dsimp only [L]
    rw [List.length_append,raw_schedule_frame_length]
    omega
  have ha : 5*xs.length+4 ≤ 9*(1+L) := by omega
  have hb : 2*(L+(5*xs.length+2))+5 ≤ 21*(1+L) := by omega
  have hm := Nat.mul_le_mul ha hb
  change (5*xs.length+4)*(2*(L+(5*xs.length+2))+5) ≤ 189*(1+L)^2
  nlinarith only [hm]

private theorem raw_read_drain_quadratic (xs rest : Bits) :
    (rawFieldCost xs rest+1)+(xs.length^2+3*xs.length+3) ≤
      200*(1+(rawScheduleFrame xs++rest).length)^2 := by
  let U := 1+(rawScheduleFrame xs++rest).length
  have hU : 1 ≤ U := by dsimp only [U];omega
  have hx : xs.length ≤ U := by
    dsimp only [U]
    rw [List.length_append,raw_schedule_frame_length]
    omega
  have hfield := raw_field_quadratic xs rest
  change rawFieldCost xs rest ≤ 189*U^2 at hfield
  have hs := Nat.pow_le_pow_left hx 2
  have h1 : 1 ≤ U^2 := Nat.one_le_pow 2 U hU
  have h2 : U ≤ U^2 := by nlinarith only [hU]
  have h3 := Nat.mul_le_mul_left 3 (hx.trans h2)
  change (rawFieldCost xs rest+1)+(xs.length^2+3*xs.length+3) ≤ 200*U^2
  omega

theorem raw_skip_quadratic (xs : List Bits) (tail : Bits) :
    rawSkipCost xs tail ≤ 200*xs.length*(1+(xs.flatMap rawScheduleFrame++tail).length)^2 := by
  induction xs with
  | nil => simp [rawSkipCost]
  | cons x xs ih =>
    let rest := xs.flatMap rawScheduleFrame++tail
    have hstep := raw_read_drain_quadratic x rest
    have hl : 1+rest.length ≤ 1+(rawScheduleFrame x++rest).length := by
      simp only [List.length_append]
      omega
    have hrest : rawSkipCost xs tail ≤
        200*xs.length*(1+(rawScheduleFrame x++rest).length)^2 :=
      ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2))
    simp only [rawSkipCost,List.flatMap_cons,List.length_cons,List.append_assoc]
    change (rawFieldCost x rest+1+(x.length^2+3*x.length+3))+rawSkipCost xs tail ≤
      200*(xs.length+1)*(1+(rawScheduleFrame x++rest).length)^2
    nlinarith only [hstep,hrest]

theorem raw_tail_quadratic (w cap : ℕ) :
    rawTailCost w cap ≤ 500*(1+(rawTail w cap).length)^2 := by
  let U := 1+(rawTail w cap).length
  have hU : 1 ≤ U := by dsimp only [U];omega
  have h1 := raw_field_quadratic (false::w.bits) (rawScheduleFrame (false::cap.bits))
  change rawFieldCost (false::w.bits) (rawScheduleFrame (false::cap.bits)) ≤ 189*U^2 at h1
  have h2 := raw_field_quadratic (false::cap.bits) []
  have hlen : 1+(rawScheduleFrame (false::cap.bits)++[]).length ≤ U := by
    simp only [U,rawTail,List.length_append,List.length_nil]
    omega
  have h2' : rawFieldCost (false::cap.bits) [] ≤ 189*U^2 :=
    h2.trans (Nat.mul_le_mul_left 189 (Nat.pow_le_pow_left hlen 2))
  have hlength : 2*w.bits.length+2*cap.bits.length+6 = (rawTail w cap).length := by
    simp only [rawTail,List.length_append,raw_schedule_frame_length,List.length_cons]
    omega
  have hlin : 2*w.bits.length+2*cap.bits.length+10 ≤ 5*U^2 := by
    have hs : U ≤ U^2 := by nlinarith only [hU]
    have h5 := Nat.mul_le_mul_left 5 hs
    dsimp only [U] at h5 ⊢
    omega
  unfold rawTailCost
  change _ ≤ 500*U^2
  omega

/-- Twenty paid field reads/drains, the last two paid reads, and their real
signed-natural header removal all fit a quadratic function of the complete
22-field stream. The list cardinality is fixed, not input-dependent control. -/
theorem raw_extraction_quadratic (r : RawGeneratedSchedule) :
    rawExtractionCost r ≤ 4500*(1+(rawScheduleOutputStream r).length)^2 := by
  let xs := (r.integers.take 20).map rawScheduleSignedEncoding
  let tail := rawTail r.windowBits r.retryFuel
  have hskip := raw_skip_quadratic xs tail
  have htail := raw_tail_quadratic r.windowBits r.retryFuel
  have hcount : xs.length = 20 := by
    simp only [xs,List.length_map,setup_integer_prefix_length]
  have hs : xs.flatMap rawScheduleFrame++tail = rawScheduleOutputStream r :=
    (setup_output_stream_split r).symm
  have hl : 1+tail.length ≤ 1+(rawScheduleOutputStream r).length := by
    rw [←hs,List.length_append]
    omega
  have ht : rawTailCost r.windowBits r.retryFuel ≤
      500*(1+(rawScheduleOutputStream r).length)^2 :=
    htail.trans (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left hl 2))
  rw [hcount,hs] at hskip
  change rawSkipCost xs tail+rawTailCost r.windowBits r.retryFuel ≤ _
  omega

private theorem metadata_quadratic (n cap : ℕ) :
    setupMetadataCost n cap ≤ 1000*(n+cap.bits.length+3)^2 := by
  let J := n+cap.bits.length+3
  have hJ : 1 ≤ J := by dsimp only [J];omega
  have hn := bits_length_le_value n
  have hn1 := bits_length_le_value (2*n+1)
  have hn2 := bits_length_le_value (2*n+2)
  have hnj : n.bits.length ≤ J := by dsimp only [J];omega
  have hcj : cap.bits.length ≤ J := by dsimp only [J];omega
  have hemit : n.bits.length*(5*n.bits.length+12)+7 ≤ 24*J^2 := by
    have hmul := Nat.mul_le_mul hnj (show 5*n.bits.length+12 ≤ 17*J by omega)
    nlinarith only [hmul,hJ]
  have hcopy := copy_quadratic n.bits.length J hJ hnj
  have hcap := copy_quadratic cap.bits.length J hJ hcj
  have hshift : 2*n.bits.length+4 ≤ 6*J^2 := by nlinarith only [hnj,hJ]
  have hinc0 : 50*(1+(false::n.bits).length)^2 ≤ 50*J^2 := by
    apply Nat.mul_le_mul_left 50
    apply Nat.pow_le_pow_left
    simp only [List.length_cons]
    dsimp only [J]
    omega
  have hinc1 : 50*(1+(2*n+1).bits.length)^2 ≤ 200*J^2 := by
    have h : 1+(2*n+1).bits.length ≤ 2*J := by dsimp only [J];omega
    have hp := Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left h 2)
    nlinarith only [hp]
  have hinc2 : 50*(1+(2*n+2).bits.length)^2 ≤ 200*J^2 := by
    have h : 1+(2*n+2).bits.length ≤ 2*J := by dsimp only [J];omega
    have hp := Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left h 2)
    nlinarith only [hp]
  unfold setupMetadataCost
  change _ ≤ 1000*J^2
  omega

theorem metadata_uniform (n cap H K : ℕ) (hH : 1 ≤ H)
    (hn : n ≤ H) (hc : cap.bits.length ≤ K*H) :
    setupMetadataCost n cap ≤ 1000*(K+4)^2*H^2 := by
  have h : n+cap.bits.length+3 ≤ (K+4)*H := by nlinarith only [hH,hn,hc]
  exact (metadata_quadratic n cap).trans (by
    simpa only [mul_pow,Nat.mul_assoc] using
      Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left h 2))

private theorem scalar_sixth_square (W H : ℕ) (hW : 1 ≤ W) (h5 : W^5 ≤ H) :
    W^6 ≤ H^2 := by
  calc
    W^6 ≤ W^10 := pow_le_pow_right' hW (by decide : 6 ≤ 10)
    _ = (W^5)^2 := by ring
    _ ≤ H^2 := Nat.pow_le_pow_left h5 2

/-- The complete original-input setup fee is cubic in the same maximal
native budget later used by all trials. It includes the five framed fields,
the real scalar-input copy, G105's W^6 TM2 source clock, scalar-output transfer,
all 22 paid field reads with their drains/header drops, and metadata setup.
The theorem consumes no decoded table, external width or runtime certificate. -/
theorem setup_cost_uniform (C : ℕ) :
    ∃ K : ℕ,0 < K ∧ ∀ (A Ω T E Z : BinaryRationalInput),
      0 < A.value → A.value < Ω.value →
    ∀ (n : ℕ) (p q : Fin n → Fin 4) (i₀ : Reg n),
      setupBudget C A Ω T E Z n p q i₀ ≤
        K*(TrialResources.maximalBudget A Ω T E Z n p q i₀
          (computedRawSchedule A Ω T E Z).value.windowBits)^3 := by
  obtain ⟨Ko,_hKo,hIO⟩ := setup_io_linear
  obtain ⟨Kc,_hKc,hCap⟩ := RetryResources.retry_cap_linear
  refine ⟨200011+189+C+4510*(Ko+1)^2+1000*(Kc+4)^2,by omega,?_⟩
  intro A Ω T E Z ha haw n p q i₀
  let r := (computedRawSchedule A Ω T E Z).value
  let fields := originalFields A Ω T E Z n p q i₀
  let H := TrialResources.maximalBudget A Ω T E Z n p q i₀ r.windowBits
  let W := RetryResources.scalarWidth A Ω T E Z
  let output := rawScheduleOutputStream r
  have hBounds := TrialResources.sampled_bounds A Ω T E Z n p q i₀ r.windowBits 0
    (pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hH : 1 ≤ H := hBounds.1
  have hn : n ≤ H := hBounds.2.2.2
  have h23 : H^2 ≤ H^3 := pow_le_pow_right' hH (by decide : 2 ≤ 3)
  obtain ⟨hInput,hOutput⟩ := hIO A Ω T E Z ha haw n p q i₀ r.windowBits
  have hInput' : (fieldsStream fields).length ≤ H := hInput
  have hOutput' : output.length ≤ Ko*H := hOutput
  have hParse : setupParsingCost fields ≤ 200010*H^3 := parsing_cost_cubic fields H hH hInput'
  have hf0 : (fields 0).length ≤ H :=
    (original_field_length_le A Ω T E Z n p q i₀ 0 0).trans hBounds.2.2.1
  have hCopy : (5*(fields 0).length+4)*(12*(fields 0).length+9) ≤ 189*H^3 :=
    (copy_quadratic _ H hH hf0).trans (Nat.mul_le_mul_left 189 h23)
  have hBase := NativeWord.original_budget_bounds A Ω T E Z n p q i₀ (2^r.windowBits-1)
  have hBudget : NativeWord.budgetParameter A Ω T E Z n p q i₀ (2^r.windowBits-1) ≤ H := by
    dsimp only [H,TrialResources.maximalBudget]
    omega
  have h5 : W^5 ≤ H := hBase.2.2.1.trans hBudget
  have hW : 1 ≤ W := by dsimp only [W,RetryResources.scalarWidth];omega
  have hScalar : C*W^6 ≤ C*H^3 := Nat.mul_le_mul_left C
    ((scalar_sixth_square W H hW h5).trans h23)
  have hScale : 1 ≤ (Ko+1)*H := by nlinarith only [hH]
  have houtScale : output.length ≤ (Ko+1)*H := by nlinarith only [hOutput']
  have hTransfer : output.length*(2*output.length+5)+3 ≤ 10*(Ko+1)^2*H^3 := by
    have h := transfer_quadratic output.length ((Ko+1)*H) hScale houtScale
    have h' : output.length*(2*output.length+5)+3 ≤ 10*(Ko+1)^2*H^2 := by
      simpa only [mul_pow,Nat.mul_assoc] using h
    exact h'.trans (Nat.mul_le_mul_left _ h23)
  have hOutOne : 1+output.length ≤ (Ko+1)*H := by nlinarith only [hH,hOutput']
  have hExtract : rawExtractionCost r ≤ 4500*(Ko+1)^2*H^3 := by
    have h := (raw_extraction_quadratic r).trans
      (Nat.mul_le_mul_left 4500 (Nat.pow_le_pow_left hOutOne 2))
    have h' : rawExtractionCost r ≤ 4500*(Ko+1)^2*H^2 := by
      simpa only [mul_pow,Nat.mul_assoc] using h
    exact h'.trans (Nat.mul_le_mul_left _ h23)
  have hCap' := hCap A Ω T E Z n p q i₀ r.windowBits
  change r.retryFuel+1 ≤ Kc*H at hCap'
  have hc : r.retryFuel.bits.length ≤ Kc*H := by
    have h := bits_length_le_value r.retryFuel
    omega
  have hMeta : setupMetadataCost n r.retryFuel ≤ 1000*(Kc+4)^2*H^3 :=
    (metadata_uniform n r.retryFuel H Kc hH hn hc).trans
      (Nat.mul_le_mul_left _ h23)
  change (((((setupParsingCost fields+(5*(fields 0).length+4)*(12*(fields 0).length+9))+
    C*W^6)+output.length*(2*output.length+5)+3)+rawExtractionCost r)+
    setupMetadataCost n r.retryFuel) ≤
      (200011+189+C+4510*(Ko+1)^2+1000*(Kc+4)^2)*H^3
  nlinarith only [hParse,hCopy,hScalar,hTransfer,hExtract,hMeta]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.SetupResources
