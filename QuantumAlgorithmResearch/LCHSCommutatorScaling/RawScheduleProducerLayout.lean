import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleMacroExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleRepresentation
set_option backward.isDefEq.respectTransparency false
/-! Actual structural parsing, persistent-register layout and output serialization. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

theorem register_val (n : ℕ) (hn : n < 190) : (reg n).val = n :=
  Nat.mod_eq_of_lt hn

theorem register_ne {m n : ℕ} (hm : m < 190) (hn : n < 190) (h : m ≠ n) :
    reg m ≠ reg n := by
  intro he
  have hv := congrArg Fin.val he
  rw [register_val _ hm,register_val _ hn] at hv
  exact h hv

def parseFieldsCommand (start : ℕ) : List (List Bool) → Command
  | [] => .skip
  | _ :: xs => .seq (parseField (reg (22+start))) (parseFieldsCommand (start+1) xs)

def parsedFieldsFrame (f : TapeFrame) (start : ℕ) : List (List Bool) → TapeFrame
  | [] => f
  | xs :: rest => parsedFieldsFrame
      (Function.update (Function.update f (reg 185) (rest.flatMap rawScheduleFrame))
        (reg (22+start)) xs) (start+1) rest

def parseFieldsCost : List (List Bool) → ℕ
  | [] => 1
  | xs :: rest => 5*xs.length+3+parseFieldsCost rest

theorem parse_fields_executes (xs : List (List Bool)) (start : ℕ) (f : TapeFrame)
    (hbound : start+xs.length ≤ 10)
    (hs : f (reg 185) = xs.flatMap rawScheduleFrame) (ht : f (reg 189) = [])
    (hd : ∀ j, j < xs.length → f (reg (22+start+j)) = []) :
    Executes (parseFieldsCommand start xs) f (parsedFieldsFrame f start xs)
      (parseFieldsCost xs) := by
  induction xs generalizing start f with
  | nil => exact Executes.skip f
  | cons x xs ih =>
    simp only [List.length_cons] at hbound
    have hd185 : reg (22+start) ≠ reg 185 := register_ne (by omega) (by decide) (by omega)
    have hd189 : reg (22+start) ≠ reg 189 := register_ne (by omega) (by decide) (by omega)
    have hs' : f (reg 185) = rawScheduleFrame x ++ xs.flatMap rawScheduleFrame := by
      simpa only [List.flatMap_cons] using hs
    have he := parser_executes f (reg (22+start)) x (xs.flatMap rawScheduleFrame)
      hd185 hd189 hs' ht (by simpa using hd 0 (by simp))
    let g := Function.update (Function.update f (reg 185) (xs.flatMap rawScheduleFrame))
      (reg (22+start)) x
    have hgs : g (reg 185) = xs.flatMap rawScheduleFrame := by
      simp only [g,Function.update_of_ne (Ne.symm hd185),Function.update_self]
    have hgt : g (reg 189) = [] := by
      simpa only [g,Function.update_of_ne (Ne.symm hd189),
        Function.update_of_ne (by decide : reg 189 ≠ reg 185)] using ht
    have hgd : ∀ j, j < xs.length → g (reg (22+(start+1)+j)) = [] := by
      intro j hj
      have hn₁ : reg (22+(start+1)+j) ≠ reg (22+start) :=
        register_ne (by omega) (by omega) (by omega)
      have hn₂ : reg (22+(start+1)+j) ≠ reg 185 :=
        register_ne (by omega) (by decide) (by omega)
      rw [show g (reg (22+(start+1)+j)) = f (reg (22+(start+1)+j)) from
        by simp only [g,Function.update_of_ne hn₁,Function.update_of_ne hn₂]]
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        hd (j+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hj)
    exact Executes.seq he (ih (start+1) g (by omega) hgs hgt hgd)

theorem parse_fields_cost (xs : List (List Bool)) :
    parseFieldsCost xs = 5*(xs.map List.length).sum+3*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [parseFieldsCost,List.map_cons,List.sum_cons,List.length_cons,ih]; omega

theorem parse_fields_command (xs : List (List Bool)) (start : ℕ) :
    parseFieldsCommand start xs =
      seqs ((List.range' start xs.length).map (fun i => parseField (reg (22+i)))) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.range'_succ,List.map_cons,seqs,List.foldr_cons,
      parseFieldsCommand,ih]

def parsedInputFrame (A Ω T E Z : BinaryRationalInput) : TapeFrame :=
  parsedFieldsFrame (Function.update (fun _ => []) (reg 185) (inputStream A Ω T E Z))
    0 (structuralInputs A Ω T E Z)

theorem parse_ten_executes (A Ω T E Z : BinaryRationalInput) :
    Executes parseTen
      (Function.update (fun _ => []) (reg 185) (inputStream A Ω T E Z))
      (parsedInputFrame A Ω T E Z) (parseFieldsCost (structuralInputs A Ω T E Z)) := by
  have hlen : (structuralInputs A Ω T E Z).length = 10 := by
    simp only [structuralInputs,List.length_ofFn]
  have he := parse_fields_executes (structuralInputs A Ω T E Z) 0
    (Function.update (fun _ => []) (reg 185) (inputStream A Ω T E Z))
    (by omega) (by rfl) (by simp only [Function.update_of_ne (by decide : reg 189 ≠ reg 185)])
    (by
      intro j hj
      have hne : reg (22+0+j) ≠ reg 185 := register_ne (by omega) (by decide) (by omega)
      simp only [Function.update_of_ne hne])
  rw [parse_fields_command,hlen] at he
  simpa only [List.range_eq_range',parseTen,parsedInputFrame] using he

theorem parsed_fields_off (xs : List (List Bool)) (start : ℕ) (f : TapeFrame)
    (r : Register) (hs : r ≠ reg 185)
    (hd : ∀ j, j < xs.length → r ≠ reg (22+start+j)) :
    parsedFieldsFrame f start xs r = f r := by
  induction xs generalizing start f with
  | nil => rfl
  | cons x xs ih =>
    rw [parsedFieldsFrame,ih]
    · simp only [Function.update_of_ne (by simpa using hd 0 (by simp)),
        Function.update_of_ne hs]
    · intro j hj
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        hd (j+1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hj)

theorem parsed_fields_at (xs : List (List Bool)) (start : ℕ) (f : TapeFrame)
    (hbound : start+xs.length ≤ 10) (j : Fin xs.length) :
    parsedFieldsFrame f start xs (reg (22+start+j.val)) = xs[j.val] := by
  induction xs generalizing start f with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    by_cases hj : j.val = 0
    · have hs : reg (22+start) ≠ reg 185 := register_ne (by simp at hbound; omega) (by decide) (by omega)
      change parsedFieldsFrame _ (start+1) xs (reg (22+start+j.val)) = _
      simp only [hj,Nat.add_zero,List.getElem_cons_zero]
      rw [parsed_fields_off xs (start+1) _ _ hs]
      · exact Function.update_self _ _ _
      · intro k hk
        exact register_ne (by simp at hbound; omega) (by simp at hbound; omega) (by omega)
    · have hji : j.val-1 < xs.length := by have hv := j.isLt; simp at hv; omega
      have h := ih (start+1)
        (Function.update (Function.update f (reg 185) (xs.flatMap rawScheduleFrame))
          (reg (22+start)) x) (by simp at hbound; omega) ⟨j.val-1,hji⟩
      have hi : 22+(start+1)+(j.val-1) = 22+start+j.val := by omega
      rw [hi] at h
      simpa only [parsedFieldsFrame,List.getElem_cons,dif_neg hj] using h

theorem parsed_fields_stream (xs : List (List Bool)) (start : ℕ) (f : TapeFrame)
    (hbound : start+xs.length ≤ 10)
    (hs : f (reg 185) = xs.flatMap rawScheduleFrame) :
    parsedFieldsFrame f start xs (reg 185) = [] := by
  induction xs generalizing start f with
  | nil => exact hs
  | cons x xs ih =>
    apply ih (start+1) _ (by simp at hbound; omega)
    have hn : reg 185 ≠ reg (22+start) := register_ne (by decide)
      (by simp at hbound; omega) (by omega)
    simp only [Function.update_of_ne hn,Function.update_self]

theorem parsed_input_at (A Ω T E Z : BinaryRationalInput) (i : Fin 10) :
    parsedInputFrame A Ω T E Z (reg (22+i.val)) = rawScheduleStructuralInputs A Ω T E Z i := by
  have h := parsed_fields_at (structuralInputs A Ω T E Z) 0
    (Function.update (fun _ => []) (reg 185) (inputStream A Ω T E Z))
    (by simp [structuralInputs]) ⟨i.val,by simpa only [structuralInputs,List.length_ofFn] using i.isLt⟩
  simpa only [parsedInputFrame,Nat.add_zero,structuralInputs,List.getElem_ofFn] using h

theorem parsed_input_outside (A Ω T E Z : BinaryRationalInput) (r : Register)
    (hr : r.val < 22 ∨ 32 ≤ r.val) : parsedInputFrame A Ω T E Z r = [] := by
  by_cases hs : r = reg 185
  · subst r
    exact parsed_fields_stream _ 0 _ (by simp [structuralInputs]) rfl
  · rw [parsedInputFrame,parsed_fields_off _ 0 _ r hs]
    · simp only [Function.update_of_ne hs]
    · intro j hj
      have hjb : j < 10 := by simpa only [structuralInputs,List.length_ofFn] using hj
      intro he
      have hv := congrArg Fin.val he
      rw [register_val _ (by omega)] at hv
      rcases hr with hr | hr <;> omega

theorem reverse_input_executes (A Ω T E Z : BinaryRationalInput) :
    Executes (reverseMove (reg 184) (reg 185))
      (Function.update (fun _ => []) (reg 184) (inputStream A Ω T E Z).reverse)
      (Function.update (fun _ => []) (reg 185) (inputStream A Ω T E Z))
      (2*(inputStream A Ω T E Z).length+2) := by
  have he := reverse_executes
    (Function.update (fun _ => []) (reg 184) (inputStream A Ω T E Z).reverse)
    (reg 184) (reg 185) (by decide)
  simpa only [Function.update_self,Function.update_of_ne (by decide : reg 185 ≠ reg 184),
    List.reverse_reverse,List.append_nil,List.length_reverse,Function.update_idem,
    Function.update_eq_self] using he

theorem layout_signed_view_executes (f : TapeFrame) (src dst : Register)
    (hsd : src ≠ dst) (hs188 : src ≠ reg 188) (hd188 : dst ≠ reg 188)
    (hd : f dst = []) (hf : f (reg 188) = []) :
    Executes (signedView src dst) f (Function.update f dst (false :: f src))
      (5*(f src).length+6) := by
  have hc := copy_executes f src dst hsd hs188 hd188 hd hf
  have hp := push_executes (Function.update f dst (f src)) dst false
  have he := Executes.seq hc (Executes.seq hp (Executes.skip _))
  simpa only [signedView,seqs,List.foldr_cons,List.foldr_nil,Function.update_self,
    Function.update_idem] using he

def copyPairFrame (f : TapeFrame) (sn sd dn dd : Register) (tag : Bool) : TapeFrame :=
  Function.update (Function.update f dn (f sn)) dd (if tag then false :: f sd else f sd)

def copyPairCost (f : TapeFrame) (sn sd : Register) (tag : Bool) : ℕ :=
  5*(f sn).length+5*(f sd).length+(if tag then 10 else 7)

theorem copy_pair_executes (f : TapeFrame) (sn sd dn dd : Register) (tag : Bool)
    (hsn : sn ≠ dn) (hsd : sd ≠ dd) (hsdn : sd ≠ dn) (hdd : dd ≠ dn)
    (hsn188 : sn ≠ reg 188) (hsd188 : sd ≠ reg 188)
    (hdn188 : dn ≠ reg 188) (hdd188 : dd ≠ reg 188)
    (hdn : f dn = []) (hdd0 : f dd = []) (hf : f (reg 188) = []) :
    Executes (seqs [copy sn dn,if tag then signedView sd dd else copy sd dd]) f
      (copyPairFrame f sn sd dn dd tag) (copyPairCost f sn sd tag) := by
  have hn := copy_executes f sn dn hsn hsn188 hdn188 hdn hf
  let g := Function.update f dn (f sn)
  have hgd : g dd = [] := by simpa only [g,Function.update_of_ne hdd] using hdd0
  have hgf : g (reg 188) = [] := by
    simpa only [g,Function.update_of_ne (Ne.symm hdn188)] using hf
  have hgs : g sd = f sd := Function.update_of_ne hsdn _ _
  cases tag with
  | false =>
    have hd := copy_executes g sd dd hsd hsd188 hdd188 hgd hgf
    rw [hgs] at hd
    have he := Executes.seq hn (Executes.seq hd (Executes.skip _))
    convert he using 1 <;> simp [copyPairCost,copyPairFrame,g,seqs] <;> omega
  | true =>
    have hd := layout_signed_view_executes g sd dd hsd hsd188 hdd188 hgd hgf
    rw [hgs] at hd
    have he := Executes.seq hn (Executes.seq hd (Executes.skip _))
    convert he using 1 <;> simp [copyPairCost,copyPairFrame,g,seqs] <;> omega

def serializedFieldsFrame (f : TapeFrame) : List Register → TapeFrame
  | [] => f
  | src :: rest => serializedFieldsFrame
      (Function.update (Function.update f src []) (reg 185)
        ((rawScheduleFrame (f src)).reverse ++ f (reg 185))) rest

def serializationCost (f : TapeFrame) : List Register → ℕ
  | [] => 1
  | src :: rest => 3*(f src).length+3+serializationCost
      (Function.update (Function.update f src []) (reg 185)
        ((rawScheduleFrame (f src)).reverse ++ f (reg 185))) rest

theorem serialize_fields_executes (rs : List Register) (f : TapeFrame)
    (hr : ∀ r ∈ rs, r ≠ reg 185) :
    Executes (seqs (rs.map serializeField)) f (serializedFieldsFrame f rs)
      (serializationCost f rs) := by
  induction rs generalizing f with
  | nil => exact Executes.skip f
  | cons r rs ih =>
    exact Executes.seq (serializer_executes f r (hr r (by simp)))
      (ih _ (fun s hs => hr s (by simp [hs])))

def cleanupRegisters : List Register := (List.range 158).map (fun i => reg (32+i))

theorem cleanup_executes (f : TapeFrame) :
    Executes clearWorkKeepInputs f (cleared f cleanupRegisters)
      (clearingCost f cleanupRegisters) := by
  simpa only [clearWorkKeepInputs,cleanupRegisters,List.map_map,Function.comp_def] using
    clear_many_executes f cleanupRegisters

theorem cleanup_registers_mem (r : Register) : r ∈ cleanupRegisters ↔ 32 ≤ r.val := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    have hib := List.mem_range.mp hi
    have hv := congrArg Fin.val he
    rw [register_val _ (by omega)] at hv
    omega
  · intro h
    apply List.mem_map.mpr
    refine ⟨r.val-32,List.mem_range.mpr (by have hr := r.isLt; omega),?_⟩
    apply Fin.ext
    rw [register_val _ (by have hr := r.isLt; omega)]
    omega

theorem cleanup_frame (f : TapeFrame) (r : Register) :
    cleared f cleanupRegisters r = if r.val < 32 then f r else [] := by
  simp only [cleared_apply,cleanup_registers_mem]
  by_cases hr : r.val < 32
  · simp only [if_neg (by omega : ¬ 32 ≤ r.val),if_pos hr]
  · simp only [if_pos (by omega : 32 ≤ r.val),if_neg hr]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
