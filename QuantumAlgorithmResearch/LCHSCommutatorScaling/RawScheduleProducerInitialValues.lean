import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerInitialization
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleDAGExecution
set_option backward.isDefEq.respectTransparency false
/-! The parsed original values satisfy the concrete DAG's initial invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

theorem input_denominator_encoding (p : PosNum) :
    false::posNumLSBBits p=signedEncoding (p : ℤ) := by
  have hp : ¬(p : ℤ)<0 := not_lt_of_ge (le_of_lt (PosNum.cast_pos p))
  have hn : (p : ℤ).natAbs=(p : ℕ) := by
    rw [←PosNum.to_nat_to_int p]
    rfl
  simp only [rawScheduleSignedEncoding,hp,decide_false,hn,raw_schedule_posnum_encoding]

theorem init_constant_at (A Ω T E Z : BinaryRationalInput) (i : Fin 7) :
    initFrame A Ω T E Z (reg (151+i.val)) =
      signedEncoding (![0,1,2,4,8,16,1024] i) := by
  rw [initFrame,init_fractions_off _ _ (Or.inr (by
    rw [register_val _ (by have hi := i.isLt; omega)]
    omega))]
  exact loaded_constants_at _ i

theorem init_aux_empty (A Ω T E Z : BinaryRationalInput) (r : Register)
    (hlo : 138≤r.val) (hhi : r.val<151) : initFrame A Ω T E Z r=[] :=
  init_frame_empty A Ω T E Z r (Or.inr (Or.inl ⟨by omega,hhi⟩))

theorem init_first_ten (A Ω T E Z : BinaryRationalInput) (i : Fin 10) :
    StoresPair (initFrame A Ω T E Z) (fraction ⟨i.val,by have hi := i.isLt; omega⟩)
      ((schedulePayloads A Ω T E Z).fractions ⟨i.val,by have hi := i.isLt; omega⟩) := by
  fin_cases i
  · constructor
    · exact (init_frame_first_twenty A Ω T E Z (0 : Fin 20)).trans
        (raw_schedule_znum_encoding A.numerator)
    · exact (init_frame_first_twenty A Ω T E Z (1 : Fin 20)).trans
        (input_denominator_encoding A.denominator)
  · constructor
    · exact (init_frame_first_twenty A Ω T E Z (2 : Fin 20)).trans
        (raw_schedule_znum_encoding Ω.numerator)
    · exact (init_frame_first_twenty A Ω T E Z (3 : Fin 20)).trans
        (input_denominator_encoding Ω.denominator)
  · constructor
    · exact (init_frame_first_twenty A Ω T E Z (4 : Fin 20)).trans
        (raw_schedule_znum_encoding T.numerator)
    · exact (init_frame_first_twenty A Ω T E Z (5 : Fin 20)).trans
        (input_denominator_encoding T.denominator)
  · constructor
    · exact (init_frame_first_twenty A Ω T E Z (6 : Fin 20)).trans
        (raw_schedule_znum_encoding E.numerator)
    · exact (init_frame_first_twenty A Ω T E Z (7 : Fin 20)).trans
        (input_denominator_encoding E.denominator)
  · constructor
    · exact (init_frame_first_twenty A Ω T E Z (8 : Fin 20)).trans
        (raw_schedule_znum_encoding Z.numerator)
    · exact (init_frame_first_twenty A Ω T E Z (9 : Fin 20)).trans
        (input_denominator_encoding Z.denominator)
  · constructor
    · exact init_frame_first_twenty A Ω T E Z (10 : Fin 20)
    · exact init_frame_first_twenty A Ω T E Z (11 : Fin 20)
  · constructor
    · exact init_frame_first_twenty A Ω T E Z (12 : Fin 20)
    · exact init_frame_first_twenty A Ω T E Z (13 : Fin 20)
  · constructor
    · exact init_frame_first_twenty A Ω T E Z (14 : Fin 20)
    · exact init_frame_first_twenty A Ω T E Z (15 : Fin 20)
  · constructor
    · exact init_frame_first_twenty A Ω T E Z (16 : Fin 20)
    · exact init_frame_first_twenty A Ω T E Z (17 : Fin 20)
  · constructor
    · exact init_frame_first_twenty A Ω T E Z (18 : Fin 20)
    · exact init_frame_first_twenty A Ω T E Z (19 : Fin 20)

theorem init_dag_invariant (A Ω T E Z : BinaryRationalInput) :
    DAGInvariant (initFrame A Ω T E Z) (schedulePayloads A Ω T E Z) 10 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases hi : i.val<10
    · simp only [hi,if_pos]
      exact init_first_ten A Ω T E Z ⟨i.val,hi⟩
    · simp only [hi]
      constructor
      · apply init_frame_empty A Ω T E Z
        right; left
        rw [fraction_num_val]
        have hib := i.isLt
        constructor <;> omega
      · apply init_frame_empty A Ω T E Z
        right; left
        rw [fraction_den_val]
        have hib := i.isLt
        constructor <;> omega
  · intro r hr
    exact init_frame_empty A Ω T E Z r (Or.inr (Or.inr hr))
  · exact init_constant_at A Ω T E Z (0 : Fin 7)

def setupInputFrame (A Ω T E Z : BinaryRationalInput) : TapeFrame :=
  Function.update (fun _ => []) (reg 184) (inputStream A Ω T E Z).reverse

def setupCommands : Command := .seq (reverseMove (reg 184) (reg 185))
  (.seq parseTen (.seq loadConstants initFractions))

def setupCost (A Ω T E Z : BinaryRationalInput) : ℕ :=
  2*(inputStream A Ω T E Z).length+2+
    (parseFieldsCost (structuralInputs A Ω T E Z)+
      (74+initFractionsCost (loadedInputFrame A Ω T E Z)))

theorem setup_executes (A Ω T E Z : BinaryRationalInput) :
    Executes setupCommands (setupInputFrame A Ω T E Z) (initFrame A Ω T E Z)
      (setupCost A Ω T E Z) :=
  Executes.seq (reverse_input_executes A Ω T E Z)
    (Executes.seq (parse_ten_executes A Ω T E Z)
      (Executes.seq (load_input_constants_executes A Ω T E Z)
        (init_input_fractions_executes A Ω T E Z)))

theorem setup_seqs_executes (A Ω T E Z : BinaryRationalInput) :
    Executes (seqs [reverseMove (reg 184) (reg 185),parseTen,loadConstants,initFractions])
      (setupInputFrame A Ω T E Z) (initFrame A Ω T E Z) (setupCost A Ω T E Z+1) := by
  have he := Executes.seq (reverse_input_executes A Ω T E Z)
    (Executes.seq (parse_ten_executes A Ω T E Z)
      (Executes.seq (load_input_constants_executes A Ω T E Z)
        (Executes.seq (init_input_fractions_executes A Ω T E Z)
          (Executes.skip _))))
  simpa only [seqs,List.foldr_cons,List.foldr_nil,setupInputFrame,setupCost,
    Nat.add_assoc] using he

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
