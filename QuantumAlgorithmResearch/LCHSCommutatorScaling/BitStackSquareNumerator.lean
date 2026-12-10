import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSquareNumeratorModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMultiplication
set_option backward.isDefEq.respectTransparency false
/-! Physical formation of both complex-square numerators, using the frozen
COPY, signed MUL and signed ADD/SUB programs and paid fragment exits. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped Classical BigOperators

private def squareCfg (pc : Fin 843) (x y a b l r u xx yy xy : List Bool) :
    BitStackConfig 843 16 :=
  ⟨pc, ![x,y,a,b,l,r,u,xx,yy,xy,[],[],[],[],[],[]]⟩

private def squareTape (z : ℤ) : List Bool := decide (z<0)::z.natAbs.bits

private theorem square_decode (z : ℤ) :
    binarySignedTapeValue (squareTape z) = z := by
  by_cases hz : z < 0
  · simp [squareTape,binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [squareTape,binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]

private theorem square_spec_c0 :
    FragmentSpec binaryCopyProgram binarySquareNumeratorProgram
      (squareNumeratorPC 0 (by decide)) squareCopyXL (fun _ => paidJump 9) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_c1 :
    FragmentSpec binaryCopyProgram binarySquareNumeratorProgram
      (squareNumeratorPC 9 (by decide)) squareCopyXR (fun _ => paidJump 18) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_m0 :
    FragmentSpec binarySignedMulProgram binarySquareNumeratorProgram
      (squareNumeratorPC 18 (by decide)) squareMulXX (fun _ => paidJump 207) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_c2 :
    FragmentSpec binaryCopyProgram binarySquareNumeratorProgram
      (squareNumeratorPC 207 (by decide)) squareCopyYL (fun _ => paidJump 216) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_c3 :
    FragmentSpec binaryCopyProgram binarySquareNumeratorProgram
      (squareNumeratorPC 216 (by decide)) squareCopyYR (fun _ => paidJump 225) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_m1 :
    FragmentSpec binarySignedMulProgram binarySquareNumeratorProgram
      (squareNumeratorPC 225 (by decide)) squareMulYY (fun _ => paidJump 415) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_sub :
    FragmentSpec binarySignedArithmeticProgram binarySquareNumeratorProgram
      (squareNumeratorPC 414 (by decide)) squareSubPorts (fun _ => paidJump 520) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_c4 :
    FragmentSpec binaryCopyProgram binarySquareNumeratorProgram
      (squareNumeratorPC 520 (by decide)) squareCopyXL (fun _ => paidJump 529) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_c5 :
    FragmentSpec binaryCopyProgram binarySquareNumeratorProgram
      (squareNumeratorPC 529 (by decide)) squareCopyYR (fun _ => paidJump 538) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_m2 :
    FragmentSpec binarySignedMulProgram binarySquareNumeratorProgram
      (squareNumeratorPC 538 (by decide)) squareMulXY (fun _ => paidJump 727) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_c6 :
    FragmentSpec binaryCopyProgram binarySquareNumeratorProgram
      (squareNumeratorPC 727 (by decide)) squareCopyProduct (fun _ => paidJump 736) := by
  intro i; fin_cases i <;> rfl

private theorem square_spec_add :
    FragmentSpec binarySignedArithmeticProgram binarySquareNumeratorProgram
      (squareNumeratorPC 736 (by decide)) squareAddPorts (fun _ => paidJump 842) := by
  intro i; fin_cases i <;> rfl

private theorem square_frame_squareCopyXL (v : Fin 3 → List Bool) (f : Fin 15 → List Bool) :
    framedTapes squareCopyXL v f =
      ![v 0,f 1,f 2,f 3,v 1,f 5,v 2,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareCopyXL v f 0
    | exact framed_at squareCopyXL v f 1
    | exact framed_at squareCopyXL v f 2
    | (apply framed_off; decide)

private theorem square_frame_squareCopyXR (v : Fin 3 → List Bool) (f : Fin 15 → List Bool) :
    framedTapes squareCopyXR v f =
      ![v 0,f 1,f 2,f 3,f 4,v 1,v 2,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareCopyXR v f 0
    | exact framed_at squareCopyXR v f 1
    | exact framed_at squareCopyXR v f 2
    | (apply framed_off; decide)

private theorem square_frame_squareCopyYL (v : Fin 3 → List Bool) (f : Fin 15 → List Bool) :
    framedTapes squareCopyYL v f =
      ![f 0,v 0,f 2,f 3,v 1,f 5,v 2,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareCopyYL v f 0
    | exact framed_at squareCopyYL v f 1
    | exact framed_at squareCopyYL v f 2
    | (apply framed_off; decide)

private theorem square_frame_squareCopyYR (v : Fin 3 → List Bool) (f : Fin 15 → List Bool) :
    framedTapes squareCopyYR v f =
      ![f 0,v 0,f 2,f 3,f 4,v 1,v 2,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareCopyYR v f 0
    | exact framed_at squareCopyYR v f 1
    | exact framed_at squareCopyYR v f 2
    | (apply framed_off; decide)

private theorem square_frame_squareCopyProduct (v : Fin 3 → List Bool) (f : Fin 15 → List Bool) :
    framedTapes squareCopyProduct v f =
      ![f 0,f 1,f 2,f 3,v 1,f 5,v 2,f 7,f 8,v 0,f 10,f 11,f 12,f 13,f 14] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareCopyProduct v f 0
    | exact framed_at squareCopyProduct v f 1
    | exact framed_at squareCopyProduct v f 2
    | (apply framed_off; decide)

private theorem square_frame_squareMulXX (v : Fin 9 → List Bool) (f : Fin 15 → List Bool) :
    framedTapes squareMulXX v f =
      ![f 0,f 1,f 2,f 3,v 0,v 1,v 2,v 3,f 8,f 9,v 4,v 5,v 6,v 7,v 8] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareMulXX v f 0
    | exact framed_at squareMulXX v f 1
    | exact framed_at squareMulXX v f 2
    | exact framed_at squareMulXX v f 3
    | exact framed_at squareMulXX v f 4
    | exact framed_at squareMulXX v f 5
    | exact framed_at squareMulXX v f 6
    | exact framed_at squareMulXX v f 7
    | exact framed_at squareMulXX v f 8
    | (apply framed_off; decide)

private theorem square_frame_squareMulYY (v : Fin 9 → List Bool) (f : Fin 15 → List Bool) :
    framedTapes squareMulYY v f =
      ![f 0,f 1,f 2,f 3,v 0,v 1,v 2,f 7,v 3,f 9,v 4,v 5,v 6,v 7,v 8] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareMulYY v f 0
    | exact framed_at squareMulYY v f 1
    | exact framed_at squareMulYY v f 2
    | exact framed_at squareMulYY v f 3
    | exact framed_at squareMulYY v f 4
    | exact framed_at squareMulYY v f 5
    | exact framed_at squareMulYY v f 6
    | exact framed_at squareMulYY v f 7
    | exact framed_at squareMulYY v f 8
    | (apply framed_off; decide)

private theorem square_frame_squareMulXY (v : Fin 9 → List Bool) (f : Fin 15 → List Bool) :
    framedTapes squareMulXY v f =
      ![f 0,f 1,f 2,f 3,v 0,v 1,v 2,f 7,f 8,v 3,v 4,v 5,v 6,v 7,v 8] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareMulXY v f 0
    | exact framed_at squareMulXY v f 1
    | exact framed_at squareMulXY v f 2
    | exact framed_at squareMulXY v f 3
    | exact framed_at squareMulXY v f 4
    | exact framed_at squareMulXY v f 5
    | exact framed_at squareMulXY v f 6
    | exact framed_at squareMulXY v f 7
    | exact framed_at squareMulXY v f 8
    | (apply framed_off; decide)

private theorem square_frame_squareSubPorts (v : Fin 8 → List Bool) (f : Fin 15 → List Bool) :
    framedTapes squareSubPorts v f =
      ![f 0,f 1,v 5,f 3,v 3,v 4,v 2,v 0,v 1,f 9,v 6,f 11,f 12,f 13,v 7] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareSubPorts v f 0
    | exact framed_at squareSubPorts v f 1
    | exact framed_at squareSubPorts v f 2
    | exact framed_at squareSubPorts v f 3
    | exact framed_at squareSubPorts v f 4
    | exact framed_at squareSubPorts v f 5
    | exact framed_at squareSubPorts v f 6
    | exact framed_at squareSubPorts v f 7
    | (apply framed_off; decide)

private theorem square_frame_squareAddPorts (v : Fin 8 → List Bool) (f : Fin 15 → List Bool) :
    framedTapes squareAddPorts v f =
      ![f 0,f 1,f 2,v 5,v 1,v 3,v 2,v 4,f 8,v 0,v 6,f 11,f 12,f 13,v 7] := by
  funext i; fin_cases i
  all_goals first
    | exact framed_at squareAddPorts v f 0
    | exact framed_at squareAddPorts v f 1
    | exact framed_at squareAddPorts v f 2
    | exact framed_at squareAddPorts v f 3
    | exact framed_at squareAddPorts v f 4
    | exact framed_at squareAddPorts v f 5
    | exact framed_at squareAddPorts v f 6
    | exact framed_at squareAddPorts v f 7
    | (apply framed_off; decide)

private theorem square_snoc (a b c d e f g h i j k l m n o q : List Bool) :
    Fin.snoc (![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o] : Fin 15 → List Bool) q =
      ![a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,q] := by
  funext t; fin_cases t <;> rfl

private theorem square_call {p k : ℕ}
    (P : Fin p → BitStackInstruction p k) (pc : Fin p ↪ Fin 843)
    (port : Fin k ↪ Fin 15) (target : Fin 843)
    (hs : FragmentSpec P binarySquareNumeratorProgram pc port (fun _ => paidJump target))
    (x y : BitStackConfig p k) (frame : Fin 15 → List Bool) (budget : ℕ)
    (hf : framedTapes port x.tapes frame = frame)
    (hr : bitStackRun P budget x = y) (hy : P y.pc = .halt) :
    ∃ steps, 0 < steps ∧ steps ≤ budget+1 ∧
      bitStackRun binarySquareNumeratorProgram steps ⟨pc x.pc,Fin.snoc frame []⟩ =
        ⟨target,Fin.snoc (framedTapes port y.tapes frame) []⟩ := by
  obtain ⟨steps,hpos,hb,he⟩ := paid_fragment_jump p 843 k 15 P
    binarySquareNumeratorProgram pc port (fun _ => paidJump target) hs x frame budget
    target (by rw [hr]; exact hy) rfl
  rw [hr] at he
  unfold embedFragment at he
  rw [hf] at he
  exact ⟨steps,hpos,hb,he⟩

/-- Product width for arbitrary padded sign/magnitude inputs. -/
theorem binary_signed_product_width (nx ny : Bool) (xs ys : List Bool) :
    (binarySignedValue nx xs * binarySignedValue ny ys).natAbs.size ≤
      xs.length+ys.length := by
  have hx : (binarySignedValue nx xs).natAbs = binaryLSBValue xs := by
    cases nx <;> simp [binarySignedValue]
  have hy : (binarySignedValue ny ys).natAbs = binaryLSBValue ys := by
    cases ny <;> simp [binarySignedValue]
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul,hx,hy,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (binary_lsb_value_lt_pow_length xs)
    (binary_lsb_value_lt_pow_length ys)

private theorem square_exec_c0 (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (5*(nx::xs).length+2)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 0 (nx::xs) (ny::ys) ([]) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = squareCfg 9 (nx::xs) (ny::ys) ([]) ([]) (nx::xs) ([]) ([]) ([]) ([]) ([]) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,[],[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := square_call binaryCopyProgram
    (squareNumeratorPC 0 (by decide)) squareCopyXL 9 square_spec_c0
    (binaryCopyInput (nx::xs)) (binaryCopyOutput (nx::xs)) f (5*(nx::xs).length+2)
    (by rw [square_frame_squareCopyXL]; rfl) ((binary_stack_copy_execution (nx::xs)).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareCopyXL,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_c1 (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (5*(nx::xs).length+2)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 9 (nx::xs) (ny::ys) ([]) ([]) (nx::xs) ([]) ([]) ([]) ([]) ([])) = squareCfg 18 (nx::xs) (ny::ys) ([]) ([]) (nx::xs) (nx::xs) ([]) ([]) ([]) ([]) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,[],[],nx::xs,[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := square_call binaryCopyProgram
    (squareNumeratorPC 9 (by decide)) squareCopyXR 18 square_spec_c1
    (binaryCopyInput (nx::xs)) (binaryCopyOutput (nx::xs)) f (5*(nx::xs).length+2)
    (by rw [square_frame_squareCopyXR]; rfl) ((binary_stack_copy_execution (nx::xs)).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareCopyXR,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_m0 (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (binarySignedMulBudget xs xs)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 18 (nx::xs) (ny::ys) ([]) ([]) (nx::xs) (nx::xs) ([]) ([]) ([]) ([])) = squareCfg 207 (nx::xs) (ny::ys) ([]) ([]) ([]) ([]) ([]) (squareTape (x*x)) ([]) ([]) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,[],[],nx::xs,nx::xs,[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := square_call binarySignedMulProgram
    (squareNumeratorPC 18 (by decide)) squareMulXX 207 square_spec_m0
    (binarySignedMulInput nx nx xs xs) (binarySignedMulOutput (x*x)) f (binarySignedMulBudget xs xs)
    (by rw [square_frame_squareMulXX]; rfl) ((binary_stack_signed_multiplication_execution.1 nx nx xs xs).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareMulXX,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_c2 (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (5*(ny::ys).length+2)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 207 (nx::xs) (ny::ys) ([]) ([]) ([]) ([]) ([]) (squareTape (x*x)) ([]) ([])) = squareCfg 216 (nx::xs) (ny::ys) ([]) ([]) (ny::ys) ([]) ([]) (squareTape (x*x)) ([]) ([]) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,[],[],[],[],[],squareTape (x*x),[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := square_call binaryCopyProgram
    (squareNumeratorPC 207 (by decide)) squareCopyYL 216 square_spec_c2
    (binaryCopyInput (ny::ys)) (binaryCopyOutput (ny::ys)) f (5*(ny::ys).length+2)
    (by rw [square_frame_squareCopyYL]; rfl) ((binary_stack_copy_execution (ny::ys)).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareCopyYL,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_c3 (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (5*(ny::ys).length+2)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 216 (nx::xs) (ny::ys) ([]) ([]) (ny::ys) ([]) ([]) (squareTape (x*x)) ([]) ([])) = squareCfg 225 (nx::xs) (ny::ys) ([]) ([]) (ny::ys) (ny::ys) ([]) (squareTape (x*x)) ([]) ([]) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,[],[],ny::ys,[],[],squareTape (x*x),[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := square_call binaryCopyProgram
    (squareNumeratorPC 216 (by decide)) squareCopyYR 225 square_spec_c3
    (binaryCopyInput (ny::ys)) (binaryCopyOutput (ny::ys)) f (5*(ny::ys).length+2)
    (by rw [square_frame_squareCopyYR]; rfl) ((binary_stack_copy_execution (ny::ys)).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareCopyYR,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_m1 (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (binarySignedMulBudget ys ys)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 225 (nx::xs) (ny::ys) ([]) ([]) (ny::ys) (ny::ys) ([]) (squareTape (x*x)) ([]) ([])) = squareCfg 415 (nx::xs) (ny::ys) ([]) ([]) ([]) ([]) ([]) (squareTape (x*x)) (squareTape (y*y)) ([]) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,[],[],ny::ys,ny::ys,[],squareTape (x*x),[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := square_call binarySignedMulProgram
    (squareNumeratorPC 225 (by decide)) squareMulYY 415 square_spec_m1
    (binarySignedMulInput ny ny ys ys) (binarySignedMulOutput (y*y)) f (binarySignedMulBudget ys ys)
    (by rw [square_frame_squareMulYY]; rfl) ((binary_stack_signed_multiplication_execution.1 ny ny ys ys).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareMulYY,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_sub (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (binarySignedArithmeticBudget (x*x).natAbs.bits (y*y).natAbs.bits)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 415 (nx::xs) (ny::ys) ([]) ([]) ([]) ([]) ([]) (squareTape (x*x)) (squareTape (y*y)) ([])) = squareCfg 520 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) ([]) ([]) ([]) ([]) ([]) ([]) ([]) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,[],[],[],[],[],squareTape (x*x),squareTape (y*y),[],[],[],[],[],[]]
  have hlocal := (binary_stack_signed_arithmetic_execution true (decide (x*x<0)) (decide (y*y<0)) (x*x).natAbs.bits (y*y).natAbs.bits).1
  have hx : binarySignedValue (decide (x*x<0)) (x*x).natAbs.bits = x*x := square_decode _
  have hy : binarySignedValue (decide (y*y<0)) (y*y).natAbs.bits = y*y := square_decode _
  simp only [hx,hy,Bool.false_eq_true,if_false,Bool.true_eq_false,if_true] at hlocal
  obtain ⟨steps,hpos,hb,he⟩ := square_call binarySignedArithmeticProgram
    (squareNumeratorPC 414 (by decide)) squareSubPorts 520 square_spec_sub
    (binarySignedArithmeticInput true (decide (x*x<0)) (decide (y*y<0)) (x*x).natAbs.bits (y*y).natAbs.bits) (binarySignedArithmeticOutput (x*x-y*y)) f (binarySignedArithmeticBudget (x*x).natAbs.bits (y*y).natAbs.bits)
    (by rw [square_frame_squareSubPorts]; rfl) (hlocal) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareSubPorts,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_c4 (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (5*(nx::xs).length+2)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 520 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) ([]) ([]) ([]) ([]) ([]) ([]) ([])) = squareCfg 529 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) ([]) (nx::xs) ([]) ([]) ([]) ([]) ([]) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,squareTape (x*x-y*y),[],[],[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := square_call binaryCopyProgram
    (squareNumeratorPC 520 (by decide)) squareCopyXL 529 square_spec_c4
    (binaryCopyInput (nx::xs)) (binaryCopyOutput (nx::xs)) f (5*(nx::xs).length+2)
    (by rw [square_frame_squareCopyXL]; rfl) ((binary_stack_copy_execution (nx::xs)).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareCopyXL,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_c5 (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (5*(ny::ys).length+2)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 529 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) ([]) (nx::xs) ([]) ([]) ([]) ([]) ([])) = squareCfg 538 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) ([]) (nx::xs) (ny::ys) ([]) ([]) ([]) ([]) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,squareTape (x*x-y*y),[],nx::xs,[],[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := square_call binaryCopyProgram
    (squareNumeratorPC 529 (by decide)) squareCopyYR 538 square_spec_c5
    (binaryCopyInput (ny::ys)) (binaryCopyOutput (ny::ys)) f (5*(ny::ys).length+2)
    (by rw [square_frame_squareCopyYR]; rfl) ((binary_stack_copy_execution (ny::ys)).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareCopyYR,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_m2 (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (binarySignedMulBudget xs ys)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 538 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) ([]) (nx::xs) (ny::ys) ([]) ([]) ([]) ([])) = squareCfg 727 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) ([]) ([]) ([]) ([]) ([]) ([]) (squareTape (x*y)) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,squareTape (x*x-y*y),[],nx::xs,ny::ys,[],[],[],[],[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := square_call binarySignedMulProgram
    (squareNumeratorPC 538 (by decide)) squareMulXY 727 square_spec_m2
    (binarySignedMulInput nx ny xs ys) (binarySignedMulOutput (x*y)) f (binarySignedMulBudget xs ys)
    (by rw [square_frame_squareMulXY]; rfl) ((binary_stack_signed_multiplication_execution.1 nx ny xs ys).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareMulXY,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_c6 (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (5*(squareTape (x*y)).length+2)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 727 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) ([]) ([]) ([]) ([]) ([]) ([]) (squareTape (x*y))) = squareCfg 736 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) ([]) (squareTape (x*y)) ([]) ([]) ([]) ([]) (squareTape (x*y)) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,squareTape (x*x-y*y),[],[],[],[],[],[],squareTape (x*y),[],[],[],[],[]]
  obtain ⟨steps,hpos,hb,he⟩ := square_call binaryCopyProgram
    (squareNumeratorPC 727 (by decide)) squareCopyProduct 736 square_spec_c6
    (binaryCopyInput (squareTape (x*y))) (binaryCopyOutput (squareTape (x*y))) f (5*(squareTape (x*y)).length+2)
    (by rw [square_frame_squareCopyProduct]; rfl) ((binary_stack_copy_execution (squareTape (x*y))).1) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareCopyProduct,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]

private theorem square_exec_add (nx ny : Bool) (xs ys : List Bool) :
    let x := binarySignedValue nx xs
    let y := binarySignedValue ny ys
    ∃ steps, 0 < steps ∧ steps ≤ (binarySignedArithmeticBudget (x*y).natAbs.bits (x*y).natAbs.bits)+1 ∧
      bitStackRun binarySquareNumeratorProgram steps
        (squareCfg 736 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) ([]) (squareTape (x*y)) ([]) ([]) ([]) ([]) (squareTape (x*y))) = squareCfg 842 (nx::xs) (ny::ys) (squareTape (x*x-y*y)) (squareTape (x*y+x*y)) ([]) ([]) ([]) ([]) ([]) ([]) := by
  dsimp only
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let f : Fin 15 → List Bool := ![nx::xs,ny::ys,squareTape (x*x-y*y),[],squareTape (x*y),[],[],[],[],squareTape (x*y),[],[],[],[],[]]
  have hlocal := (binary_stack_signed_arithmetic_execution false (decide (x*y<0)) (decide (x*y<0)) (x*y).natAbs.bits (x*y).natAbs.bits).1
  have hx : binarySignedValue (decide (x*y<0)) (x*y).natAbs.bits = x*y := square_decode _
  have hy : binarySignedValue (decide (x*y<0)) (x*y).natAbs.bits = x*y := square_decode _
  simp only [hx,hy,Bool.false_eq_true,if_false,Bool.true_eq_false,if_true] at hlocal
  obtain ⟨steps,hpos,hb,he⟩ := square_call binarySignedArithmeticProgram
    (squareNumeratorPC 736 (by decide)) squareAddPorts 842 square_spec_add
    (binarySignedArithmeticInput false (decide (x*y<0)) (decide (x*y<0)) (x*y).natAbs.bits (x*y).natAbs.bits) (binarySignedArithmeticOutput (x*y+x*y)) f (binarySignedArithmeticBudget (x*y).natAbs.bits (x*y).natAbs.bits)
    (by rw [square_frame_squareAddPorts]; rfl) (hlocal) rfl
  refine ⟨steps,hpos,hb,?_⟩
  convert he using 1 <;> simp [square_frame_squareAddPorts,f,binaryCopyInput,binaryCopyOutput,
    binarySignedMulInput,binarySignedMulOutput,binarySignedArithmeticInput,
    binarySignedArithmeticOutput,squareTape,squareNumeratorPC,square_snoc,squareCfg,x,y,
    Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]


private theorem square_pad (m n : ℕ) (nx ny : Bool) (xs ys : List Bool) (a b : ℤ)
    (he : bitStackRun binarySquareNumeratorProgram n
      (binarySquareNumeratorInput nx ny xs ys) = binarySquareNumeratorOutput nx ny xs ys a b)
    (hn : n ≤ m) :
    bitStackRun binarySquareNumeratorProgram m (binarySquareNumeratorInput nx ny xs ys) =
      binarySquareNumeratorOutput nx ny xs ys a b := by
  have hm : m = (m-n)+n := by omega
  rw [hm,run_add,he]
  exact run_halt _ _ rfl _

private theorem square_exec (nx ny : Bool) (xs ys : List Bool) :
    bitStackRun binarySquareNumeratorProgram (binarySquareNumeratorBudget xs ys)
      (binarySquareNumeratorInput nx ny xs ys) =
      binarySquareNumeratorOutput nx ny xs ys
        (binarySignedValue nx xs * binarySignedValue nx xs -
          binarySignedValue ny ys * binarySignedValue ny ys)
        (binarySignedValue nx xs * binarySignedValue ny ys +
          binarySignedValue nx xs * binarySignedValue ny ys) := by
  obtain ⟨t0,_,h0,e0⟩ := square_exec_c0 nx ny xs ys
  obtain ⟨t1,_,h1,e1⟩ := square_exec_c1 nx ny xs ys
  obtain ⟨t2,_,h2,e2⟩ := square_exec_m0 nx ny xs ys
  obtain ⟨t3,_,h3,e3⟩ := square_exec_c2 nx ny xs ys
  obtain ⟨t4,_,h4,e4⟩ := square_exec_c3 nx ny xs ys
  obtain ⟨t5,_,h5,e5⟩ := square_exec_m1 nx ny xs ys
  obtain ⟨t6,_,h6,e6⟩ := square_exec_sub nx ny xs ys
  obtain ⟨t7,_,h7,e7⟩ := square_exec_c4 nx ny xs ys
  obtain ⟨t8,_,h8,e8⟩ := square_exec_c5 nx ny xs ys
  obtain ⟨t9,_,h9,e9⟩ := square_exec_m2 nx ny xs ys
  obtain ⟨t10,_,h10,e10⟩ := square_exec_c6 nx ny xs ys
  obtain ⟨t11,_,h11,e11⟩ := square_exec_add nx ny xs ys
  let x := binarySignedValue nx xs
  let y := binarySignedValue ny ys
  let m := xs.length
  let n := ys.length
  have hxx := binary_signed_product_width nx nx xs xs
  have hyy := binary_signed_product_width ny ny ys ys
  have hxy := binary_signed_product_width nx ny xs ys
  change (x*x).natAbs.size ≤ m+m at hxx
  change (y*y).natAbs.size ≤ n+n at hyy
  change (x*y).natAbs.size ≤ m+n at hxy
  dsimp only [x,y] at hxx hyy hxy
  have he : bitStackRun binarySquareNumeratorProgram (t11+(t10+(t9+(t8+(t7+(t6+(t5+(t4+(t3+(t2+(t1+(t0))))))))))))
      (binarySquareNumeratorInput nx ny xs ys) =
      binarySquareNumeratorOutput nx ny xs ys (x*x-y*y) (x*y+x*y) := by
    change bitStackRun binarySquareNumeratorProgram (t11+(t10+(t9+(t8+(t7+(t6+(t5+(t4+(t3+(t2+(t1+(t0))))))))))))
      (squareCfg 0 (nx::xs) (ny::ys) [] [] [] [] [] [] [] []) = _
    rw [run_add binarySquareNumeratorProgram t11]
    rw [run_add binarySquareNumeratorProgram t10]
    rw [run_add binarySquareNumeratorProgram t9]
    rw [run_add binarySquareNumeratorProgram t8]
    rw [run_add binarySquareNumeratorProgram t7]
    rw [run_add binarySquareNumeratorProgram t6]
    rw [run_add binarySquareNumeratorProgram t5]
    rw [run_add binarySquareNumeratorProgram t4]
    rw [run_add binarySquareNumeratorProgram t3]
    rw [run_add binarySquareNumeratorProgram t2]
    rw [run_add binarySquareNumeratorProgram t1]
    rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
    rfl
  apply square_pad _ _ _ _ _ _ _ _ he
  have copies : t0+t1+t3+t4+t7+t8+t10 ≤ 20*(m+n)+56 := by
    simp only [List.length_cons,squareTape,Nat.size_eq_bits_len] at h0 h1 h3 h4 h7 h8 h10
    omega
  have hm0 : t2 ≤ 320*(m+n+1)^2+1 := by
    unfold binarySignedMulBudget at h2
    nlinarith [sq_nonneg (n : ℤ)]
  have hm1 : t5 ≤ 320*(m+n+1)^2+1 := by
    unfold binarySignedMulBudget at h5
    nlinarith [sq_nonneg (m : ℤ)]
  have hm2 : t9 ≤ 80*(m+n+1)^2+1 := by
    exact h9
  have hsub : t6 ≤ 24*(m+n)+23 := by
    unfold binarySignedArithmeticBudget at h6
    have hmax : max (x*x).natAbs.bits.length (y*y).natAbs.bits.length ≤ 2*(m+n) := by
      simp only [Nat.size_eq_bits_len,x,y]
      exact max_le (by omega) (by omega)
    simp only [Nat.size_eq_bits_len,x,y] at h6 hmax
    omega
  have hadd : t11 ≤ 17*(m+n)+23 := by
    unfold binarySignedArithmeticBudget at h11
    simp only [Nat.size_eq_bits_len,max_self] at h11
    omega
  unfold binarySquareNumeratorBudget
  change _ ≤ 1024*(m+n+1)^2
  have hsmall : 61*(m+n)+105 ≤ 304*(m+n+1)^2 := by nlinarith
  omega

private theorem square_block_no_push {s k : ℕ}
    (P : Fin s → BitStackInstruction s k) (offset : ℕ) (h : offset+s ≤ 843)
    (ports : Fin k ↪ Fin 15) (target : Fin 843) (pc : Fin s)
    (i : Fin 16) (b : Bool) (next : Fin 843)
    (hi : squareNumeratorBlock P offset h ports target pc = .push i b next) :
    i ≠ Fin.last 15 := by
  unfold squareNumeratorBlock at hi
  cases hp : P pc with
  | halt => simp [hp,paidJump] at hi
  | pop j empty zero one => simp [hp,mapInstruction] at hi
  | push j bit dest =>
    simp only [hp,mapInstruction] at hi
    cases hi
    exact Fin.castSucc_ne_last (ports j)

private theorem square_no_push_fresh : NoPushFresh binarySquareNumeratorProgram := by
  intro pc i b next hi
  rw [binarySquareNumeratorProgram] at hi
  by_cases h0 : pc.val < 9
  · rw [dif_pos h0] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h0] at hi
  by_cases h1 : pc.val < 18
  · rw [dif_pos h1] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h1] at hi
  by_cases h2 : pc.val < 207
  · rw [dif_pos h2] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h2] at hi
  by_cases h3 : pc.val < 216
  · rw [dif_pos h3] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h3] at hi
  by_cases h4 : pc.val < 225
  · rw [dif_pos h4] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h4] at hi
  by_cases h5 : pc.val < 414
  · rw [dif_pos h5] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h5] at hi
  by_cases h6 : pc.val < 520
  · rw [dif_pos h6] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h6] at hi
  by_cases h7 : pc.val < 529
  · rw [dif_pos h7] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h7] at hi
  by_cases h8 : pc.val < 538
  · rw [dif_pos h8] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h8] at hi
  by_cases h9 : pc.val < 727
  · rw [dif_pos h9] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h9] at hi
  by_cases h10 : pc.val < 736
  · rw [dif_pos h10] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h10] at hi
  by_cases h11 : pc.val < 842
  · rw [dif_pos h11] at hi
    exact square_block_no_push _ _ _ _ _ _ _ _ _ hi
  rw [dif_neg h11] at hi
  cases hi

private theorem square_contract : BinarySquareNumeratorContract := by
  intro nx ny xs ys
  dsimp only
  have he := square_exec nx ny xs ys
  refine ⟨he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [he]; exact congrArg₂ Prod.mk (square_decode _) (square_decode _)
  · rw [he]; simp [binarySquareNumeratorOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · rw [he]; simp [binarySquareNumeratorOutput,Nat.size_eq_bits_len,Nat.add_comm]
  · intro i hi
    rw [he]
    fin_cases i <;> simp_all [binarySquareNumeratorOutput]
  · rw [he]; rfl
  · intro extra
    exact square_pad _ _ _ _ _ _ _ _ he (by omega)
  · intro k
    exact (fresh_and_space 843 15 binarySquareNumeratorProgram square_no_push_fresh
      (binarySquareNumeratorInput nx ny xs ys) rfl k).1
  · intro k hk
    have h := (fresh_and_space 843 15 binarySquareNumeratorProgram square_no_push_fresh
      (binarySquareNumeratorInput nx ny xs ys) rfl k).2
    have hi : bitStackStoredBits (binarySquareNumeratorInput nx ny xs ys) =
        xs.length+ys.length+2 := by
      simp [bitStackStoredBits,binarySquareNumeratorInput,Fin.sum_univ_succ]
      omega
    rw [hi] at h
    omega

/-- G69: the actual 843-state, sixteen-stack square-numerator runtime,
including exact source restoration, canonical outputs and complete cleanup. -/
theorem binary_stack_square_numerator_execution : BinarySquareNumeratorPackage := by
  refine ⟨square_contract,?_⟩
  intro x y
  dsimp only
  have hx : binarySignedValue (decide (x<0)) x.natAbs.bits = x := square_decode x
  have hy : binarySignedValue (decide (y<0)) y.natAbs.bits = y := square_decode y
  have h := square_contract (decide (x<0)) (decide (y<0)) x.natAbs.bits y.natAbs.bits
  dsimp only at h
  rw [hx,hy] at h
  exact ⟨h.1,h.2.2.2.1⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
