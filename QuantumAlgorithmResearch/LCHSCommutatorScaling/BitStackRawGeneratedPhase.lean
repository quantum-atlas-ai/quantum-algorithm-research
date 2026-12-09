import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackDenominatorScale
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackGeneratedPhase
set_option backward.isDefEq.respectTransparency false
/-! Original raw fraction plus supplied original LCHS s/p: a real denominator
producer is connected to the real generated-record phase program. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

private theorem tape_decode (z : ℤ) : binarySignedTapeValue (decide (z<0)::z.natAbs.bits) = z := by
  by_cases hz : z < 0
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,abs_of_neg hz]
  · simp [binarySignedTapeValue,binarySignedValue,binary_lsb_value_bits,hz,
      abs_of_nonneg (le_of_not_gt hz)]
private def middle (nn : Bool) (ns ds ps ks : List Bool) : Fin 35 → List Bool :=
  ![nn::ns,ds,ps,ks,denominatorScaleTape ds ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

private theorem frame_scale (v : Fin 7 → List Bool) (f : Fin 35 → List Bool) :
    framedTapes rawPhaseScalePorts v f = ![f 0,v 0,f 2,v 1,v 2,v 3,v 4,v 5,v 6,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20,f 21,f 22,f 23,f 24,f 25,f 26,f 27,f 28,f 29,f 30,f 31,f 32,f 33,f 34] := by
  funext i; fin_cases i
  · apply framed_off; decide
  · exact framed_at rawPhaseScalePorts v f 0
  · apply framed_off; decide
  · exact framed_at rawPhaseScalePorts v f 1
  · exact framed_at rawPhaseScalePorts v f 2
  · exact framed_at rawPhaseScalePorts v f 3
  · exact framed_at rawPhaseScalePorts v f 4
  · exact framed_at rawPhaseScalePorts v f 5
  · exact framed_at rawPhaseScalePorts v f 6
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide
  · apply framed_off; decide

private theorem frame_run (v : Fin 34 → List Bool) (f : Fin 35 → List Bool) :
    framedTapes rawPhaseRunPorts v f = ![v 0,f 1,v 2,v 3,v 1,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,v 31,v 32,v 33] := by
  funext i; fin_cases i
  · exact framed_at rawPhaseRunPorts v f 0
  · apply framed_off; decide
  · exact framed_at rawPhaseRunPorts v f 2
  · exact framed_at rawPhaseRunPorts v f 3
  · exact framed_at rawPhaseRunPorts v f 1
  · exact framed_at rawPhaseRunPorts v f 4
  · exact framed_at rawPhaseRunPorts v f 5
  · exact framed_at rawPhaseRunPorts v f 6
  · exact framed_at rawPhaseRunPorts v f 7
  · exact framed_at rawPhaseRunPorts v f 8
  · exact framed_at rawPhaseRunPorts v f 9
  · exact framed_at rawPhaseRunPorts v f 10
  · exact framed_at rawPhaseRunPorts v f 11
  · exact framed_at rawPhaseRunPorts v f 12
  · exact framed_at rawPhaseRunPorts v f 13
  · exact framed_at rawPhaseRunPorts v f 14
  · exact framed_at rawPhaseRunPorts v f 15
  · exact framed_at rawPhaseRunPorts v f 16
  · exact framed_at rawPhaseRunPorts v f 17
  · exact framed_at rawPhaseRunPorts v f 18
  · exact framed_at rawPhaseRunPorts v f 19
  · exact framed_at rawPhaseRunPorts v f 20
  · exact framed_at rawPhaseRunPorts v f 21
  · exact framed_at rawPhaseRunPorts v f 22
  · exact framed_at rawPhaseRunPorts v f 23
  · exact framed_at rawPhaseRunPorts v f 24
  · exact framed_at rawPhaseRunPorts v f 25
  · exact framed_at rawPhaseRunPorts v f 26
  · exact framed_at rawPhaseRunPorts v f 27
  · exact framed_at rawPhaseRunPorts v f 28
  · exact framed_at rawPhaseRunPorts v f 29
  · exact framed_at rawPhaseRunPorts v f 30
  · exact framed_at rawPhaseRunPorts v f 31
  · exact framed_at rawPhaseRunPorts v f 32
  · exact framed_at rawPhaseRunPorts v f 33

private theorem snoc_vec (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 : List Bool) :
    Fin.snoc (![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34] : Fin 35 → List Bool) [] = ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,[]] := by
  funext i; fin_cases i <;> rfl

private theorem combined (nn : Bool) (ns ds ps ks : List Bool) (hD : 0 < binaryLSBValue ds) :
    let z := rawPhaseRecord nn ns ds ps ks
    let y := rawPhaseValue nn ns ds ps ks
    let fuel := binaryRawGeneratedPhaseBudget nn ns ds ps ks
    let input := binaryRawGeneratedPhaseInput nn ns ds ps ks
    let final := binaryRawGeneratedPhaseOutput nn ns ds ps ks z y
    bitStackRun binaryRawGeneratedPhaseProgram fuel input = final ∧
    binaryRawGeneratedPhaseProgram final.pc = .halt ∧
    (∀ extra, bitStackRun binaryRawGeneratedPhaseProgram (fuel+extra) input = final) ∧
    (∀ j, (bitStackRun binaryRawGeneratedPhaseProgram j input).tapes 35 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryRawGeneratedPhaseProgram j input) ≤
      bitStackStoredBits input+j) := by
  dsimp only
  let z := rawPhaseRecord nn ns ds ps ks
  let y := rawPhaseValue nn ns ds ps ks
  let f := rawPhaseFrame nn ns ds ps ks
  let m := binaryDenominatorScaleBudget ds ks
  let n := binaryGeneratedPhaseBudget nn ns (denominatorScaleTape ds ks) ps ks
  let xL : BitStackConfig 29 7 := ⟨0,fun i => f (rawPhaseScalePorts i)⟩
  have hLI : xL = binaryDenominatorScaleInput ds ks := by
    unfold xL f rawPhaseFrame binaryDenominatorScaleInput
    congr 1
    funext i; fin_cases i <;> rfl
  have hL : bitStackRun binaryDenominatorScaleProgram m xL = binaryDenominatorScaleOutput ds ks := by
    rw [hLI]
    exact (binary_stack_denominator_scale_execution ds ks).1
  let mid := framedTapes rawPhaseScalePorts (bitStackRun binaryDenominatorScaleProgram m xL).tapes f
  have hM : mid = middle nn ns ds ps ks := by
    dsimp only [mid]
    rw [hL,frame_scale]
    rfl
  let xR : BitStackConfig 2909 34 := ⟨0,fun i => mid (rawPhaseRunPorts i)⟩
  have hRI : xR = binaryGeneratedPhaseInput nn ns (denominatorScaleTape ds ks) ps ks := by
    dsimp only [xR]
    rw [hM]
    congr 1
    funext i; fin_cases i <;> rfl
  have hd : 0 < binaryLSBValue (denominatorScaleTape ds ks) := by
    rw [denominator_scale_value]
    exact Nat.mul_pos hD (by positivity)
  have h83 := binary_stack_generated_phase_execution nn ns (denominatorScaleTape ds ks) ps ks hd
  dsimp only at h83
  have hz : generatedPhaseRecord nn ns (denominatorScaleTape ds ks) ps = z := by
    dsimp only [z,generatedPhaseRecord,rawPhaseRecord]
    rw [denominator_scale_value]
  have hy : generatedPhaseValue nn ns (denominatorScaleTape ds ks) ps ks = y := by
    dsimp only [y,generatedPhaseValue,rawPhaseValue]
    rw [hz]
  rw [hz,hy] at h83
  have hR : bitStackRun binaryGeneratedPhaseProgram n xR =
      binaryGeneratedPhaseOutput nn ns (denominatorScaleTape ds ks) ps ks z y := by
    rw [hRI]
    exact h83.1
  have hs := sequential_execution 29 2909 7 34 35 binaryDenominatorScaleProgram
    binaryGeneratedPhaseProgram rawPhaseScalePorts rawPhaseRunPorts 0 0 f m n
    (by change binaryDenominatorScaleProgram (bitStackRun binaryDenominatorScaleProgram m xL).pc = .halt
        rw [hL]; rfl)
    (by change binaryGeneratedPhaseProgram (bitStackRun binaryGeneratedPhaseProgram n xR).pc = .halt
        rw [hR]; rfl)
  dsimp only at hs
  let final : BitStackConfig 2938 36 :=
    ⟨Fin.natAdd 29 (bitStackRun binaryGeneratedPhaseProgram n xR).pc,
      Fin.snoc (framedTapes rawPhaseRunPorts (bitStackRun binaryGeneratedPhaseProgram n xR).tapes mid) []⟩
  have hf : final = binaryRawGeneratedPhaseOutput nn ns ds ps ks z y := by
    dsimp only [final]
    rw [hR,hM,frame_run,snoc_vec]
    rfl
  change bitStackRun binaryRawGeneratedPhaseProgram (m+1+n) (binaryRawGeneratedPhaseInput nn ns ds ps ks) = final ∧
    binaryRawGeneratedPhaseProgram final.pc = .halt ∧
    (∀ extra, bitStackRun binaryRawGeneratedPhaseProgram (m+1+n+extra)
      (binaryRawGeneratedPhaseInput nn ns ds ps ks) = final) ∧
    (∀ j, (bitStackRun binaryRawGeneratedPhaseProgram j (binaryRawGeneratedPhaseInput nn ns ds ps ks)).tapes 35 = []) ∧
    (∀ j, j ≤ m+1+n → bitStackStoredBits
      (bitStackRun binaryRawGeneratedPhaseProgram j (binaryRawGeneratedPhaseInput nn ns ds ps ks)) ≤
      bitStackStoredBits (binaryRawGeneratedPhaseInput nn ns ds ps ks)+j) at hs
  rw [hf] at hs
  exact hs

/-- Same physical denominator copy flows into record production, rounding and
squares; the original raw fraction, scale and precision are retained. -/
theorem binary_stack_raw_generated_phase_execution : BinaryRawGeneratedPhaseContract := by
  intro nn ns ds ps ks hD
  dsimp only
  have h := combined nn ns ds ps ks hD
  dsimp only at h
  refine ⟨h.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    (by rw [h.1]; exact h.2.1),h.2.2.1,h.2.2.2.1,?_⟩
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; exact denominator_scale_value ds ks
  · rw [h.1]; exact Prod.ext (tape_decode _) (tape_decode _)
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · rw [h.1]; rfl
  · intro i h0 h1 h2 h3 h4 h6 h7 h9 h10 h11
    rw [h.1]
    fin_cases i <;> simp_all [binaryRawGeneratedPhaseOutput]
  · intro j hj
    have hs := h.2.2.2.2 j hj
    have hi : bitStackStoredBits (binaryRawGeneratedPhaseInput nn ns ds ps ks) =
        ns.length+ds.length+ps.length+ks.length+1 := by
      simp [bitStackStoredBits,binaryRawGeneratedPhaseInput,seqInput,rawPhaseFrame,Fin.sum_univ_succ]
      omega
    rw [hi] at hs
    omega

end QuantumAlgorithmResearch.LCHSCommutatorScaling
