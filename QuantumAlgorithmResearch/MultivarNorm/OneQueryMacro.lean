module

public import QuantumAlgorithmResearch.MultivarNorm.OneQueryData
public import Qatlib.Concepts.QueryComplexity.NormObstruction.Lemma33FactorizationToAlgorithmQuan
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QueryComplexity.NormObstruction
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-! # Constructing a one-original-query numerical macro

Both dilated matrices depend only on known numerical frames and the numerical
contraction K. Their entire clean blocks, including the row annihilating every
unselected raw-output direction, are exposed before the raw oracle is quantified.
Saturated columns keep preparation and the reserved identity bank clean.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable local instance oneQueryMatrixCStar {J : Type}
    [Fintype J] [DecidableEq J] : CStarAlgebra (Matrix J J ℂ) where

variable {X R M S : Type} [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R] [Fintype M] [DecidableEq M]
  [Fintype S] [DecidableEq S]

omit [Fintype R] [DecidableEq X] [DecidableEq R] [Fintype S] [DecidableEq S] in
private theorem one_query_reverse_orthogonality {L : Matrix X R ℂ}
    {T : Matrix X S ℂ} (h : Lᴴ * T = 0) : Tᴴ * L = 0 := by
  have ht := congrArg Matrix.conjTranspose h
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] using ht

omit [DecidableEq R] in
private theorem one_query_norm_iff_defect (C : Matrix R M ℂ) :
    ‖C‖ ≤ 1 ↔ (1 - Cᴴ * C).PosSemidef := by
  have hp : 0 ≤ Cᴴ * C := (Matrix.posSemidef_conjTranspose_mul_self C).nonneg
  have he := CStarAlgebra.norm_le_one_iff_of_nonneg (Cᴴ * C) hp
  constructor
  · intro hn
    apply Matrix.le_iff.mp
    apply he.mp
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg C]
  · intro hd
    have hn := he.mpr (Matrix.le_iff.mpr hd)
    rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hn
    nlinarith [norm_nonneg C]

/-- Two orthogonal frame sectors permit a contractive numerical map and an
exact isometric spectator transport in the same square contraction. -/
private theorem one_query_two_sector_contraction
    (L : Matrix X R ℂ) (F : Matrix X M ℂ) (Sl Sr : Matrix X S ℂ)
    (K : Matrix R M ℂ) (hL : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F)
    (hSl : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sl) (hSr : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sr)
    (hLSl : Lᴴ * Sl = 0) (hFSr : Fᴴ * Sr = 0) (hK : ‖K‖ ≤ 1) :
    ‖L * K * Fᴴ + Sl * Srᴴ‖ ≤ 1 := by
  let C : Matrix X X ℂ := L * K * Fᴴ + Sl * Srᴴ
  let P : Matrix X X ℂ := F * Fᴴ + Sr * Srᴴ
  have hSlL : Slᴴ * L = 0 := one_query_reverse_orthogonality hLSl
  have hSrF : Srᴴ * F = 0 := one_query_reverse_orthogonality hFSr
  have hLL : Lᴴ * L = 1 := hL
  have hFF : Fᴴ * F = 1 := hF
  have hSlSl : Slᴴ * Sl = 1 := hSl
  have hSrSr : Srᴴ * Sr = 1 := hSr
  have hmain : (L * K * Fᴴ)ᴴ * (L * K * Fᴴ) = F * Kᴴ * K * Fᴴ := by
    calc
      _ = F * Kᴴ * (Lᴴ * L) * K * Fᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = _ := by rw [hLL, Matrix.mul_one]
  have hcross : (L * K * Fᴴ)ᴴ * (Sl * Srᴴ) = 0 := by
    calc
      _ = F * Kᴴ * (Lᴴ * Sl) * Srᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = 0 := by rw [hLSl, Matrix.mul_zero, Matrix.zero_mul]
  have hcross' : (Sl * Srᴴ)ᴴ * (L * K * Fᴴ) = 0 := by
    have ht := congrArg Matrix.conjTranspose hcross
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using ht
  have hspectator : (Sl * Srᴴ)ᴴ * (Sl * Srᴴ) = Sr * Srᴴ := by
    calc
      _ = Sr * (Slᴴ * Sl) * Srᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = _ := by rw [hSlSl, Matrix.mul_one]
  have hgram : Cᴴ * C = F * Kᴴ * K * Fᴴ + Sr * Srᴴ := by
    dsimp only [C]
    simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      hmain, hcross, hcross', hspectator, add_zero, zero_add]
  have hPF : (F * Fᴴ) * (F * Fᴴ) = F * Fᴴ := by
    calc
      _ = F * (Fᴴ * F) * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hFF, Matrix.mul_one]
  have hPS : (Sr * Srᴴ) * (Sr * Srᴴ) = Sr * Srᴴ := by
    calc
      _ = Sr * (Srᴴ * Sr) * Srᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSrSr, Matrix.mul_one]
  have hPFS : (F * Fᴴ) * (Sr * Srᴴ) = 0 := by
    calc
      _ = F * (Fᴴ * Sr) * Srᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hFSr, Matrix.mul_zero, Matrix.zero_mul]
  have hPSF : (Sr * Srᴴ) * (F * Fᴴ) = 0 := by
    calc
      _ = Sr * (Srᴴ * F) * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hSrF, Matrix.mul_zero, Matrix.zero_mul]
  have hPP : P * P = P := by
    dsimp only [P]
    simp only [Matrix.add_mul, Matrix.mul_add, hPF, hPS, hPFS, hPSF,
      add_zero, zero_add]
  have hPh : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hcomplement : (1 - P).PosSemidef := by
    have he : (1 - P)ᴴ * (1 - P) = 1 - P := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
      abel
    rw [← he]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hKdef : (1 - Kᴴ * K).PosSemidef := (one_query_norm_iff_defect K).mp hK
  have htransport := hKdef.mul_mul_conjTranspose_same F
  have he : 1 - Cᴴ * C = (1 - P) + F * (1 - Kᴴ * K) * Fᴴ := by
    rw [hgram]
    dsimp only [P]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  apply (one_query_norm_iff_defect C).mpr
  rw [he]
  exact hcomplement.add htransport

omit [Fintype X] [DecidableEq X] [DecidableEq R] [Fintype M] [DecidableEq M] in
/-- Clean-copy lifting preserves every matrix product on the frame columns. -/
theorem one_query_clean_mul (A : Matrix X R ℂ) (B : Matrix R M ℂ) :
    oneQueryClean A * B = oneQueryClean (A * B) := by
  simp only [oneQueryClean, Matrix.fromRows_mul, Matrix.zero_mul]

omit [DecidableEq X] [Fintype R] [DecidableEq R] [Fintype M] [DecidableEq M] in
/-- The clean-copy embedding has the original frame Gram. -/
theorem one_query_clean_gram (A : Matrix X R ℂ) (B : Matrix X M ℂ) :
    (oneQueryClean A)ᴴ * oneQueryClean B = Aᴴ * B := by
  simp only [oneQueryClean, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromCols_mul_fromRows,
    Matrix.zero_mul, add_zero]

omit [DecidableEq X] [Fintype R] in
/-- Known isometric frames stay isometric after adding the clean copy label. -/
theorem one_query_clean_isometry (A : Matrix X R ℂ) (hA : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry A) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (oneQueryClean A) := by
  change (oneQueryClean A)ᴴ * oneQueryClean A = 1
  rw [one_query_clean_gram]
  exact hA

omit [Fintype R] [DecidableEq R] in
/-- Every clean numerical frame factors through the full clean-input embedding. -/
theorem one_query_clean_factor (A : Matrix X R ℂ) :
    oneQueryClean (1 : Matrix X X ℂ) * A = oneQueryClean A := by
  rw [one_query_clean_mul, Matrix.one_mul]

omit [DecidableEq X] [Fintype R] [DecidableEq R] in
/-- The one unconditional raw query acts on both memory copies. -/
theorem one_query_copy_clean (U : Matrix X X ℂ) (A : Matrix X R ℂ) :
    oneQueryCopy U * oneQueryClean A = oneQueryClean (U * A) := by
  simp only [oneQueryCopy, oneQueryClean, Matrix.fromBlocks_mul_fromRows,
    Matrix.zero_mul, Matrix.mul_zero, add_zero]

/-- Memory amplification keeps the entire original oracle unitary. -/
theorem one_query_copy_unitary (U : Matrix X X ℂ) (hU : U ∈ Matrix.unitaryGroup X ℂ) :
    oneQueryCopy U ∈ Matrix.unitaryGroup (X ⊕ X) ℂ := by
  have hUdU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp only [oneQueryCopy, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, hUdU, Matrix.fromBlocks_one]

omit [Fintype R] in
/-- A saturated cross Gram between two isometric frames determines the full
unitary action, including its unselected output components. -/
theorem one_query_saturated_frames (U : Matrix X X ℂ) (a b : Matrix X R ℂ)
    (hU : U ∈ Matrix.unitaryGroup X ℂ) (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hb : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry b)
    (hc : bᴴ * U * a = 1) : U * a = b := by
  have hUdU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have haa : aᴴ * a = 1 := ha
  have hbb : bᴴ * b = 1 := hb
  have hXX : (U * a)ᴴ * (U * a) = 1 := by
    calc
      _ = aᴴ * (Uᴴ * U) * a := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUdU, Matrix.mul_one, haa]
  have hYX : bᴴ * (U * a) = 1 := by simpa only [Matrix.mul_assoc] using hc
  have hXY : (U * a)ᴴ * b = 1 := by
    have ht := congrArg Matrix.conjTranspose hYX
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one] using ht
  have hzero : (U * a - b)ᴴ * (U * a - b) = 0 := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      hXX, hYX, hXY, hbb]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hzero)

private theorem one_query_exists_dilation (C : Matrix X X ℂ) (hC : ‖C‖ ≤ 1) :
    ∃ D : Matrix (X ⊕ X) (X ⊕ X) ℂ,
      D ∈ Matrix.unitaryGroup (X ⊕ X) ℂ ∧
      (oneQueryClean (1 : Matrix X X ℂ))ᴴ * D *
        oneQueryClean (1 : Matrix X X ℂ) = C := by
  obtain ⟨D, T, hD, hact⟩ :=
    Qatlib.Concepts.QueryComplexity.NormObstruction.contraction_unitary_dilation C hC
  have hmatrix : D * oneQueryClean (1 : Matrix X X ℂ) = Matrix.fromRows C T := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simpa only [← Matrix.mulVec_mulVec, oneQueryClean, Matrix.fromRows_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec] using hact x
  refine ⟨D, hD, ?_⟩
  rw [Matrix.mul_assoc, hmatrix]
  simp only [oneQueryClean, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.fromCols_mul_fromRows,
    Matrix.one_mul, Matrix.zero_mul, add_zero]

omit [Fintype R] in
private theorem one_query_dilation_column (C : Matrix X X ℂ)
    (D : Matrix (X ⊕ X) (X ⊕ X) ℂ)
    (hD : D ∈ Matrix.unitaryGroup (X ⊕ X) ℂ)
    (hd : (oneQueryClean (1 : Matrix X X ℂ))ᴴ * D *
      oneQueryClean (1 : Matrix X X ℂ) = C)
    (f g : Matrix X R ℂ) (hf : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry f) (hg : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry g)
    (hfg : C * f = g) : D * oneQueryClean f = oneQueryClean g := by
  apply one_query_saturated_frames D (oneQueryClean f) (oneQueryClean g) hD
    (one_query_clean_isometry f hf) (one_query_clean_isometry g hg)
  calc
    (oneQueryClean g)ᴴ * D * oneQueryClean f =
        gᴴ * ((oneQueryClean (1 : Matrix X X ℂ))ᴴ * D *
          oneQueryClean (1 : Matrix X X ℂ)) * f := by
      rw [← one_query_clean_factor g, ← one_query_clean_factor f]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = gᴴ * C * f := by rw [hd]
    _ = gᴴ * g := by rw [Matrix.mul_assoc, hfg]
    _ = 1 := hg

/-- G20: construct the known gates first, then quantify every compatible raw
oracle. The single actual query retains every unknown completion amplitude. -/
theorem one_query_macro (J Rin : Matrix X R ℂ) (F : Matrix X M ℂ)
    (Sc Sin Sout : Matrix X S ℂ) (K : Matrix R M ℂ)
    (hJ : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry J) (hRin : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Rin) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F)
    (hSc : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sc) (hSin : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sin) (hSout : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Sout)
    (hJSc : Jᴴ * Sc = 0) (hRinSin : Rinᴴ * Sin = 0)
    (hFSout : Fᴴ * Sout = 0) (hK : ‖K‖ ≤ 1) :
    let Cin := Rin * Jᴴ + Sin * Scᴴ
    let Cout := J * K * Fᴴ + Sc * Soutᴴ
    let cleanX := oneQueryClean (1 : Matrix X X ℂ)
    ‖Cin‖ ≤ 1 ∧ ‖Cout‖ ≤ 1 ∧
    ∃ P D : Matrix (X ⊕ X) (X ⊕ X) ℂ,
      P ∈ Matrix.unitaryGroup (X ⊕ X) ℂ ∧ D ∈ Matrix.unitaryGroup (X ⊕ X) ℂ ∧
      cleanXᴴ * P * cleanX = Cin ∧ cleanXᴴ * D * cleanX = Cout ∧
      P * oneQueryClean J = oneQueryClean Rin ∧
      P * oneQueryClean Sc = oneQueryClean Sin ∧
      D * oneQueryClean Sout = oneQueryClean Sc ∧
      (oneQueryClean J)ᴴ * D * cleanX = K * Fᴴ ∧
      ∀ U : Matrix X X ℂ, U ∈ Matrix.unitaryGroup X ℂ → U * Sin = Sout →
        WellFormedAdjointCircuit (oneQueryWord D P) ∧
        adjointQueryCount (oneQueryWord D P) = 1 ∧
        adjointGateCount (oneQueryWord D P) = 2 ∧
        ProjectedUnitaryEncoding (K * Fᴴ * U * Rin)
          (evaluate (oneQueryCopy U) (oneQueryWord D P))
          (oneQueryClean J) (oneQueryClean J) ∧
        evaluate (oneQueryCopy U) (oneQueryWord D P) * oneQueryClean Sc =
          oneQueryClean Sc := by
  let Cin : Matrix X X ℂ := Rin * Jᴴ + Sin * Scᴴ
  let Cout : Matrix X X ℂ := J * K * Fᴴ + Sc * Soutᴴ
  let cleanX : Matrix (X ⊕ X) X ℂ := oneQueryClean (1 : Matrix X X ℂ)
  have hidentity : ‖(1 : Matrix R R ℂ)‖ ≤ 1 := by
    apply (one_query_norm_iff_defect (1 : Matrix R R ℂ)).mpr
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, sub_self] using
      (Matrix.PosSemidef.zero : (0 : Matrix R R ℂ).PosSemidef)
  have hCin : ‖Cin‖ ≤ 1 := by
    simpa only [Cin, Matrix.mul_one] using
      one_query_two_sector_contraction Rin J Sin Sc (1 : Matrix R R ℂ)
        hRin hJ hSin hSc hRinSin hJSc hidentity
  have hCout : ‖Cout‖ ≤ 1 :=
    one_query_two_sector_contraction J F Sc Sout K hJ hF hSc hSout hJSc hFSout hK
  have hScJ : Scᴴ * J = 0 := one_query_reverse_orthogonality hJSc
  have hCj : Cin * J = Rin := by
    simp only [Cin, Matrix.add_mul, Matrix.mul_assoc, show Jᴴ * J = 1 from hJ,
      hScJ, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hCs : Cin * Sc = Sin := by
    simp only [Cin, Matrix.add_mul, Matrix.mul_assoc, hJSc,
      show Scᴴ * Sc = 1 from hSc, Matrix.mul_one, Matrix.mul_zero, zero_add]
  have hDs : Cout * Sout = Sc := by
    simp only [Cout, Matrix.add_mul, Matrix.mul_assoc, hFSout,
      show Soutᴴ * Sout = 1 from hSout, Matrix.mul_one, Matrix.mul_zero, zero_add]
  obtain ⟨P, hP, hPc⟩ := one_query_exists_dilation Cin hCin
  obtain ⟨D, hD, hDc⟩ := one_query_exists_dilation Cout hCout
  have hPj := one_query_dilation_column Cin P hP hPc J Rin hJ hRin hCj
  have hPs := one_query_dilation_column Cin P hP hPc Sc Sin hSc hSin hCs
  have hDsaved := one_query_dilation_column Cout D hD hDc Sout Sc hSout hSc hDs
  have hrow : (oneQueryClean J)ᴴ * D * cleanX = K * Fᴴ := by
    calc
      _ = Jᴴ * (cleanXᴴ * D * cleanX) := by
        rw [← one_query_clean_factor J]
        simp only [cleanX, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Jᴴ * Cout := by rw [hDc]
      _ = (Jᴴ * J) * K * Fᴴ + (Jᴴ * Sc) * Soutᴴ := by
        dsimp only [Cout]
        simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = K * Fᴴ := by
        rw [show Jᴴ * J = 1 from hJ, hJSc, Matrix.one_mul, Matrix.zero_mul, add_zero]
  refine ⟨hCin, hCout, P, D, hP, hD, hPc, hDc, hPj, hPs, hDsaved, hrow, ?_⟩
  intro U hU hUS
  have hw : WellFormedAdjointCircuit (oneQueryWord D P) := by
    simp only [oneQueryWord, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff,
      Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil, and_true]
    exact ⟨hD, hP⟩
  have hbody : evaluate (oneQueryCopy U) (oneQueryWord D P) = D * oneQueryCopy U * P := by
    simp only [oneQueryWord, evaluate, instructionMatrix, Matrix.mul_one, Matrix.mul_assoc]
  have hcorner : compress (oneQueryClean J)
      (evaluate (oneQueryCopy U) (oneQueryWord D P)) (oneQueryClean J) =
      K * Fᴴ * U * Rin := by
    calc
      _ = (oneQueryClean J)ᴴ * (D * (oneQueryCopy U * (P * oneQueryClean J))) := by
        rw [hbody]
        simp only [compress, Matrix.mul_assoc]
      _ = (oneQueryClean J)ᴴ * (D * oneQueryClean (U * Rin)) := by
        rw [hPj, one_query_copy_clean]
      _ = ((oneQueryClean J)ᴴ * D * cleanX) * (U * Rin) := by
        rw [← one_query_clean_factor (U * Rin)]
        simp only [cleanX, Matrix.mul_assoc]
      _ = K * Fᴴ * U * Rin := by rw [hrow]; simp only [Matrix.mul_assoc]
  have hfixed : evaluate (oneQueryCopy U) (oneQueryWord D P) * oneQueryClean Sc =
      oneQueryClean Sc := by
    calc
      _ = D * (oneQueryCopy U * (P * oneQueryClean Sc)) := by
        rw [hbody]; simp only [Matrix.mul_assoc]
      _ = D * oneQueryClean (U * Sin) := by rw [hPs, one_query_copy_clean]
      _ = oneQueryClean Sc := by rw [hUS, hDsaved]
  refine ⟨hw, rfl, rfl, ?_, hfixed⟩
  exact ⟨hw.evaluate_unitary (one_query_copy_unitary U hU),
    one_query_clean_isometry J hJ, one_query_clean_isometry J hJ, hcorner⟩

end QuantumAlgorithmResearch.MultivarNorm
