module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticWeightedData
public import QuantumAlgorithmResearch.MultivarNorm.TwoQueryRouteData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA

/-! # Explicit numerical data for optimal mixed two-query circuits

A known rotation prepares the input. The contractive middle route uses one
additional failure bit, so the complete raw auxiliary dimension is sixteen.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable def quadraticRoutePortContraction (a b : ℝ) (lam mu : ℂ) :
    Matrix QuadraticPort QuadraticPort ℂ :=
  fun i j => match i,j with
  | Sum.inl i, Sum.inl j =>
      !![0,0,0; 0,quadraticUnitPhase mu,0;
        quadraticUnitPhase lam * (a : ℂ),0,quadraticUnitPhase lam * (b : ℂ)] i j
  | _,_ => 0

noncomputable def quadraticRoutePortInput (c d : ℝ) : Matrix QuadraticPort Unit ℂ :=
  fun p _ => match p with
  | Sum.inl i => ![(c : ℂ),(d : ℂ),0] i
  | Sum.inr _ => 0

noncomputable def quadraticRoutePortPrepare (c d : ℝ) : Matrix QuadraticPort QuadraticPort ℂ :=
  fun i j => match i,j with
  | Sum.inl i, Sum.inl j => !![(c : ℂ),-(d : ℂ),0; d,c,0;0,0,1] i j
  | Sum.inr _, Sum.inr _ => 1
  | _,_ => 0

noncomputable def quadraticRouteContraction (a b : ℝ) (lam mu : ℂ) :
    Matrix QuadraticAux QuadraticAux ℂ :=
  quadraticFrame * quadraticRoutePortContraction a b lam mu * quadraticFrameᴴ

noncomputable def quadraticRouteInput (c d : ℝ) : Matrix QuadraticAux Unit ℂ :=
  quadraticFrame * quadraticRoutePortInput c d

noncomputable def quadraticRoutePrepare (c d : ℝ) : Matrix QuadraticAux QuadraticAux ℂ :=
  oneQueryCopy (quadraticRoutePortPrepare c d)

structure QuadraticRouteParameters where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

noncomputable def quadraticRouteParameters (lam mu : ℂ) : QuadraticRouteParameters :=
  if ‖mu‖ ≤ 2*‖lam‖ then
    let t := ‖mu‖/(2*‖lam‖)
    let v := Real.sqrt (1-t^2)
    let h := Real.sqrt (1+3*t^2)
    ⟨v,t,2*t/h,v/h⟩
  else ⟨0,2*‖lam‖/‖mu‖,1,0⟩

noncomputable def quadraticTwoQueryWord {S : Type} [_unusedFintypeS : Fintype S] [DecidableEq S]
    (D P : Matrix (QuadraticAux ⊕ QuadraticAux) (QuadraticAux ⊕ QuadraticAux) ℂ) :
    List (AdjointStep ((QuadraticAux ⊕ QuadraticAux) × S)) :=
  [.forward, .gate (D ⊗ₖ (1 : Matrix S S ℂ)), .forward,
    .gate (P ⊗ₖ (1 : Matrix S S ℂ))]

end QuantumAlgorithmResearch.MultivarNorm
