module

public import QuantumAlgorithmResearch.MultivarNorm.FeedbackLayers
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackPathData
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NoncommRing

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Finite paths of ordered feedback layers

The internal range projector is a sum of mutually orthogonal active ranges.
Its compressed oracle is nilpotent in the number of ordered layers, including
zero-rank layers. The finite path kernel is the corresponding exact inverse on
the internal range, and the actual feedback word realizes its external update.
-/

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {H : Type} [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
private theorem activeProjector_nil :
    feedbackActiveProjector ([] : List (FeedbackPort H)) = 0 := rfl

omit [Fintype H] [DecidableEq H] in
private theorem activeProjector_cons (p : FeedbackPort H) (ps : List (FeedbackPort H)) :
    feedbackActiveProjector (p :: ps) = p.active * p.activeᴴ + feedbackActiveProjector ps := rfl

omit [DecidableEq H] in
private theorem ordered_ports_tail {U : Matrix H H ℂ} {p : FeedbackPort H}
    {ps : List (FeedbackPort H)} (hps : OrderedFeedbackPorts U (p :: ps)) :
    OrderedFeedbackPorts U ps :=
  ⟨fun q hq => hps.1 q (List.mem_cons_of_mem p hq),
    (List.pairwise_cons.mp hps.2).2⟩

omit [Fintype H] [DecidableEq H] in
private theorem activeProjector_hermitian (ps : List (FeedbackPort H)) :
    (feedbackActiveProjector ps)ᴴ = feedbackActiveProjector ps := by
  induction ps with
  | nil => simp only [activeProjector_nil, Matrix.conjTranspose_zero]
  | cons p ps ih =>
      simp only [activeProjector_cons, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, ih]

omit [DecidableEq H] in
private theorem mul_activeProjector_zero (A : Matrix H H ℂ) (ps : List (FeedbackPort H))
    (h : ∀ p ∈ ps, A * p.active = 0) : A * feedbackActiveProjector ps = 0 := by
  revert h
  induction ps with
  | nil => intro _h; rw [activeProjector_nil, Matrix.mul_zero]
  | cons p ps ih =>
      intro h
      rw [activeProjector_cons, Matrix.mul_add, ← Matrix.mul_assoc,
        h p List.mem_cons_self, Matrix.zero_mul,
        ih (fun q hq => h q (List.mem_cons_of_mem p hq)), zero_add]

omit [DecidableEq H] in
private theorem head_projector_geometry (U : Matrix H H ℂ) (p : FeedbackPort H)
    (ps : List (FeedbackPort H)) (hps : OrderedFeedbackPorts U (p :: ps)) :
    let P := p.active * p.activeᴴ
    let R := feedbackActiveProjector ps
    P * P = P ∧ P * R = 0 ∧ R * P = 0 ∧ P * U * P = 0 ∧ P * U * R = 0 := by
  let P := p.active * p.activeᴴ
  let R := feedbackActiveProjector ps
  change P * P = P ∧ P * R = 0 ∧ R * P = 0 ∧ P * U * P = 0 ∧ P * U * R = 0
  have hp := hps.1 p List.mem_cons_self
  have hrel := (List.pairwise_cons.mp hps.2).1
  have haa : p.activeᴴ * p.active = 1 := hp.1
  have hPP : P * P = P := by
    calc
      P * P = p.active * (p.activeᴴ * p.active) * p.activeᴴ := by
        dsimp only [P]; simp only [Matrix.mul_assoc]
      _ = P := by rw [haa, Matrix.mul_one]
  have hPR : P * R = 0 := by
    apply mul_activeProjector_zero P ps
    intro q hq
    dsimp only [P]
    rw [Matrix.mul_assoc, (hrel q hq).1, Matrix.mul_zero]
  have hRP : R * P = 0 := by
    have h := congrArg Matrix.conjTranspose hPR
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero, activeProjector_hermitian, P, R] using h
  have hPUP : P * U * P = 0 := by
    calc
      P * U * P = p.active * (p.activeᴴ * U * p.active) * p.activeᴴ := by
        dsimp only [P]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hp.2.2.2.2, Matrix.mul_zero, Matrix.zero_mul]
  have hPUR : P * U * R = 0 := by
    apply mul_activeProjector_zero (P * U) ps
    intro q hq
    calc
      P * U * q.active = p.active * (p.activeᴴ * U * q.active) := by
        dsimp only [P]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [(hrel q hq).2.2.2.2, Matrix.mul_zero]
  exact ⟨hPP, hPR, hRP, hPUP, hPUR⟩

omit [DecidableEq H] in
private theorem activeProjector_idempotent (U : Matrix H H ℂ) (ps : List (FeedbackPort H))
    (hps : OrderedFeedbackPorts U ps) :
    feedbackActiveProjector ps * feedbackActiveProjector ps = feedbackActiveProjector ps := by
  revert hps
  induction ps with
  | nil => intro _hps; simp only [activeProjector_nil, Matrix.zero_mul]
  | cons p ps ih =>
      intro hps
      have hg := head_projector_geometry U p ps hps
      have ht := ih (ordered_ports_tail hps)
      rw [activeProjector_cons]
      simp only [Matrix.mul_add, Matrix.add_mul, hg.1, hg.2.1, hg.2.2.1,
        ht, zero_add, add_zero]

/-- The internal oracle has no paths of layer length. Multiplication by the
range projector includes the empty-list case without asserting that 1 is zero. -/
theorem feedback_internal_nilpotent (U : Matrix H H ℂ) (ps : List (FeedbackPort H))
    (hps : OrderedFeedbackPorts U ps) :
    (feedbackActiveProjector ps * U * feedbackActiveProjector ps) ^ ps.length *
      feedbackActiveProjector ps = 0 := by
  revert hps
  induction ps with
  | nil =>
      intro _hps
      simp only [activeProjector_nil, List.length_nil, pow_zero, Matrix.mul_zero]
  | cons p ps ih =>
      intro hps
      let P := p.active * p.activeᴴ
      let R := feedbackActiveProjector ps
      let N := P + R
      let B := R * U * R
      let T := N * U * N
      have ht := ordered_ports_tail hps
      have hg := head_projector_geometry U p ps hps
      have hRR : R * R = R := activeProjector_idempotent U ps ht
      have hPR : P * R = 0 := hg.2.1
      have hPUP : P * U * P = 0 := hg.2.2.2.1
      have hPUR : P * U * R = 0 := hg.2.2.2.2
      have hNR : N * R = R := by
        dsimp only [N]; rw [Matrix.add_mul, hPR, hRR, zero_add]
      have hT : T = R * U * N := by
        dsimp only [T, N]
        simp only [Matrix.add_mul, Matrix.mul_add, hPUP, hPUR, zero_add]
      have hRB : R * B = B := by
        dsimp only [B]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR]
      have hTR : T * R = R * B := by
        calc
          T * R = (R * U) * (N * R) := by rw [hT]; simp only [Matrix.mul_assoc]
          _ = B := by rw [hNR]
          _ = R * B := hRB.symm
      have hsemi : SemiconjBy R B T := hTR.symm
      have hpowR : T ^ ps.length * R = 0 := by
        calc
          T ^ ps.length * R = (T ^ ps.length * R) * R := by
            rw [Matrix.mul_assoc, hRR]
          _ = (R * B ^ ps.length) * R := by rw [← (hsemi.pow_right ps.length).eq]
          _ = 0 := by
            rw [Matrix.mul_assoc]
            change R * ((feedbackActiveProjector ps * U * feedbackActiveProjector ps) ^
              ps.length * feedbackActiveProjector ps) = 0
            rw [ih ht, Matrix.mul_zero]
      rw [activeProjector_cons, List.length_cons]
      change T ^ (ps.length + 1) * N = 0
      calc
        T ^ (ps.length + 1) * N = T ^ ps.length * (R * U * N) * N := by
          rw [pow_succ, hT]
        _ = (T ^ ps.length * R) * U * (N * N) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hpowR, Matrix.zero_mul, Matrix.zero_mul]


/-- The path kernel includes the support projectors around its finite series. -/
private noncomputable def internalPathKernel (U : Matrix H H ℂ)
    (ps : List (FeedbackPort H)) : Matrix H H ℂ :=
  feedbackActiveProjector ps * feedbackPathSum U ps * feedbackActiveProjector ps

private theorem supported_affine_unique (N T K : Matrix H H ℂ) (n : ℕ)
    (hNK : N * K = K) (hrec : K = N + T * K) (hn : T ^ n * N = 0) :
    K = N * (∑ t ∈ Finset.range n, T ^ t) * N := by
  let S := ∑ t ∈ Finset.range n, T ^ t
  have hIK : (1 - T) * K = N := by
    calc
      (1 - T) * K = K - T * K := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = (N + T * K) - T * K := congrArg (fun X => X - T * K) hrec
      _ = N := by abel
  have hnK : T ^ n * K = 0 := by
    calc
      T ^ n * K = T ^ n * (N * K) := by rw [hNK]
      _ = (T ^ n * N) * K := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hn, Matrix.zero_mul]
  have hSN : S * N = K := by
    calc
      S * N = S * ((1 - T) * K) := by rw [hIK]
      _ = (S * (1 - T)) * K := by rw [Matrix.mul_assoc]
      _ = (1 - T ^ n) * K := by rw [geom_sum_mul_neg]
      _ = K := by rw [Matrix.sub_mul, Matrix.one_mul, hnK, sub_zero]
  change K = N * S * N
  rw [Matrix.mul_assoc, hSN, hNK]

private theorem internalPathKernel_properties (U : Matrix H H ℂ)
    (ps : List (FeedbackPort H)) (hps : OrderedFeedbackPorts U ps) :
    let N := feedbackActiveProjector ps
    let K := internalPathKernel U ps
    N * K = K ∧ K * N = K ∧ K = N + (N * U * N) * K := by
  let N := feedbackActiveProjector ps
  let T := N * U * N
  let S := feedbackPathSum U ps
  let K := internalPathKernel U ps
  change N * K = K ∧ K * N = K ∧ K = N + T * K
  have hNN : N * N = N := activeProjector_idempotent U ps hps
  have hNK : N * K = K := by
    calc
      N * K = (N * N) * S * N := by
        dsimp only [K, internalPathKernel, N, S]; simp only [Matrix.mul_assoc]
      _ = K := by rw [hNN]; rfl
  have hKN : K * N = K := by
    calc
      K * N = N * S * (N * N) := by
        dsimp only [K, internalPathKernel, N, S]; simp only [Matrix.mul_assoc]
      _ = K := by rw [hNN]; rfl
  have hNT : N * T = T := by
    calc
      N * T = (N * N) * U * N := by dsimp only [T]; simp only [Matrix.mul_assoc]
      _ = T := by rw [hNN]
  have hTN : T * N = T := by
    calc
      T * N = N * U * (N * N) := by dsimp only [T]; simp only [Matrix.mul_assoc]
      _ = T := by rw [hNN]
  have hcomm : Commute N T := by
    change N * T = T * N
    rw [hNT, hTN]
  have hNS : N * S = S * N := by
    change N * (∑ t ∈ Finset.range ps.length, T ^ t) =
      (∑ t ∈ Finset.range ps.length, T ^ t) * N
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun t _ht => (hcomm.pow_right t).eq)
  have hKSN : K = S * N := by
    change N * S * N = S * N
    rw [hNS, Matrix.mul_assoc, hNN]
  have hn : T ^ ps.length * N = 0 := feedback_internal_nilpotent U ps hps
  have hgeom : (1 - T) * S = 1 - T ^ ps.length := by
    change (1 - T) * (∑ t ∈ Finset.range ps.length, T ^ t) = 1 - T ^ ps.length
    exact mul_neg_geom_sum T ps.length
  have hIK : (1 - T) * K = N := by
    calc
      (1 - T) * K = ((1 - T) * S) * N := by rw [hKSN, Matrix.mul_assoc]
      _ = (1 - T ^ ps.length) * N := by rw [hgeom]
      _ = N := by rw [Matrix.sub_mul, Matrix.one_mul, hn, sub_zero]
  have hsub : K - T * K = N := by
    simpa only [Matrix.sub_mul, Matrix.one_mul] using hIK
  refine ⟨hNK, hKN, ?_⟩
  calc
    K = (K - T * K) + T * K := by abel
    _ = N + T * K := by rw [hsub]

private theorem internalPathKernel_cons (U : Matrix H H ℂ) (p : FeedbackPort H)
    (ps : List (FeedbackPort H)) (hps : OrderedFeedbackPorts U (p :: ps)) :
    internalPathKernel U (p :: ps) =
      p.active * p.activeᴴ + internalPathKernel U ps +
        internalPathKernel U ps * U * (p.active * p.activeᴴ) := by
  let P := p.active * p.activeᴴ
  let R := feedbackActiveProjector ps
  let N := P + R
  let T := N * U * N
  let K := internalPathKernel U ps
  let X := P + K + K * U * P
  have ht := ordered_ports_tail hps
  have hg := head_projector_geometry U p ps hps
  have hk := internalPathKernel_properties U ps ht
  have hPP : P * P = P := hg.1
  have hPR : P * R = 0 := hg.2.1
  have hRP : R * P = 0 := hg.2.2.1
  have hPUP : P * U * P = 0 := hg.2.2.2.1
  have hPUR : P * U * R = 0 := hg.2.2.2.2
  have hRK : R * K = K := hk.1
  have hPK : P * K = 0 := by
    calc
      P * K = P * (R * K) := by rw [hRK]
      _ = (P * R) * K := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPR, Matrix.zero_mul]
  have hNP : N * P = P := by
    dsimp only [N]; rw [Matrix.add_mul, hPP, hRP, add_zero]
  have hNK : N * K = K := by
    dsimp only [N]; rw [Matrix.add_mul, hPK, hRK, zero_add]
  have hNX : N * X = X := by
    calc
      N * X = N * P + N * K + (N * K) * U * P := by dsimp only [X]; noncomm_ring
      _ = X := by rw [hNP, hNK]
  have hT : T = R * U * N := by
    dsimp only [T, N]
    simp only [Matrix.add_mul, Matrix.mul_add, hPUP, hPUR, zero_add]
  have hrecK : K = R + R * U * K := by
    have hrecK' : K = R + (R * U * R) * K := hk.2.2
    simpa only [Matrix.mul_assoc, hRK] using hrecK'
  have hRUK : R * U * K = K - R := by
    calc
      R * U * K = (R + R * U * K) - R := by abel
      _ = K - R := by rw [← hrecK]
  have hrecX : X = N + T * X := by
    symm
    calc
      N + T * X = N + R * U * X := by rw [hT, Matrix.mul_assoc, hNX]
      _ = (P + R) + (R * U * P + R * U * K + (R * U * K) * U * P) := by
        dsimp only [N, X]; noncomm_ring
      _ = (P + R) + (R * U * P + (K - R) + (K - R) * U * P) := by rw [hRUK]
      _ = X := by dsimp only [X]; noncomm_ring
  have hn : T ^ (p :: ps).length * N = 0 := by
    simpa only [activeProjector_cons] using feedback_internal_nilpotent U (p :: ps) hps
  have he := supported_affine_unique N T X (p :: ps).length hNX hrecX hn
  change internalPathKernel U (p :: ps) = X
  symm
  simpa only [N, T, internalPathKernel, feedbackPathSum, activeProjector_cons] using he


private theorem full_feedback_ring (P R U K W : Matrix H H ℂ)
    (hPP : P * P = P) (hRR : R * R = R) (hPR : P * R = 0) (hRP : R * P = 0)
    (hPUP : P * U * P = 0) (hPUR : P * U * R = 0)
    (hRK : R * K = K) (hKR : K * R = K)
    (hW : W = R + (1 - R) * U * (1 - R) + (1 - R) * U * K * U * (1 - R)) :
    let Q := 1 - (P + R)
    W - P * U - W * P + P + W * P * U =
      P + R + Q * U * Q + Q * U * (P + K + K * U * P) * U * Q := by
  have hPK : P * K = 0 := by
    calc
      P * K = P * (R * K) := by rw [hRK]
      _ = (P * R) * K := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hPR, Matrix.zero_mul]
  have hKP : K * P = 0 := by
    calc
      K * P = (K * R) * P := by rw [hKR]
      _ = K * (R * P) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hRP, Matrix.mul_zero]
  have hPUK : P * U * K = 0 := by
    calc
      P * U * K = P * U * (R * K) := by rw [hRK]
      _ = (P * U * R) * K := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPUR, Matrix.zero_mul]
  have hPUP' : P * (U * P) = 0 := by simpa only [Matrix.mul_assoc] using hPUP
  have hPUR' : P * (U * R) = 0 := by simpa only [Matrix.mul_assoc] using hPUR
  have hPUK' : P * (U * K) = 0 := by simpa only [Matrix.mul_assoc] using hPUK
  have hPPx (X : Matrix H H ℂ) : P * (P * X) = P * X := by
    rw [← Matrix.mul_assoc, hPP]
  have hRRx (X : Matrix H H ℂ) : R * (R * X) = R * X := by
    rw [← Matrix.mul_assoc, hRR]
  have hPRx (X : Matrix H H ℂ) : P * (R * X) = 0 := by
    rw [← Matrix.mul_assoc, hPR, Matrix.zero_mul]
  have hRPx (X : Matrix H H ℂ) : R * (P * X) = 0 := by
    rw [← Matrix.mul_assoc, hRP, Matrix.zero_mul]
  have hRKx (X : Matrix H H ℂ) : R * (K * X) = K * X := by
    rw [← Matrix.mul_assoc, hRK]
  have hKRx (X : Matrix H H ℂ) : K * (R * X) = K * X := by
    rw [← Matrix.mul_assoc, hKR]
  have hPKx (X : Matrix H H ℂ) : P * (K * X) = 0 := by
    rw [← Matrix.mul_assoc, hPK, Matrix.zero_mul]
  have hKPx (X : Matrix H H ℂ) : K * (P * X) = 0 := by
    rw [← Matrix.mul_assoc, hKP, Matrix.zero_mul]
  have hPUPx (X : Matrix H H ℂ) : P * (U * (P * X)) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPUP, Matrix.zero_mul]
  have hPURx (X : Matrix H H ℂ) : P * (U * (R * X)) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPUR, Matrix.zero_mul]
  have hPUKx (X : Matrix H H ℂ) : P * (U * (K * X)) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPUK, Matrix.zero_mul]
  dsimp only
  rw [hW]
  noncomm_ring [hPP, hRR, hPR, hRP, hPUP', hPUR', hPUK', hRK, hKR, hPK, hKP,
    hPPx, hRRx, hPRx, hRPx, hRKx, hKRx, hPKx, hKPx, hPUPx, hPURx, hPUKx]

/-- The head swap updates the already closed tail without changing its oracle. -/
private theorem feedbackCircuit_head_update (U : Matrix H H ℂ) (p : FeedbackPort H)
    (ps : List (FeedbackPort H)) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (hps : OrderedFeedbackPorts U (p :: ps)) :
    let P := p.active * p.activeᴴ
    let W := evaluate U (feedbackCircuit ps)
    evaluate U (feedbackCircuit (p :: ps)) = W - P * U - W * P + P + W * P * U := by
  let P := p.active * p.activeᴴ
  let V := evaluate U (feedbackLayersWord ps)
  let W := evaluate U (feedbackCircuit ps)
  let F := evaluate U (feedbackCircuit (p :: ps))
  change F = W - P * U - W * P + P + W * P * U
  have hp := hps.1 p List.mem_cons_self
  have hn := feedback_node U p.active p.saved hU hp.1 hp.2.1
    hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  have hUdagU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUa : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (U * p.active) := by
    change (U * p.active)ᴴ * (U * p.active) = 1
    calc
      (U * p.active)ᴴ * (U * p.active) = p.activeᴴ * (Uᴴ * U) * p.active := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = p.activeᴴ * p.active := by rw [hUdagU, Matrix.mul_one]
      _ = 1 := hp.1
  have haUa : p.activeᴴ * (U * p.active) = 0 := by
    simpa only [Matrix.mul_assoc] using hp.2.2.2.2
  have hswapUa := feedbackFrameSwap_mul_right p.active (U * p.active) hp.1 hUa haUa
  have he : F = V * feedbackFrameSwap p.active (U * p.active) * U := by
    simp only [F, V, feedbackCircuit, feedbackLayersWord, evaluate_append, hn.2.1,
      evaluate, instructionMatrix, Matrix.mul_one]
  have hFa : F * p.active = p.active :=
    ((feedback_layers U (p :: ps) hU hps).2.2.2 p List.mem_cons_self).1
  have hVa : V * p.active = p.active := by
    calc
      V * p.active = V * (feedbackFrameSwap p.active (U * p.active) * (U * p.active)) := by
        rw [hswapUa]
      _ = F * p.active := by rw [he]; simp only [Matrix.mul_assoc]
      _ = p.active := hFa
  have hVP : V * P = P := by
    change V * (p.active * p.activeᴴ) = p.active * p.activeᴴ
    rw [← Matrix.mul_assoc, hVa]
  have hW : W = V * U := by
    simp only [W, V, feedbackCircuit, evaluate_append, evaluate, instructionMatrix, Matrix.mul_one]
  have hswap : feedbackFrameSwap p.active (U * p.active) =
      1 - P - U * P * Uᴴ + P * Uᴴ + U * P := by
    dsimp only [P, feedbackFrameSwap]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc
    F = V * (1 - P - U * P * Uᴴ + P * Uᴴ + U * P) * U := by rw [he, hswap]
    _ = V * U - (V * P) * U - (V * U) * P + V * P + (V * U) * P * U := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.mul_assoc, hUdagU]
    _ = W - P * U - W * P + P + W * P * U := by rw [hVP, ← hW]

private theorem feedback_paths_kernel (U : Matrix H H ℂ) (ps : List (FeedbackPort H))
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hps : OrderedFeedbackPorts U ps) :
    let N := feedbackActiveProjector ps
    let Q := 1 - N
    evaluate U (feedbackCircuit ps) =
      N + Q * U * Q + Q * U * internalPathKernel U ps * U * Q := by
  revert hps
  induction ps with
  | nil =>
      intro _hps
      simp only [activeProjector_nil, internalPathKernel, Matrix.zero_mul, Matrix.mul_zero,
        sub_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero,
        feedbackCircuit, feedbackLayersWord, List.nil_append, evaluate, instructionMatrix]
  | cons p ps ih =>
      intro hps
      let P := p.active * p.activeᴴ
      let R := feedbackActiveProjector ps
      let K := internalPathKernel U ps
      let W := evaluate U (feedbackCircuit ps)
      have ht := ordered_ports_tail hps
      have hg := head_projector_geometry U p ps hps
      have hk := internalPathKernel_properties U ps ht
      have hRR : R * R = R := activeProjector_idempotent U ps ht
      have hW : W = R + (1 - R) * U * (1 - R) +
          (1 - R) * U * K * U * (1 - R) := ih ht
      have hF := feedbackCircuit_head_update U p ps hU hps
      have hring := full_feedback_ring P R U K W hg.1 hRR hg.2.1 hg.2.2.1
        hg.2.2.2.1 hg.2.2.2.2 hk.1 hk.2.1 hW
      rw [activeProjector_cons, internalPathKernel_cons U p ps hps]
      change evaluate U (feedbackCircuit (p :: ps)) =
        P + R + (1 - (P + R)) * U * (1 - (P + R)) +
          (1 - (P + R)) * U * (P + K + K * U * P) * U * (1 - (P + R))
      rw [hF]
      exact hring

/-- The full actual feedback circuit equals the finite internal-path closure.
All external completion blocks remain in the matrix identity. -/
theorem feedback_paths (U : Matrix H H ℂ) (ps : List (FeedbackPort H))
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hps : OrderedFeedbackPorts U ps) :
    let N := feedbackActiveProjector ps
    let Q := 1 - N
    evaluate U (feedbackCircuit ps) =
      N + Q * U * Q + Q * U * N * feedbackPathSum U ps * N * U * Q := by
  simpa only [internalPathKernel, Matrix.mul_assoc] using feedback_paths_kernel U ps hU hps

end QuantumAlgorithmResearch.MultivarNorm
