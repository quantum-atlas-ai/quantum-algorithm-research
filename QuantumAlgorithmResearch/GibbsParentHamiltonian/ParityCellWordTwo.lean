module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-!
# Sector algebra and the odd-span graph for two-qubit parity cells

This module formalizes rational parts of the research draft
(length-two recovery for every two-qubit parity cell).  It works in the
energy basis with doubled-angle parameters `(C, S)` for the two parity
sectors and a strictly positive symmetric Schur multiplier, so that every
entry is a rational function of the parameters; no Hamiltonian, spectral
theorem, or unitary is an input here.  The only exception is the final
section on draft equation (21), whose rotation layer necessarily lives in
the half-angle (trigonometric) world and uses no Schur parameters at all.

Index convention: rows and columns are `Idx = Fin 2 ⊕ Fin 2`, where `Sum.inl`
is the even parity sector `(00, 11)` and `Sum.inr` is the odd sector `(01, 10)`.

Covered in this file (draft equations (1), (5)–(7), the block form of (8),
the span statement of (12), the combinations, unconditional
reconstruction and coefficient masses of (13)–(14), the sector-level
symmetric-direction subtraction of (15), the trace table (17) first block
plus its mixed pairs `W_{00,01}`, `W_{01,10}`, the R₀/R₃ inversion (18),
the word-mass account of (16) together with the coefficient-mass budgets
of (19) in module form, the rotation layer of the near-product stable
patch (21), the reference-sector selection and `θ ↔ (Ce, Se)` bridge of
(22), the Schur-block perturbation legs of (23), the quality-semantics
bridge from the entrywise `ℓ¹` mass to the L2 operator norm with three
accounting consumers, and the Gaussian improvement core of (24) — the
convex-combination-of-unitary-conjugations contraction, the source map
`Q_a(U) = U·Φ(U†P_aU)·U†` with the `4d` three-term perturbation bound,
and the `δ = m³/384` Neumann threshold composition)):
* the two filtered `Z` rows are `K_e ± K_o` with `K = C•Z − q•S•X`
  (`filteredZ1`, `filteredZ2`) — both `Z` rows only use sector angles;
* the exact sector identities `K² = k²·I`, `S² = k²·I`, `K·S` traceless and
  anticommuting (`secK_sq`, `secSdir_sq`, `trace_secK_mul_secSdir`,
  `secK_mul_secSdir_add`), and the even-sector square `K_e² = k²·P_e`
  (`evenLift_sq`);
* the four corner product identities of draft (11)
  (`evenLift_mul_offdiag`, `offdiag_mul_evenLift`, `oddLift_mul_offdiag`,
  `offdiag_mul_oddLift`);
* the odd-span graph of draft (8): the lower-block map `F(B) = (J_o ·
  (V⁻¹ ⊙ B)ᵀ · J_e) ⊙ Vᵀ`, the span element `A(B) = [[0, B], [F(B), 0]]`,
  its product identity (`Agraph_mul`), and the draft's claim that every
  commutator combination `C_{ij,kl} = (A(E_ij)A(E_kl) − ᵀ)/i` lies in the
  span of the two imaginary directions `Y_e, Y_o` — proven with explicit
  scalar coefficients (`cComb_Y_line`).

The graph is taken in the draft's sector coordinates `J = S•Z + C•X` (a
consistent `X ↔ Z` relabeling of the sector planes); in this convention
all four combinations of draft equation (13) are verified exactly
(`r1_identity`, `r2_identity`, `t1_identity`, `t2_identity`) — the `V`
dependence cancels completely — together with a nondegenerate
reconstruction of both imaginary directions (`y_reconstruction`,
`yEven_inversion`, `yOdd_inversion`).  Two earlier local reports that
`R_1`/`T₁` fail were transcription errors on our side (miscopied `J`-table
entries) and are retracted in the workspace README.  The unconditional
four-pair reconstruction (14) is fully verified
(`yEven_unconditional_reconstruction`, `yOdd_unconditional_reconstruction`,
via the normalized combinations `r1_normalized`–`t2_normalized`, the
Pythagorean collapse `pythagorean_coefficients`, and the cross identity
`cross_coefficients`), and the coefficient mass of the induced eight-term
`C`-expansion of `Y_e` obeys the draft's `8m⁻³` bound on the parameter box
`0 < m ≤ u, v, x, z ≤ 1` (`yEven_mass_bound`), as does the odd direction's
eight-coefficient expansion by the identical assembly (`yOdd_mass_bound`).
The first block of the symmetric-direction subtraction (15) is verified at
sector level for both parity sectors: the hypothesis-free decomposition
`tr(K·W)•K + tr(S·W)•S + k²·(tr W)•1 = k²•(W + Wᵀ)`
(`sec_sym_decompose`, `sec_sym_decompose_complex`) and the draft-literal
subtraction whose remainder is the explicit multiple `tr(S·W)/(2k²) • S`
of the orthogonal direction (`sec_sym_subtract`, `sec_sym_subtract_complex`).
On top of it, the trace-coefficient table (17) is fully evaluated for the
two selected products `W_{00,00}` and `W_{01,01}`: all twelve traces (the
four `S`-direction coefficients assembled verbatim as the draft's signed
matrix `[[s_o·A, s_e·B], [−s_o·C, s_e·D]]` in `trace_coeff_matrix`, plus the
`K`-direction and plain traces consumed by the subtraction), with the
corner products defined via `weven`/`wodd` (`wProd_eq` matches them to
`A(E_ij)·A(E_kl)`); the same corner and trace mechanism is extended to the
two mixed pairs `W_{00,01}` and `W_{01,10}` (four corners plus all twelve
trace identities, `weven_00_01`–`traceW_W0110_odd`).  The `R₀/R₃` binary inversion (18) is then complete:
`symSub_00_00_decompose`/`symSub_01_01_decompose` give the explicit
direction coefficients of the two block subtractions, and under the
nonvanishing of the signed determinant `s_e·s_o·(AD + BC)` both lifted
orthogonal directions are explicit two-term combinations of `R₀, R₃`
(`sym_inversion_even`, `sym_inversion_odd`) — the symmetric-direction
analogue of `yEven_inversion`/`yOdd_inversion`.  As coefficient-layer
inputs to the subtraction-cost bound (16), the sector-scale floor
`k² ≥ m²` (`secScale_ge`) and the four entry bounds `A, B, C, D ∈ [m, 1/m]`
(`tabA_bounds`–`tabD_bounds`) hold on the draft's parameter box.  The
word-mass layer of (16)–(19) is then closed in module form: the entrywise
functional `wordMass` on sector corners (the graph units `A(E_ij)` are the
module's atomic letters) carries the three-family subtraction account of
(16) with module constants (`4/m`, `4/m`, `16/m³`, total `24/m³` in
`symSub_sym_mass`/`symSub_identity_mass`/`symSub_secK_mass`/
`symSub_cost_bound`), the floor inequalities
`k_e²·m·(B+D) ≤ AD+BC`, `k_o²·m·(A+C) ≤ AD+BC` (`sym_det_floor_even`/`odd`)
give the draft's (19) coefficient-mass factor `2/(δ·m)` for both inversion
directions (`sym_inversion_coeff_mass_even`/`odd`), the per-direction budget
is the module analogue `48·δ⁻¹·m⁻⁴` of the draft's `12δ⁻¹m⁻⁵`
(`sym_direction_budget_even`/`odd`), and sqrt-free scaled upgrades
`k_e²·S_e`, `k_o²·S_o` of the (18) inversion are explicit rational
combinations (`sym_inversion_even_scaled`/`sym_inversion_odd_scaled`).
Finally the rotation layer of the near-product stable patch (21) is
verified for the actual energy-basis rotations: `rot2 θ` is the reference
rotation, `‖R_θ − R_θ₀‖ = 2·|sin((θ−θ₀)/2)|` exactly, the draft's middle
inequality holds on `|Δ| ≤ π/4`, and `|sin 2θ| ≤ δ` with `θ₀` a nearest
multiple of `π/2` forces `‖R_θ − R_θ₀‖ ≤ δ`
(`rot2_sub_opNorm`, `two_abs_sin_half_le_abs_sin_two_mul`,
`rot2_near_product_opNorm_le`); see the section header for the two
recorded coordinate adaptations.  On top of it, the (22) selection rule
is closed: every angle admits a nearest multiple of `π/2` within `π/4`
(`exists_half_pi_mul_near`), so `|sin 2θ| ≤ δ` yields an explicit
reference with `‖R_θ − R_θ₀‖ ≤ δ` (`rot2_near_product_select`); the
`θ ↔ (Ce, Se)` coordinate bridge is exact at the boundary matrix
(`rot2_transpose_mul_secJup_mul_rot2`:
`R_θᵀ·X·R_θ = secJup (sin 2θ) (cos 2θ)`), the doubled-angle pair of a
rotation is normalized (`rot2_double_angle_normalized`), the product
reference has doubled-angle values `((−1)^k, 0)`, unit sector scale and
signed-`X` boundary matrix (`sin_two_mul_half_pi_mul`,
`cos_two_mul_half_pi_mul`, `ref_sector_secScale`, `ref_sector_secJup`),
and the (16) module cost bound applies verbatim at the reference
parameter point (`ref_sector_cost_bound`) — the module form of the
draft's `B₀ = 24m⁻³` reference budget.  The first block of the (23)
perturbation argument is carried on the Schur block: the quotient
Lipschitz helper `abs_ratio_sub_le` (`2/m²`), the four table entries
`A, B, C, D` (`tab_type1_perturb`, `tabA_perturb`–`tabD_perturb`), the
sector-direction companion leg `tab_type1_sector_perturb` (`4d/m`), the
determinant floor `tab_AD_BC_ge` (`2m²`), the determinant perturbation
`tab_AD_BC_perturb` (`8d/m³`), and the even-direction inversion
coefficient pair
(`sym_inversion_coeff_perturb_even`, `12d/(δ·m⁸)`), plus the box ceiling
`secScale_le_one`.

Not covered here (tracked as residuals): the original-source word-mass
account itself — the module's `wordMass` treats the graph units as atomic
letters, so the module constants of (16)/(19) differ from the draft's
op-norm-based `2m⁻² + 2m⁻⁴ + 2m⁻³ ≤ 6m⁻⁴` and `12δ⁻¹m⁻⁵` (the bridge to
`physicalFilteredProposal` would recover them), the `1/k`-normalized
inversion directions (would need `Real.sqrt`), the remaining twelve pairs
of the full 16-pair trace table (17), the unitary/filter layers of the
(23) chain (`Q_a(U)`, `‖𝒯 − I‖ ≤ 32·B₀·d`) and the Gaussian improvements
(24) of the near-product stable patch (its rotation layer (21), the (22)
reference selection and the Schur-block legs of (23) are verified here),
the full rotation-angle propagation into the inversion coefficients
(the table-level sector leg is verified; the determinant and selection
legs are stated for the Schur block), the
uniform constants, the `FiniteCellPauliWordCertificate` instance, and the
DLL gap conversion.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ParityCellWordTwo

open Matrix

noncomputable section

/-- Sector index type: even parity sector `Sum.inl`, odd parity sector `Sum.inr`. -/
abbrev Idx := Fin 2 ⊕ Fin 2

/-! ## Entrywise (Hadamard) product -/

/-- Entrywise product of two matrices of the same shape. -/
def hprod {α : Type*} {ι κ : Type*} [Mul α] (A B : Matrix ι κ α) : Matrix ι κ α :=
  Matrix.of fun i j => A i j * B i j

theorem hprod_apply {α : Type*} {ι κ : Type*} [Mul α] (A B : Matrix ι κ α) (i : ι) (j : κ) :
    hprod A B i j = A i j * B i j := rfl

theorem hprod_zero_left {α : Type*} {ι κ : Type*} [MulZeroClass α]
    (B : Matrix ι κ α) : hprod 0 B = 0 := by
  ext i j
  simp [hprod_apply]

theorem hprod_neg_left {α : Type*} {ι κ : Type*} [NonUnitalRing α]
    (A B : Matrix ι κ α) : hprod (-A) B = -(hprod A B) := by
  ext i j
  simp [hprod_apply]

/-- Real-to-complex lift of a whole table. -/
abbrev toC {ι : Type*} (M : Matrix ι ι ℝ) : Matrix ι ι ℂ := M.map Complex.ofReal

theorem hprod_toC {ι : Type*} (A B : Matrix ι ι ℝ) :
    hprod (toC A) (toC B) = toC (hprod A B) := by
  ext i j
  simp [hprod_apply, Complex.ofReal_mul]

theorem hprod_fromBlocks {α : Type*} [Mul α] {n m o l : Type*}
    (A A' : Matrix n l α) (B B' : Matrix n m α) (C C' : Matrix o l α) (D D' : Matrix o m α) :
    hprod (fromBlocks A B C D) (fromBlocks A' B' C' D')
      = fromBlocks (hprod A A') (hprod B B') (hprod C C') (hprod D D') := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [hprod_apply]

/-! ## The two-by-two sector primitives -/

/-- The filtered even-sector direction `C • Z − q • S • X` of the draft
(the parameters `(C, S)` are the doubled angle of the sector). -/
def secK (C q S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![C, -q*S; -q*S, -C]

/-- The orthogonal sector direction `q • S • Z + C • X` (draft's `S_e`), with
the same Schur factor `q` folded in. -/
def secSdir (C q S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![q*S, C; C, -q*S]

/-- The conjugated `X` direction `C • Z + S • X` of one sector; under the
energy-basis convention of this module it appears inside the graph map. -/
def secJup (C S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![C, S; S, -C]

/-- The squared length `k² = C² + (q•S)²` of the two filtered directions. -/
def secScale (C q S : ℝ) : ℝ := C^2 + (q*S)^2

theorem secK_sq (C q S : ℝ) :
    secK C q S * secK C q S = (secScale C q S) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secK, secScale, Matrix.mul_apply, Matrix.smul_apply, one_apply]
  all_goals ring

theorem secSdir_sq (C q S : ℝ) :
    secSdir C q S * secSdir C q S = (secScale C q S) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secSdir, secScale, Matrix.mul_apply, Matrix.smul_apply, one_apply]
  all_goals ring

theorem trace_secK_mul_secSdir (C q S : ℝ) :
    Matrix.trace (secK C q S * secSdir C q S) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  simp [Matrix.mul_apply, Fin.sum_univ_two, secK, secSdir]
  ring

theorem secK_mul_secSdir_add (C q S : ℝ) :
    secK C q S * secSdir C q S + secSdir C q S * secK C q S = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secK, secSdir, Matrix.mul_apply]
  all_goals ring

/-! ## The parity-cell Schur multiplier -/

/-- Within-sector even Schur block with unit diagonal and entry `qe`. -/
def schurEE (qe : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, qe; qe, 1]

/-- Within-sector odd Schur block with unit diagonal and entry `qo`. -/
def schurOO (qo : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, qo; qo, 1]

/-- The cross-sector block `V` of the draft, with entries `u v x z`. -/
def schurEO (u v x z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![u, v; x, z]

/-- Entrywise inverse of the cross-sector block; all four entries nonzero. -/
def schurEOInv (u v x z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![u⁻¹, v⁻¹; x⁻¹, z⁻¹]

/-- The full symmetric Schur multiplier of a parity cell in sector blocks. -/
def schur (qe qo u v x z : ℝ) : Matrix Idx Idx ℝ :=
  fromBlocks (schurEE qe) (schurEO u v x z) (schurEO u v x z)ᵀ (schurOO qo)

theorem schur_symm (qe qo u v x z : ℝ) (i j : Idx) :
    schur qe qo u v x z i j = schur qe qo u v x z j i := by
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [schur, schurEE, schurOO, schurEO, transpose_apply]

/-! ## The energy-basis tables of the `Z` rows and the block embeddings -/

/-- Unfiltered `Z₁` row in the energy basis: block diagonal with both
sector `Z`-conjugates. -/
def evenZTable (Ce Se Co So : ℝ) : Matrix Idx Idx ℝ :=
  fromBlocks (secK Ce 1 Se) 0 0 (secK Co 1 So)

/-- Unfiltered `Z₂` row: the odd block is negated. -/
def evenZ2Table (Ce Se Co So : ℝ) : Matrix Idx Idx ℝ :=
  fromBlocks (secK Ce 1 Se) 0 0 (-(secK Co 1 So))

/-- The complex lift of the even-sector embedding. -/
def evenLift (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Idx Idx ℂ := fromBlocks M 0 0 0

/-- The complex lift of the odd-sector embedding. -/
def oddLift (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Idx Idx ℂ := fromBlocks 0 0 0 M

/-- A generic off-diagonal block matrix `[[0, B], [C, 0]]`. -/
def offdiag (B C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Idx Idx ℂ := fromBlocks 0 B C 0

theorem hprod_secK_schurEE (C q S : ℝ) :
    hprod (secK C 1 S) (schurEE q) = secK C q S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hprod_apply, secK, schurEE]
  all_goals ring

theorem hprod_secK_schurOO (C q S : ℝ) :
    hprod (secK C 1 S) (schurOO q) = secK C q S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hprod_apply, secK, schurOO]
  all_goals ring

/-- The filtered `Z₁` row is `K_e + K_o` with the folded Schur factors
(draft equation (7) block structure). -/
theorem filteredZ1 (Ce Se Co So qe qo u v x z : ℝ) :
    hprod (toC (evenZTable Ce Se Co So)) (toC (schur qe qo u v x z))
      = evenLift ((secK Ce qe Se).map Complex.ofReal)
        + oddLift ((secK Co qo So).map Complex.ofReal) := by
  rw [hprod_toC]
  simp only [evenZTable, schur]
  rw [hprod_fromBlocks, hprod_secK_schurEE, hprod_secK_schurOO,
    hprod_zero_left]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toC, evenLift, oddLift, fromBlocks, map_apply, hprod_apply]

/-- The filtered `Z₂` row is `K_e − K_o`. -/
theorem filteredZ2 (Ce Se Co So qe qo u v x z : ℝ) :
    hprod (toC (evenZ2Table Ce Se Co So)) (toC (schur qe qo u v x z))
      = evenLift ((secK Ce qe Se).map Complex.ofReal)
        - oddLift ((secK Co qo So).map Complex.ofReal) := by
  rw [hprod_toC]
  simp only [evenZ2Table, schur]
  rw [hprod_fromBlocks, hprod_secK_schurEE, hprod_neg_left, hprod_secK_schurOO,
    hprod_zero_left]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toC, evenLift, oddLift, fromBlocks, map_apply, hprod_apply]

/-! ## Sector squares and the corner product identities -/

/-- The square of the even-sector row is the scalar `k²` times the even sector
projection (draft equation (7): `K_e² = k_e² P_e`). -/
theorem evenLift_sq (Ce qe Se : ℝ) :
    (evenLift ((secK Ce qe Se).map Complex.ofReal))
      * (evenLift ((secK Ce qe Se).map Complex.ofReal))
      = ((secScale Ce qe Se : ℝ) : ℂ) • evenLift (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : ((secK Ce qe Se).map Complex.ofReal) * ((secK Ce qe Se).map Complex.ofReal)
      = (((secScale Ce qe Se) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, secK, secScale,
        Matrix.smul_apply, one_apply, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_pow, Complex.ofReal_neg]
    all_goals ring
  rw [evenLift, evenLift, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  rw [h, fromBlocks_smul]
  simp [evenLift]

/-- Draft equation (11), upper corner: `K_e · A = [[0, K•B], [0, 0]]` for a block
matrix `A = [[0, B], [C, 0]]`. -/
theorem evenLift_mul_offdiag (K : Matrix (Fin 2) (Fin 2) ℂ)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    evenLift K * offdiag B C = offdiag (K * B) 0 := by
  simp [evenLift, offdiag, fromBlocks_multiply]

/-- Draft equation (11), lower corner: `A · K_e = [[0, 0], [C•K, 0]]`. -/
theorem offdiag_mul_evenLift (K : Matrix (Fin 2) (Fin 2) ℂ)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    offdiag B C * evenLift K = offdiag 0 (C * K) := by
  simp [evenLift, offdiag, fromBlocks_multiply]

/-- The odd-sector corner identities: `K_o · A = [[0, 0], [K•C, 0]]`. -/
theorem oddLift_mul_offdiag (K : Matrix (Fin 2) (Fin 2) ℂ)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    oddLift K * offdiag B C = offdiag 0 (K * C) := by
  simp [oddLift, offdiag, fromBlocks_multiply]

/-- The odd-sector corner identities: `A · K_o = [[B•K, 0], [0, 0]]`. -/
theorem offdiag_mul_oddLift (K : Matrix (Fin 2) (Fin 2) ℂ)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    offdiag B C * oddLift K = offdiag (B * K) 0 := by
  simp [oddLift, offdiag, fromBlocks_multiply]

/-! ## The odd-span graph of draft (8) -/

/-- The two imaginary directions as two-by-two and four-by-four matrices. -/
def yPauli : Matrix (Fin 2) (Fin 2) ℂ := !![(0:ℂ), -Complex.I; Complex.I, 0]

/-- Even imaginary direction `Y_e = diag(Y, 0)`. -/
def yEven : Matrix Idx Idx ℂ := evenLift yPauli

/-- Odd imaginary direction `Y_o = diag(0, Y)`. -/
def yOdd : Matrix Idx Idx ℂ := oddLift yPauli

/-- Matrix units of the two-by-two sector coordinates. -/
def unitE (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p q => if p = i ∧ q = j then (1:ℂ) else 0

theorem unitE_apply (i j p q : Fin 2) :
    unitE i j p q = if p = i ∧ q = j then (1:ℂ) else 0 := rfl

/-- The one-row antisymmetric part: for any sector matrix `M`, the matrix
`(E_ij·M − (E_ij·M)ᵀ)` is a signed `(j, flip i)` entry of `M` times the real
rotation block. -/
theorem unitE_mul_sub_transpose (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    unitE i j * M - (unitE i j * M)ᵀ = ((if i = 0 then (1:ℂ) else -1)
      * M j (if i = 0 then 1 else 0)) •
      (!![(0:ℂ), (1:ℂ); (-(1:ℂ)), (0:ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext p q
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      Matrix.smul_apply]
  all_goals ring

/-- The one-column antisymmetric part. -/
theorem mul_unitE_sub_transpose (M : Matrix (Fin 2) (Fin 2) ℂ) (k l : Fin 2) :
    M * unitE k l - (M * unitE k l)ᵀ =
      ((if l = 0 then -(1:ℂ) else 1) * M (if l = 0 then 1 else 0) k) •
      (!![(0:ℂ), (1:ℂ); (-(1:ℂ)), (0:ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext p q
  fin_cases p <;> fin_cases q <;> fin_cases k <;> fin_cases l <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      Matrix.smul_apply]
  all_goals ring

/-- The lower-block graph map `F(B) = (J_o · (V⁻¹ ⊙ B)ᵀ · J_e) ⊙ Vᵀ` of draft
equation (8), under the draft's sector coordinates `J_e = Se•Z + Ce•X`,
`J_o = So•Z + Co•X`.  This is a consistent relabeling of the sector
coordinate planes (an `X ↔ Z` swap relative to the physical `R†XR` reading),
chosen so that the draft's combinations hold verbatim; see `r1_identity`
and `r2_identity`. -/
def graphLower (Ce Se Co So u v x z : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  hprod ((schurEO u v x z)ᵀ.map Complex.ofReal)
    (((secJup So Co).map Complex.ofReal)
      * (hprod ((schurEOInv u v x z).map Complex.ofReal) B)ᵀ
      * ((secJup Se Ce).map Complex.ofReal))

/-- The span element `A(B) = [[0, B], [F(B), 0]]` of draft equation (8). -/
def Agraph (Ce Se Co So u v x z : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix Idx Idx ℂ := offdiag B (graphLower Ce Se Co So u v x z B)

theorem fromBlocks_transpose {α : Type*} [CommRing α] {n m : Type*}
    (A : Matrix n n α) (D : Matrix m m α) :
    (fromBlocks A 0 0 D)ᵀ = fromBlocks Aᵀ 0 0 Dᵀ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [transpose_apply]

theorem fromBlocks_sub {α : Type*} [SubtractionMonoid α] {n m : Type*}
    (A A' : Matrix n n α) (D D' : Matrix m m α) :
    fromBlocks A 0 0 D - fromBlocks A' 0 0 D' = fromBlocks (A - A') 0 0 (D - D') := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.sub_apply]

theorem blocks_Y_split (ae ao : ℂ) :
    fromBlocks (ae • yPauli) 0 0 (ao • yPauli) = ae • yEven + ao • yOdd := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [yEven, yOdd, evenLift, oddLift, fromBlocks, Matrix.smul_apply]

/-- Products of span elements are block diagonal, with the two corners of
draft equation (11) at graph level. -/
theorem Agraph_mul (Ce Se Co So u v x z : ℝ) (B B' : Matrix (Fin 2) (Fin 2) ℂ) :
    Agraph Ce Se Co So u v x z B * Agraph Ce Se Co So u v x z B'
      = (fromBlocks (B * graphLower Ce Se Co So u v x z B') 0 0
          (graphLower Ce Se Co So u v x z B * B') : Matrix Idx Idx ℂ) := by
  simp [Agraph, offdiag, fromBlocks_multiply]

/-- The draft's commutator combination `C_{ij,kl} = (A(E_ij)A(E_kl) − ᵀ)/i`. -/
def cComb (Ce Se Co So u v x z : ℝ) (i j k l : Fin 2) : Matrix Idx Idx ℂ :=
  Complex.I⁻¹ • (Agraph Ce Se Co So u v x z (unitE i j)
    * Agraph Ce Se Co So u v x z (unitE k l)
    - (Agraph Ce Se Co So u v x z (unitE i j)
      * Agraph Ce Se Co So u v x z (unitE k l))ᵀ)

/-- Draft equation (12), span part: every `C_{ij,kl}` lies in the span of the
two imaginary directions, with explicit scalar coefficients (signed entries of
`F` at the matrix units). -/
theorem cComb_Y_line (Ce Se Co So u v x z : ℝ) (i j k l : Fin 2) :
    cComb Ce Se Co So u v x z i j k l
      = (((if i = 0 then (1:ℂ) else -1)
          * graphLower Ce Se Co So u v x z (unitE k l) j (if i = 0 then 1 else 0))) • yEven
        + (((if l = 0 then -(1:ℂ) else 1)
          * graphLower Ce Se Co So u v x z (unitE i j) (if l = 0 then 1 else 0) k)) • yOdd := by
  have h1 : Complex.I⁻¹ • (fromBlocks (unitE i j
        * graphLower Ce Se Co So u v x z (unitE k l)) 0 0
        (graphLower Ce Se Co So u v x z (unitE i j) * unitE k l)
      - (fromBlocks (unitE i j * graphLower Ce Se Co So u v x z (unitE k l)) 0 0
        (graphLower Ce Se Co So u v x z (unitE i j) * unitE k l))ᵀ)
      = fromBlocks ((((if i = 0 then (1:ℂ) else -1)
          * graphLower Ce Se Co So u v x z (unitE k l) j (if i = 0 then 1 else 0))) • yPauli) 0 0
        ((((if l = 0 then -(1:ℂ) else 1)
          * graphLower Ce Se Co So u v x z (unitE i j) (if l = 0 then 1 else 0) k)) • yPauli) := by
    rw [fromBlocks_transpose, fromBlocks_sub,
      unitE_mul_sub_transpose, mul_unitE_sub_transpose, fromBlocks_smul]
    ext p q
    rcases p with p | p <;> rcases q with q | q <;>
      simp [yPauli, Matrix.smul_apply, smul_smul, mul_comm, Complex.inv_I]
    all_goals ring
  unfold cComb
  rw [Agraph_mul Ce Se Co So u v x z (unitE i j) (unitE k l), h1, blocks_Y_split]

/-! ## The draft's `V`-cancelling combinations (13), first half -/

/-- The graph map at the four matrix units, in the draft's sector coordinates. -/
theorem graphLower_unit00 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    graphLower Ce Se Co So u v x z (unitE 0 0) =
      !![Complex.ofReal (So*Se), Complex.ofReal ((x/u)*(So*Ce));
         Complex.ofReal ((v/u)*(Co*Se)), Complex.ofReal ((z/u)*(Co*Ce))] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [graphLower, hprod_apply, unitE_apply, secJup, schurEO, schurEOInv,
      toC, map_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv, mul_boole]
  all_goals field_simp [Complex.ofReal_ne_zero, hu, hv, hx, hz]
  all_goals ring

theorem graphLower_unit01 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    graphLower Ce Se Co So u v x z (unitE 0 1) =
      !![Complex.ofReal ((u/v)*(Co*Se)), Complex.ofReal ((x/v)*(Co*Ce));
         Complex.ofReal (-(So*Se)), Complex.ofReal (-(z/v)*(So*Ce))] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [graphLower, hprod_apply, unitE_apply, secJup, schurEO, schurEOInv,
      toC, map_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv, mul_boole]
  all_goals field_simp [Complex.ofReal_ne_zero, hu, hv, hx, hz]
  all_goals ring

theorem graphLower_unit10 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    graphLower Ce Se Co So u v x z (unitE 1 0) =
      !![Complex.ofReal ((u/x)*(So*Ce)), Complex.ofReal (-(So*Se));
         Complex.ofReal ((v/x)*(Co*Ce)), Complex.ofReal (-(z/x)*(Co*Se))] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [graphLower, hprod_apply, unitE_apply, secJup, schurEO, schurEOInv,
      toC, map_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv, mul_boole]
  all_goals field_simp [Complex.ofReal_ne_zero, hu, hv, hx, hz]
  all_goals ring

theorem graphLower_unit11 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    graphLower Ce Se Co So u v x z (unitE 1 1) =
      !![Complex.ofReal ((u/z)*(Co*Ce)), Complex.ofReal (-(x/z)*(Co*Se));
         Complex.ofReal (-(v/z)*(So*Ce)), Complex.ofReal (So*Se)] := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [graphLower, hprod_apply, unitE_apply, secJup, schurEO, schurEOInv,
      toC, map_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv, mul_boole]
  all_goals field_simp [Complex.ofReal_ne_zero, hu, hv, hx, hz]
  all_goals ring

/-- Scalar bilinear combination lemma used to pair two `C`-lines. -/
theorem smul_comb (a b c d p q : ℂ) (X Y : Matrix Idx Idx ℂ) :
    p • (a • X + b • Y) - q • (c • X + d • Y)
      = (p*a - q*c) • X + (p*b - q*d) • Y := by
  module

/-- Draft equation (13), first line: `R₁ = (v·C_{00,01} − x·C_{11,10})/(v+x)`
equals `α·Y_e + b·Y_o` with `α = Ce·Co`, `b = Se·So`; stated in
multiply-out form. -/
theorem r1_identity (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    ((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 1
      - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 0
      = Complex.ofReal ((v + x) * (Ce * Co)) • yEven
        + Complex.ofReal ((v + x) * (Se * So)) • yOdd := by
  have e1 : graphLower Ce Se Co So u v x z (unitE 0 1) 0 1
      = Complex.ofReal ((x/v)*(Co*Ce)) := by
    rw [graphLower_unit01 Ce Se Co So u v x z hu hv hx hz]; simp
  have e2 : graphLower Ce Se Co So u v x z (unitE 0 0) 0 0
      = Complex.ofReal (So*Se) := by
    rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]; simp
  have e3 : graphLower Ce Se Co So u v x z (unitE 1 1) 1 1
      = Complex.ofReal (So*Se) := by
    rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]; simp
  have e4 : graphLower Ce Se Co So u v x z (unitE 1 0) 1 0
      = Complex.ofReal ((v/x)*(Co*Ce)) := by
    rw [graphLower_unit10 Ce Se Co So u v x z hu hv hx hz]; simp
  rw [cComb_Y_line Ce Se Co So u v x z 0 0 0 1,
    cComb_Y_line Ce Se Co So u v x z 1 1 1 0, smul_comb]
  norm_num
  rw [e1, e2, e3, e4]
  have hE : ((v : ℝ) : ℂ) * Complex.ofReal ((x/v)*(Co*Ce))
      + ((x : ℝ) : ℂ) * Complex.ofReal ((v/x)*(Co*Ce))
      = Complex.ofReal (v + x) * (Complex.ofReal Ce * Complex.ofReal Co) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
      Complex.ofReal_add]
    field_simp [Complex.ofReal_ne_zero, hv, hx] <;> ring
  have hO : ((v : ℝ) : ℂ) * Complex.ofReal (So*Se)
      + ((x : ℝ) : ℂ) * Complex.ofReal (So*Se)
      = Complex.ofReal (v + x) * (Complex.ofReal Se * Complex.ofReal So) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_add]
    field_simp [Complex.ofReal_ne_zero, hv, hx] <;> ring
  rw [hE, hO, Complex.ofReal_add]

/-- Draft equation (13), second line: `R₂ = (v·C_{01,11} − x·C_{10,00})/(v+x)`
equals `b·Y_e + α·Y_o`. -/
theorem r2_identity (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    ((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 1 1 1
      - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 0 0 0
      = Complex.ofReal ((v + x) * (Se * So)) • yEven
        + Complex.ofReal ((v + x) * (Ce * Co)) • yOdd := by
  have e1 : graphLower Ce Se Co So u v x z (unitE 1 1) 1 1
      = Complex.ofReal (So*Se) := by
    rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]; simp
  have e2 : graphLower Ce Se Co So u v x z (unitE 0 1) 0 1
      = Complex.ofReal ((x/v)*(Co*Ce)) := by
    rw [graphLower_unit01 Ce Se Co So u v x z hu hv hx hz]; simp
  have e3 : graphLower Ce Se Co So u v x z (unitE 0 0) 0 0
      = Complex.ofReal (So*Se) := by
    rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]; simp
  have e4 : graphLower Ce Se Co So u v x z (unitE 1 0) 1 0
      = Complex.ofReal ((v/x)*(Co*Ce)) := by
    rw [graphLower_unit10 Ce Se Co So u v x z hu hv hx hz]; simp
  rw [cComb_Y_line Ce Se Co So u v x z 0 1 1 1,
    cComb_Y_line Ce Se Co So u v x z 1 0 0 0, smul_comb]
  norm_num
  rw [e1, e2, e3, e4]
  have hE : ((v : ℝ) : ℂ) * Complex.ofReal (So*Se)
      + ((x : ℝ) : ℂ) * Complex.ofReal (So*Se)
      = Complex.ofReal (v + x) * (Complex.ofReal Se * Complex.ofReal So) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_add]
    field_simp [Complex.ofReal_ne_zero, hv, hx] <;> ring
  have hO : ((v : ℝ) : ℂ) * Complex.ofReal ((x/v)*(Co*Ce))
      + ((x : ℝ) : ℂ) * Complex.ofReal ((v/x)*(Co*Ce))
      = Complex.ofReal (v + x) * (Complex.ofReal Ce * Complex.ofReal Co) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
      Complex.ofReal_add]
    field_simp [Complex.ofReal_ne_zero, hv, hx] <;> ring
  rw [hE, hO, Complex.ofReal_add]

/-! ## Reconstruction of the two imaginary directions (14), nondegenerate case -/

theorem recon_scale_nonzero (v x Ce Se Co So : ℝ) (hvx : v + x ≠ 0)
    (hαβ : (Ce*Co)^2 ≠ (Se*So)^2) :
    Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mul_ne_zero hvx (sub_ne_zero_of_ne hαβ))

/-- The reconstruction identity of draft equation (14) in multiply-out form:
`α·R₁ − b·R₂ = (v+x)(α² − b²)·Y_e`, where the cross terms cancel because the
coefficient matrix is symmetric. -/
theorem y_reconstruction (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Complex.ofReal (Ce*Co) • (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 1
        - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 0)
      - Complex.ofReal (Se*So) • (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 1 1 1
        - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 0 0 0)
      = Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)) • yEven := by
  rw [r1_identity Ce Se Co So u v x z hu hv hx hz,
    r2_identity Ce Se Co So u v x z hu hv hx hz, smul_comb]
  have h2 : Complex.ofReal (Ce*Co) * Complex.ofReal ((v + x) * (Se*So))
      - Complex.ofReal (Se*So) * Complex.ofReal ((v + x) * (Ce*Co)) = 0 := by
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  have h1 : Complex.ofReal (Ce*Co) * Complex.ofReal ((v + x) * (Ce*Co))
      - Complex.ofReal (Se*So) * Complex.ofReal ((v + x) * (Se*So))
      = Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_pow]
    ring
  rw [h2, zero_smul, add_zero, h1]

/-- Nondegenerate inversion: when `α² ≠ b²` and `v + x ≠ 0`, the even
imaginary direction is an explicit rational combination of the two
`V`-cancelling pairs. -/
theorem yEven_inversion (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hvx : v + x ≠ 0) (hαβ : (Ce*Co)^2 ≠ (Se*So)^2) :
    yEven = (Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)))⁻¹ •
      (Complex.ofReal (Ce*Co) • (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 1
        - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 0)
      - Complex.ofReal (Se*So) • (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 1 1 1
        - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 0 0 0)) := by
  have hs := recon_scale_nonzero v x Ce Se Co So hvx hαβ
  have h1 : (Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)))⁻¹
      * Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)) = 1 :=
    inv_mul_cancel₀ hs
  rw [y_reconstruction Ce Se Co So u v x z hu hv hx hz, smul_smul, h1, one_smul]

/-- The odd-direction reconstruction identity. -/
theorem y_reconstruction_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Complex.ofReal (Ce*Co) • (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 1 1 1
        - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 0 0 0)
      - Complex.ofReal (Se*So) • (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 1
        - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 0)
      = Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)) • yOdd := by
  rw [r2_identity Ce Se Co So u v x z hu hv hx hz,
    r1_identity Ce Se Co So u v x z hu hv hx hz, smul_comb]
  have h2 : Complex.ofReal (Ce*Co) * Complex.ofReal ((v + x) * (Se*So))
      - Complex.ofReal (Se*So) * Complex.ofReal ((v + x) * (Ce*Co)) = 0 := by
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  have h1 : Complex.ofReal (Ce*Co) * Complex.ofReal ((v + x) * (Ce*Co))
      - Complex.ofReal (Se*So) * Complex.ofReal ((v + x) * (Se*So))
      = Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_pow]
    ring
  rw [h2, zero_smul, zero_add, h1]

/-- The odd direction analogously. -/
theorem yOdd_inversion (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hvx : v + x ≠ 0) (hαβ : (Ce*Co)^2 ≠ (Se*So)^2) :
    yOdd = (Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)))⁻¹ •
      (Complex.ofReal (Ce*Co) • (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 1 1 1
        - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 0 0 0)
      - Complex.ofReal (Se*So) • (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 1
        - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 0)) := by
  have hs := recon_scale_nonzero v x Ce Se Co So hvx hαβ
  have h1 : (Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)))⁻¹
      * Complex.ofReal ((v + x) * ((Ce*Co)^2 - (Se*So)^2)) = 1 :=
    inv_mul_cancel₀ hs
  rw [y_reconstruction_odd Ce Se Co So u v x z hu hv hx hz, smul_smul, h1, one_smul]

/-- Scalar bilinear combination lemma, plus version. -/
theorem smul_comb_pos (a b c d p q : ℂ) (X Y : Matrix Idx Idx ℂ) :
    p • (a • X + b • Y) + q • (c • X + d • Y)
      = (p*a + q*c) • X + (p*b + q*d) • Y := by
  module

/-- Draft equation (13), third line: `T₁ = (u·C_{00,00} + z·C_{11,11})/(v+x)`
equals `c·Y_e − d·Y_o` with `c = Ce·So`, `d = Co·Se`; stated in
multiply-out form. -/
theorem t1_identity (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    ((u : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 0
      + ((z : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 1
      = Complex.ofReal ((v + x) * (Ce * So)) • yEven
        + Complex.ofReal (-((v + x) * (Co * Se))) • yOdd := by
  have e1 : graphLower Ce Se Co So u v x z (unitE 0 0) 0 1
      = Complex.ofReal ((x/u)*(So*Ce)) := by
    rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]; simp
  have e2 : graphLower Ce Se Co So u v x z (unitE 0 0) 1 0
      = Complex.ofReal ((v/u)*(Co*Se)) := by
    rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]; simp
  have e3 : graphLower Ce Se Co So u v x z (unitE 1 1) 1 0
      = Complex.ofReal (-(v/z)*(So*Ce)) := by
    rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]; simp
  have e4 : graphLower Ce Se Co So u v x z (unitE 1 1) 0 1
      = Complex.ofReal (-(x/z)*(Co*Se)) := by
    rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]; simp
  rw [cComb_Y_line Ce Se Co So u v x z 0 0 0 0,
    cComb_Y_line Ce Se Co So u v x z 1 1 1 1, smul_comb_pos]
  norm_num
  rw [e1, e2, e3, e4]
  have hE : ((u : ℝ) : ℂ) * Complex.ofReal ((x/u)*(So*Ce))
      + -(((z : ℝ) : ℂ) * Complex.ofReal (-(v/z)*(So*Ce)))
      = (Complex.ofReal v + Complex.ofReal x)
        * (Complex.ofReal Ce * Complex.ofReal So) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_neg]
    field_simp [Complex.ofReal_ne_zero, hu, hv, hx, hz] <;> ring
  have hO : -(((u : ℝ) : ℂ) * Complex.ofReal ((v/u)*(Co*Se)))
      + ((z : ℝ) : ℂ) * Complex.ofReal (-(x/z)*(Co*Se))
      = -((Complex.ofReal v + Complex.ofReal x)
        * (Complex.ofReal Co * Complex.ofReal Se)) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_neg]
    field_simp [Complex.ofReal_ne_zero, hu, hv, hx, hz] <;> ring
  rw [hE, hO, neg_smul]

/-- Draft equation (13), fourth line: `T₂ = (uz/(u+z))·(C_{00,11}/x +
C_{11,00}/v)` equals `-d·Y_e + c·Y_o`; stated in multiply-out form. -/
theorem t2_identity (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    (((u*z/x : ℝ) : ℂ)) • cComb Ce Se Co So u v x z 0 0 1 1
      + (((u*z/v : ℝ) : ℂ)) • cComb Ce Se Co So u v x z 1 1 0 0
      = Complex.ofReal (-((u + z) * (Co * Se))) • yEven
        + Complex.ofReal ((u + z) * (Ce * So)) • yOdd := by
  have e1 : graphLower Ce Se Co So u v x z (unitE 1 1) 0 1
      = Complex.ofReal (-(x/z)*(Co*Se)) := by
    rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]; simp
  have e2 : graphLower Ce Se Co So u v x z (unitE 0 0) 0 1
      = Complex.ofReal ((x/u)*(So*Ce)) := by
    rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]; simp
  have e3 : graphLower Ce Se Co So u v x z (unitE 1 1) 1 0
      = Complex.ofReal (-(v/z)*(So*Ce)) := by
    rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]; simp
  have e4 : graphLower Ce Se Co So u v x z (unitE 0 0) 1 0
      = Complex.ofReal ((v/u)*(Co*Se)) := by
    rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]; simp
  rw [cComb_Y_line Ce Se Co So u v x z 0 0 1 1,
    cComb_Y_line Ce Se Co So u v x z 1 1 0 0, smul_comb_pos]
  norm_num
  rw [e1, e2, e3, e4]
  have hE : ((u : ℝ) : ℂ) * ((z : ℝ) : ℂ) / ((x : ℝ) : ℂ)
      * Complex.ofReal (-(x/z)*(Co*Se))
      + -(((u : ℝ) : ℂ) * ((z : ℝ) : ℂ) / ((v : ℝ) : ℂ)
        * Complex.ofReal ((v/u)*(Co*Se)))
      = -((Complex.ofReal u + Complex.ofReal z)
        * (Complex.ofReal Co * Complex.ofReal Se)) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_neg]
    field_simp [Complex.ofReal_ne_zero, hu, hv, hx, hz] <;> ring
  have hO : ((u : ℝ) : ℂ) * ((z : ℝ) : ℂ) / ((x : ℝ) : ℂ)
      * Complex.ofReal ((x/u)*(So*Ce))
      + -(((u : ℝ) : ℂ) * ((z : ℝ) : ℂ) / ((v : ℝ) : ℂ)
        * Complex.ofReal (-(v/z)*(So*Ce)))
      = (Complex.ofReal u + Complex.ofReal z)
        * (Complex.ofReal Ce * Complex.ofReal So) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_neg]
    field_simp [Complex.ofReal_ne_zero, hu, hv, hx, hz] <;> ring
  rw [hE, hO, neg_smul]

/-- Coefficient mass of one `V`-cancelling pair over the two `C`'s: exactly one
when both cross entries are positive. -/
theorem pair_coefficient_mass (v x : ℝ) (hv : 0 < v) (hx : 0 < x) :
    |v/(v+x)| + |x/(v+x)| = 1 := by
  have hpos : 0 < v + x := by positivity
  rw [abs_of_pos (by positivity : (0:ℝ) < v/(v+x)),
    abs_of_pos (by positivity : (0:ℝ) < x/(v+x))]
  field_simp

/-! ## The unconditional four-pair reconstruction (14) and its mass bounds -/

/-- Dividing a coerced product by its own coerced factor: the normalized
combinations of draft (13) divide identities whose right-hand coefficients
are single coercions `↑(s·K)`, so after `smul_smul` the scalar to cancel is
`↑s⁻¹ * ↑(s·K)`, not `a⁻¹ * a`. -/
theorem ofReal_div_cancel (s K : ℝ) (hs : s ≠ 0) :
    (Complex.ofReal s)⁻¹ * Complex.ofReal (s * K) = Complex.ofReal K := by
  have hpm : Complex.ofReal (s * K) = Complex.ofReal s * Complex.ofReal K :=
    Complex.ofReal_mul s K
  rw [hpm, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs)]

/-- The signed variant used by the `T`-combinations of draft (13). -/
theorem ofReal_div_cancel_neg (s K : ℝ) (hs : s ≠ 0) :
    (Complex.ofReal s)⁻¹ * Complex.ofReal (-(s * K)) = Complex.ofReal (-K) := by
  have hpm : Complex.ofReal (-(s * K))
      = Complex.ofReal s * Complex.ofReal (-K) := by
    rw [show Complex.ofReal (-(s * K)) = -(Complex.ofReal (s * K)) from
        Complex.ofReal_neg (s * K),
      Complex.ofReal_mul s K, Complex.ofReal_neg K, mul_neg]
  rw [hpm, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs)]

/-- Draft equation (13), first line, normalized: `R₁' = (v·C_{00,01} −
x·C_{11,10})/(v+x) = α·Y_e + b·Y_o` with `α = Ce·Co`, `b = Se·So`. -/
theorem r1_normalized (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) (hvx : v + x ≠ 0) :
    (Complex.ofReal (v + x))⁻¹ • (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 1
        - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 0)
      = (Complex.ofReal (Ce * Co)) • yEven + (Complex.ofReal (Se * So)) • yOdd := by
  rw [r1_identity Ce Se Co So u v x z hu hv hx hz]
  simp only [smul_add, smul_smul]
  rw [ofReal_div_cancel (v + x) (Ce * Co) hvx, ofReal_div_cancel (v + x) (Se * So) hvx]

/-- Draft equation (13), second line, normalized: `R₂' = b·Y_e + α·Y_o`. -/
theorem r2_normalized (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) (hvx : v + x ≠ 0) :
    (Complex.ofReal (v + x))⁻¹ • (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 1 1 1
        - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 0 0 0)
      = (Complex.ofReal (Se * So)) • yEven + (Complex.ofReal (Ce * Co)) • yOdd := by
  rw [r2_identity Ce Se Co So u v x z hu hv hx hz]
  simp only [smul_add, smul_smul]
  rw [ofReal_div_cancel (v + x) (Se * So) hvx, ofReal_div_cancel (v + x) (Ce * Co) hvx]

/-- Draft equation (13), third line, normalized: `T₁' = (u·C_{00,00} +
z·C_{11,11})/(v+x) = c·Y_e − d·Y_o` with `c = Ce·So`, `d = Co·Se`; the minus
is carried by the coerced coefficient `↑(−(Co·Se))`. -/
theorem t1_normalized (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) (hvx : v + x ≠ 0) :
    (Complex.ofReal (v + x))⁻¹ • (((u : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 0
        + ((z : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 1)
      = (Complex.ofReal (Ce * So)) • yEven + Complex.ofReal (-(Co * Se)) • yOdd := by
  rw [t1_identity Ce Se Co So u v x z hu hv hx hz]
  simp only [smul_add, smul_smul]
  rw [ofReal_div_cancel (v + x) (Ce * So) hvx,
    ofReal_div_cancel_neg (v + x) (Co * Se) hvx]

/-- Draft equation (13), fourth line, normalized: `T₂' = (uz/(u+z))·
(C_{00,11}/x + C_{11,00}/v) = −d·Y_e + c·Y_o`. -/
theorem t2_normalized (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) (huz : u + z ≠ 0) :
    (Complex.ofReal (u + z))⁻¹ • ((((u * z / x : ℝ) : ℂ)) • cComb Ce Se Co So u v x z 0 0 1 1
        + (((u * z / v : ℝ) : ℂ)) • cComb Ce Se Co So u v x z 1 1 0 0)
      = Complex.ofReal (-(Co * Se)) • yEven + (Complex.ofReal (Ce * So)) • yOdd := by
  rw [t2_identity Ce Se Co So u v x z hu hv hx hz]
  simp only [smul_add, smul_smul]
  rw [ofReal_div_cancel_neg (u + z) (Co * Se) huz,
    ofReal_div_cancel (u + z) (Ce * So) huz]

/-- Scalar four-term combination lemma, all-plus version. -/
theorem smul_comb4 (a1 a2 a3 a4 b1 b2 b3 b4 p1 p2 p3 p4 : ℂ)
    (X Y : Matrix Idx Idx ℂ) :
    p1 • (a1 • X + b1 • Y) + p2 • (a2 • X + b2 • Y)
      + p3 • (a3 • X + b3 • Y) + p4 • (a4 • X + b4 • Y)
      = (p1*a1 + p2*a2 + p3*a3 + p4*a4) • X
        + (p1*b1 + p2*b2 + p3*b3 + p4*b4) • Y := by
  module

/-- The Pythagorean coefficient collapse of draft (14), coerced form:
`α² + b² + c² + d² = (Ce² + Se²)(Co² + So²) = 1`. -/
theorem pythagorean_coefficients (Ce Se Co So : ℝ)
    (hp1 : Ce^2 + Se^2 = 1) (hp2 : Co^2 + So^2 = 1) :
    Complex.ofReal (Ce*Co) ^ 2 + Complex.ofReal (Se*So) ^ 2
      + Complex.ofReal (Ce*So) ^ 2 + Complex.ofReal (Co*Se) ^ 2 = 1 := by
  have hreal : (Ce*Co)^2 + (Se*So)^2 + (Ce*So)^2 + (Co*Se)^2 = 1 := by
    calc (Ce*Co)^2 + (Se*So)^2 + (Ce*So)^2 + (Co*Se)^2
        = (Ce^2+Se^2)*(Co^2+So^2) := by ring
      _ = 1*1 := by rw [hp1, hp2]
      _ = 1 := by ring
  have h := congrArg Complex.ofReal hreal
  simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one] at h
  exact h

/-- The cross coefficient identity `α·b = c·d` of draft (14), coerced form
(both products are `Ce·Co·Se·So`). -/
theorem cross_coefficients (Ce Se Co So : ℝ) :
    Complex.ofReal (Ce*Co) * Complex.ofReal (Se*So)
      = Complex.ofReal (Ce*So) * Complex.ofReal (Co*Se) := by
  simp only [← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (by ring)

/-- Draft equation (14), even direction, unconditional: with the two sector
double-angle normalizations `Ce² + Se² = 1` and `Co² + So² = 1` (and no
nondegeneracy assumption of any kind), the four normalized combinations of
(13) recombine exactly into `Y_e`:
`Y_e = α·R₁' + b·R₂' + c·T₁' − d·T₂'`. -/
theorem yEven_unconditional_reconstruction (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hvx : v + x ≠ 0) (huz : u + z ≠ 0)
    (hp1 : Ce^2 + Se^2 = 1) (hp2 : Co^2 + So^2 = 1) :
    (Complex.ofReal (Ce * Co)) • ((Complex.ofReal (v + x))⁻¹ •
        (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 1
          - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 0))
      + (Complex.ofReal (Se * So)) • ((Complex.ofReal (v + x))⁻¹ •
        (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 1 1 1
          - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 0 0 0))
      + (Complex.ofReal (Ce * So)) • ((Complex.ofReal (v + x))⁻¹ •
        (((u : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 0
          + ((z : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 1))
      - (Complex.ofReal (Co * Se)) • ((Complex.ofReal (u + z))⁻¹ •
        ((((u * z / x : ℝ) : ℂ)) • cComb Ce Se Co So u v x z 0 0 1 1
          + (((u * z / v : ℝ) : ℂ)) • cComb Ce Se Co So u v x z 1 1 0 0))
      = yEven := by
  rw [r1_normalized Ce Se Co So u v x z hu hv hx hz hvx,
    r2_normalized Ce Se Co So u v x z hu hv hx hz hvx,
    t1_normalized Ce Se Co So u v x z hu hv hx hz hvx,
    t2_normalized Ce Se Co So u v x z hu hv hx hz huz,
    sub_eq_add_neg, ← neg_smul, smul_comb4]
  simp only [Complex.ofReal_neg]
  have final : ∀ E O : ℂ, E = 1 → O = 0 → E • yEven + O • yOdd = yEven := by
    intro E O hE hO
    rw [hE, hO, one_smul, zero_smul, add_zero]
  exact final _ _ (by linear_combination pythagorean_coefficients Ce Se Co So hp1 hp2)
    (by linear_combination 2 * cross_coefficients Ce Se Co So)

/-- Draft equation (14), odd direction, unconditional:
`Y_o = b·R₁' + α·R₂' − d·T₁' + c·T₂'`. -/
theorem yOdd_unconditional_reconstruction (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hvx : v + x ≠ 0) (huz : u + z ≠ 0)
    (hp1 : Ce^2 + Se^2 = 1) (hp2 : Co^2 + So^2 = 1) :
    (Complex.ofReal (Se * So)) • ((Complex.ofReal (v + x))⁻¹ •
        (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 1
          - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 0))
      + (Complex.ofReal (Ce * Co)) • ((Complex.ofReal (v + x))⁻¹ •
        (((v : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 1 1 1
          - ((x : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 0 0 0))
      - (Complex.ofReal (Co * Se)) • ((Complex.ofReal (v + x))⁻¹ •
        (((u : ℝ) : ℂ) • cComb Ce Se Co So u v x z 0 0 0 0
          + ((z : ℝ) : ℂ) • cComb Ce Se Co So u v x z 1 1 1 1))
      + (Complex.ofReal (Ce * So)) • ((Complex.ofReal (u + z))⁻¹ •
        ((((u * z / x : ℝ) : ℂ)) • cComb Ce Se Co So u v x z 0 0 1 1
          + (((u * z / v : ℝ) : ℂ)) • cComb Ce Se Co So u v x z 1 1 0 0))
      = yOdd := by
  rw [r1_normalized Ce Se Co So u v x z hu hv hx hz hvx,
    r2_normalized Ce Se Co So u v x z hu hv hx hz hvx,
    t1_normalized Ce Se Co So u v x z hu hv hx hz hvx,
    t2_normalized Ce Se Co So u v x z hu hv hx hz huz,
    sub_eq_add_neg, ← neg_smul, smul_comb4]
  simp only [Complex.ofReal_neg]
  have final : ∀ E O : ℂ, E = 0 → O = 1 → E • yEven + O • yOdd = yOdd := by
    intro E O hE hO
    rw [hE, hO, zero_smul, one_smul, zero_add]
  exact final _ _ (by linear_combination 2 * cross_coefficients Ce Se Co So)
    (by linear_combination pythagorean_coefficients Ce Se Co So hp1 hp2)

/-- Draft equation (14), coefficient mass: the eight real coefficients of
the `C`-expansion of the unconditional reconstruction of `Y_e` (the
coefficients by which `yEven_unconditional_reconstruction` multiplies the
eight `C`-words after expanding the four normalized combinations) have
absolute-value sum at most `8m⁻³` on the parameter box `0 < m ≤ u, v, x,
z ≤ 1`.  The `hvx`/`huz` hypotheses mirror the reconstruction theorem; the
bound itself only uses the box. -/
theorem yEven_mass_bound (m Ce Se Co So u v x z : ℝ)
    (hm : 0 < m) (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (_hv1 : v ≤ 1) (_hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce^2 + Se^2 = 1) (hp2 : Co^2 + So^2 = 1)
    (_hvx : v + x ≠ 0) (_huz : u + z ≠ 0) :
    |(Ce*Co) * (v/(v+x))| + |(Ce*Co) * (x/(v+x))|
      + (|(Se*So) * (v/(v+x))| + |(Se*So) * (x/(v+x))|
      + (|(Ce*So) * (u/(v+x))| + |(Ce*So) * (z/(v+x))|
      + (|(Co*Se) * (u*z/((u+z)*x))| + |(Co*Se) * (u*z/((u+z)*v))|))) ≤ 8 / m^3 := by
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hxp : 0 < x := lt_of_lt_of_le hm hmx
  have hzp : 0 < z := lt_of_lt_of_le hm hmz
  have hvxp : 0 < v + x := by linarith
  have huzp : 0 < u + z := by linarith
  have hm1 : m ≤ 1 := le_trans hmu hu1
  -- each mixing coefficient has magnitude at most one (Pythagorean collapse)
  have key : (Ce*Co)^2 + (Se*So)^2 + (Ce*So)^2 + (Co*Se)^2 = 1 := by
    calc (Ce*Co)^2 + (Se*So)^2 + (Ce*So)^2 + (Co*Se)^2
        = (Ce^2+Se^2)*(Co^2+So^2) := by ring
      _ = 1*1 := by rw [hp1, hp2]
      _ = 1 := by ring
  have abs1 : ∀ r : ℝ, r^2 ≤ 1 → |r| ≤ 1 := by
    intro r hr
    have f1 : (r+1)^2 = r^2 + 2*r + 1 := by ring
    have f2 : (r-1)^2 = r^2 - 2*r + 1 := by ring
    exact abs_le.mpr ⟨by linarith [f1, sq_nonneg (r+1), hr],
      by linarith [f2, sq_nonneg (r-1), hr]⟩
  have hα : |Ce*Co| ≤ 1 := abs1 _ (by
    linarith [key, sq_nonneg (Se*So), sq_nonneg (Ce*So), sq_nonneg (Co*Se)])
  have hβ : |Se*So| ≤ 1 := abs1 _ (by
    linarith [key, sq_nonneg (Ce*Co), sq_nonneg (Ce*So), sq_nonneg (Co*Se)])
  have hc : |Ce*So| ≤ 1 := abs1 _ (by
    linarith [key, sq_nonneg (Ce*Co), sq_nonneg (Se*So), sq_nonneg (Co*Se)])
  have hd : |Co*Se| ≤ 1 := abs1 _ (by
    linarith [key, sq_nonneg (Ce*Co), sq_nonneg (Se*So), sq_nonneg (Ce*So)])
  -- the three pair masses and the R-pair identity
  have hR : |v/(v+x)| + |x/(v+x)| = 1 := pair_coefficient_mass v x hvp hxp
  have hT1 : |u/(v+x)| + |z/(v+x)| ≤ 1/m := by
    rw [abs_of_pos (div_pos hup hvxp), abs_of_pos (div_pos hzp hvxp), ← add_div,
      div_le_div_iff₀ hvxp hm]
    nlinarith [hmu, hmz, hmv, hmx, hu1, hz1, hm]
  have h2uz : 2*(u*z) ≤ u + z := by
    have f1 : u*z ≤ u := by nlinarith [hz1, hup]
    have f2 : u*z ≤ z := by nlinarith [hu1, hzp]
    linarith
  have hT2a : u*z/((u+z)*x) ≤ 1/(2*m) := by
    rw [div_le_div_iff₀ (mul_pos huzp hxp) (mul_pos two_pos hm)]
    nlinarith [h2uz, hmx, huzp.le, hm]
  have hT2b : u*z/((u+z)*v) ≤ 1/(2*m) := by
    rw [div_le_div_iff₀ (mul_pos huzp hvp) (mul_pos two_pos hm)]
    nlinarith [h2uz, hmv, huzp.le, hm]
  have hT2 : |u*z/((u+z)*x)| + |u*z/((u+z)*v)| ≤ 1/m := by
    rw [abs_of_pos (div_pos (mul_pos hup hzp) (mul_pos huzp hxp)),
      abs_of_pos (div_pos (mul_pos hup hzp) (mul_pos huzp hvp))]
    have hhalf : (1:ℝ)/(2*m) + 1/(2*m) = 1/m := by
      field_simp [hm.ne'] <;> ring
    linarith
  -- regroup the eight terms into the four pair masses
  have g1 : |(Ce*Co) * (v/(v+x))| + |(Ce*Co) * (x/(v+x))| = |Ce*Co| := by
    rw [show |(Ce*Co) * (v/(v+x))| = |Ce*Co| * |v/(v+x)| from abs_mul _ _,
      show |(Ce*Co) * (x/(v+x))| = |Ce*Co| * |x/(v+x)| from abs_mul _ _,
      ← mul_add, hR, mul_one]
  have g2 : |(Se*So) * (v/(v+x))| + |(Se*So) * (x/(v+x))| = |Se*So| := by
    rw [show |(Se*So) * (v/(v+x))| = |Se*So| * |v/(v+x)| from abs_mul _ _,
      show |(Se*So) * (x/(v+x))| = |Se*So| * |x/(v+x)| from abs_mul _ _,
      ← mul_add, hR, mul_one]
  have g3 : |(Ce*So) * (u/(v+x))| + |(Ce*So) * (z/(v+x))|
      = |Ce*So| * (|u/(v+x)| + |z/(v+x)|) := by
    rw [show |(Ce*So) * (u/(v+x))| = |Ce*So| * |u/(v+x)| from abs_mul _ _,
      show |(Ce*So) * (z/(v+x))| = |Ce*So| * |z/(v+x)| from abs_mul _ _,
      ← mul_add]
  have g4 : |(Co*Se) * (u*z/((u+z)*x))| + |(Co*Se) * (u*z/((u+z)*v))|
      = |Co*Se| * (|u*z/((u+z)*x)| + |u*z/((u+z)*v)|) := by
    rw [show |(Co*Se) * (u*z/((u+z)*x))| = |Co*Se| * |u*z/((u+z)*x)| from abs_mul _ _,
      show |(Co*Se) * (u*z/((u+z)*v))| = |Co*Se| * |u*z/((u+z)*v)| from abs_mul _ _,
      ← mul_add]
  have b3 : |Ce*So| * (|u/(v+x)| + |z/(v+x)|) ≤ 1 * (1/m) :=
    mul_le_mul hc hT1 (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
  have b4 : |Co*Se| * (|u*z/((u+z)*x)| + |u*z/((u+z)*v)|) ≤ 1 * (1/m) :=
    mul_le_mul hd hT2 (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
  have hfin : (1:ℝ) + (1 + (1 * (1/m) + 1 * (1/m))) ≤ 8 / m^3 := by
    have h03 : 0 < m^3 := pow_pos hm 3
    have hm2 : m^2 ≤ 1 := by
      have h : m * m ≤ 1 * 1 := mul_le_mul hm1 hm1 hm.le zero_le_one
      rw [show m * m = m ^ 2 from by ring, show (1:ℝ) * 1 = 1 from by ring] at h
      exact h
    have hm3 : m^3 ≤ 1 := by
      have h : m^2 * m ≤ 1 * 1 := mul_le_mul hm2 hm1 hm.le zero_le_one
      rw [show m^2 * m = m ^ 3 from by ring, show (1:ℝ) * 1 = 1 from by ring] at h
      exact h
    rw [le_div_iff₀ h03]
    have e5 : ((1:ℝ) + (1 + (1 * (1/m) + 1 * (1/m)))) * m^3 = 2*m^3 + 2*m^2 := by
      field_simp [hm.ne'] <;> ring
    rw [e5]
    linarith
  rw [g1, g2, g3, g4]
  linarith [hα, hβ, b3, b4, hfin]

/-- Draft equation (14), coefficient mass, odd direction: the eight real
coefficients of the `C`-expansion of the unconditional reconstruction of
`Y_o` (the coefficients by which `yOdd_unconditional_reconstruction`
multiplies the eight `C`-words: `b·v/(v+x)`, `b·x/(v+x)`, `α·v/(v+x)`,
`α·x/(v+x)`, `d·u/(v+x)`, `d·z/(v+x)`, `c·uz/((u+z)x)`, `c·uz/((u+z)v)`)
have absolute-value sum at most `8m⁻³` on the same parameter box.  The four
pair masses are those of `yEven_mass_bound` with the roles of the four
mixing coefficients permuted, so the identical assembly gives the identical
bound. -/
theorem yOdd_mass_bound (m Ce Se Co So u v x z : ℝ)
    (hm : 0 < m) (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (_hv1 : v ≤ 1) (_hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce^2 + Se^2 = 1) (hp2 : Co^2 + So^2 = 1)
    (_hvx : v + x ≠ 0) (_huz : u + z ≠ 0) :
    |(Se*So) * (v/(v+x))| + |(Se*So) * (x/(v+x))|
      + (|(Ce*Co) * (v/(v+x))| + |(Ce*Co) * (x/(v+x))|
      + (|(Co*Se) * (u/(v+x))| + |(Co*Se) * (z/(v+x))|
      + (|(Ce*So) * (u*z/((u+z)*x))| + |(Ce*So) * (u*z/((u+z)*v))|))) ≤ 8 / m^3 := by
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hxp : 0 < x := lt_of_lt_of_le hm hmx
  have hzp : 0 < z := lt_of_lt_of_le hm hmz
  have hvxp : 0 < v + x := by linarith
  have huzp : 0 < u + z := by linarith
  have hm1 : m ≤ 1 := le_trans hmu hu1
  -- each mixing coefficient has magnitude at most one (Pythagorean collapse)
  have key : (Ce*Co)^2 + (Se*So)^2 + (Ce*So)^2 + (Co*Se)^2 = 1 := by
    calc (Ce*Co)^2 + (Se*So)^2 + (Ce*So)^2 + (Co*Se)^2
        = (Ce^2+Se^2)*(Co^2+So^2) := by ring
      _ = 1*1 := by rw [hp1, hp2]
      _ = 1 := by ring
  have abs1 : ∀ r : ℝ, r^2 ≤ 1 → |r| ≤ 1 := by
    intro r hr
    have f1 : (r+1)^2 = r^2 + 2*r + 1 := by ring
    have f2 : (r-1)^2 = r^2 - 2*r + 1 := by ring
    exact abs_le.mpr ⟨by linarith [f1, sq_nonneg (r+1), hr],
      by linarith [f2, sq_nonneg (r-1), hr]⟩
  have hα : |Ce*Co| ≤ 1 := abs1 _ (by
    linarith [key, sq_nonneg (Se*So), sq_nonneg (Ce*So), sq_nonneg (Co*Se)])
  have hβ : |Se*So| ≤ 1 := abs1 _ (by
    linarith [key, sq_nonneg (Ce*Co), sq_nonneg (Ce*So), sq_nonneg (Co*Se)])
  have hc : |Ce*So| ≤ 1 := abs1 _ (by
    linarith [key, sq_nonneg (Ce*Co), sq_nonneg (Se*So), sq_nonneg (Co*Se)])
  have hd : |Co*Se| ≤ 1 := abs1 _ (by
    linarith [key, sq_nonneg (Ce*Co), sq_nonneg (Se*So), sq_nonneg (Ce*So)])
  -- the three pair masses and the R-pair identity
  have hR : |v/(v+x)| + |x/(v+x)| = 1 := pair_coefficient_mass v x hvp hxp
  have hT1 : |u/(v+x)| + |z/(v+x)| ≤ 1/m := by
    rw [abs_of_pos (div_pos hup hvxp), abs_of_pos (div_pos hzp hvxp), ← add_div,
      div_le_div_iff₀ hvxp hm]
    nlinarith [hmu, hmz, hmv, hmx, hu1, hz1, hm]
  have h2uz : 2*(u*z) ≤ u + z := by
    have f1 : u*z ≤ u := by nlinarith [hz1, hup]
    have f2 : u*z ≤ z := by nlinarith [hu1, hzp]
    linarith
  have hT2a : u*z/((u+z)*x) ≤ 1/(2*m) := by
    rw [div_le_div_iff₀ (mul_pos huzp hxp) (mul_pos two_pos hm)]
    nlinarith [h2uz, hmx, huzp.le, hm]
  have hT2b : u*z/((u+z)*v) ≤ 1/(2*m) := by
    rw [div_le_div_iff₀ (mul_pos huzp hvp) (mul_pos two_pos hm)]
    nlinarith [h2uz, hmv, huzp.le, hm]
  have hT2 : |u*z/((u+z)*x)| + |u*z/((u+z)*v)| ≤ 1/m := by
    rw [abs_of_pos (div_pos (mul_pos hup hzp) (mul_pos huzp hxp)),
      abs_of_pos (div_pos (mul_pos hup hzp) (mul_pos huzp hvp))]
    have hhalf : (1:ℝ)/(2*m) + 1/(2*m) = 1/m := by
      field_simp [hm.ne'] <;> ring
    linarith
  -- regroup the eight terms into the four pair masses
  have g1 : |(Se*So) * (v/(v+x))| + |(Se*So) * (x/(v+x))| = |Se*So| := by
    rw [show |(Se*So) * (v/(v+x))| = |Se*So| * |v/(v+x)| from abs_mul _ _,
      show |(Se*So) * (x/(v+x))| = |Se*So| * |x/(v+x)| from abs_mul _ _,
      ← mul_add, hR, mul_one]
  have g2 : |(Ce*Co) * (v/(v+x))| + |(Ce*Co) * (x/(v+x))| = |Ce*Co| := by
    rw [show |(Ce*Co) * (v/(v+x))| = |Ce*Co| * |v/(v+x)| from abs_mul _ _,
      show |(Ce*Co) * (x/(v+x))| = |Ce*Co| * |x/(v+x)| from abs_mul _ _,
      ← mul_add, hR, mul_one]
  have g3 : |(Co*Se) * (u/(v+x))| + |(Co*Se) * (z/(v+x))|
      = |Co*Se| * (|u/(v+x)| + |z/(v+x)|) := by
    rw [show |(Co*Se) * (u/(v+x))| = |Co*Se| * |u/(v+x)| from abs_mul _ _,
      show |(Co*Se) * (z/(v+x))| = |Co*Se| * |z/(v+x)| from abs_mul _ _,
      ← mul_add]
  have g4 : |(Ce*So) * (u*z/((u+z)*x))| + |(Ce*So) * (u*z/((u+z)*v))|
      = |Ce*So| * (|u*z/((u+z)*x)| + |u*z/((u+z)*v)|) := by
    rw [show |(Ce*So) * (u*z/((u+z)*x))| = |Ce*So| * |u*z/((u+z)*x)| from abs_mul _ _,
      show |(Ce*So) * (u*z/((u+z)*v))| = |Ce*So| * |u*z/((u+z)*v)| from abs_mul _ _,
      ← mul_add]
  have b3 : |Co*Se| * (|u/(v+x)| + |z/(v+x)|) ≤ 1 * (1/m) :=
    mul_le_mul hd hT1 (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
  have b4 : |Ce*So| * (|u*z/((u+z)*x)| + |u*z/((u+z)*v)|) ≤ 1 * (1/m) :=
    mul_le_mul hc hT2 (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
  have hfin : (1:ℝ) + (1 + (1 * (1/m) + 1 * (1/m))) ≤ 8 / m^3 := by
    have h03 : 0 < m^3 := pow_pos hm 3
    have hm2 : m^2 ≤ 1 := by
      have h : m * m ≤ 1 * 1 := mul_le_mul hm1 hm1 hm.le zero_le_one
      rw [show m * m = m ^ 2 from by ring, show (1:ℝ) * 1 = 1 from by ring] at h
      exact h
    have hm3 : m^3 ≤ 1 := by
      have h : m^2 * m ≤ 1 * 1 := mul_le_mul hm2 hm1 hm.le zero_le_one
      rw [show m^2 * m = m ^ 3 from by ring, show (1:ℝ) * 1 = 1 from by ring] at h
      exact h
    rw [le_div_iff₀ h03]
    have e5 : ((1:ℝ) + (1 + (1 * (1/m) + 1 * (1/m)))) * m^3 = 2*m^3 + 2*m^2 := by
      field_simp [hm.ne'] <;> ring
    rw [e5]
    linarith
  rw [g1, g2, g3, g4]
  linarith [hβ, hα, b3, b4, hfin]

/-! ## The symmetric-direction subtraction (15), first block -/

/-- Draft equation (15), core form: for any sector matrix `W`, the traceless
symmetric part decomposes exactly along the two orthogonal sector
directions,
`tr(K·W)•K + tr(S·W)•S + k²·(tr W)•1 = k²•(W + Wᵀ)`.
This hypothesis-free polynomial identity is the engine behind the draft's
subtraction (15): after dividing by `2k²` (when `k² ≠ 0`), the symmetric
part of `W` minus its trace component and its `K`-component is the explicit
multiple `tr(S·W)/(2k²) • S` of the orthogonal direction
(`sec_sym_subtract`).  Here `K` and `Sdir` are the draft's `K = C•Z −
q•S•X` and `S_e = q•S•Z + C•X` verbatim, so no coordinate adaptation is
needed for (15); the `J`-relabeling of the graph map does not enter. -/
theorem sec_sym_decompose (C q S : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.trace (secK C q S * W)) • secK C q S
      + (Matrix.trace (secSdir C q S * W)) • secSdir C q S
      + ((secScale C q S) * Matrix.trace W) • 1
      = (secScale C q S) • (W + Wᵀ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag_apply, secK, secSdir, secScale,
      Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
      transpose_apply, Matrix.smul_apply]
  all_goals ring

/-- Draft equation (15), even block, exact form: the symmetric part of any
sector matrix `W` with its trace component and its `K`-component subtracted
is an explicit multiple of the orthogonal sector direction `Sdir` — the
draft's `R(W_e)` equals `tr(S·W)/(2k²) • S`.  Requires only `k² ≠ 0`
(equivalently, the sector direction is nonzero, since `k²` is a sum of
squares).  The draft's odd block is the same theorem with the odd sector
parameters `(C, q, S) := (Co, qo, So)`. -/
theorem sec_sym_subtract (C q S : ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hk : secScale C q S ≠ 0) :
    (1 / 2 : ℝ) • (W + Wᵀ) - (Matrix.trace W / 2) • 1
      - (Matrix.trace (secK C q S * W) / (2 * secScale C q S)) • secK C q S
      = (Matrix.trace (secSdir C q S * W) / (2 * secScale C q S)) • secSdir C q S := by
  have hden : (2:ℝ) * secScale C q S ≠ 0 := mul_ne_zero two_ne_zero hk
  have hW : W + Wᵀ = (secScale C q S)⁻¹ •
      ((Matrix.trace (secK C q S * W)) • secK C q S
        + (Matrix.trace (secSdir C q S * W)) • secSdir C q S
        + ((secScale C q S) * Matrix.trace W) • 1) := by
    rw [sec_sym_decompose C q S W, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [hW]
  simp only [smul_smul, smul_add]
  have hA : (1 / 2 : ℝ) * ((secScale C q S)⁻¹ * Matrix.trace (secK C q S * W))
      = Matrix.trace (secK C q S * W) / (2 * secScale C q S) := by
    field_simp <;> ring
  have hB : (1 / 2 : ℝ) * ((secScale C q S)⁻¹ * Matrix.trace (secSdir C q S * W))
      = Matrix.trace (secSdir C q S * W) / (2 * secScale C q S) := by
    field_simp <;> ring
  have hC : (1 / 2 : ℝ) * ((secScale C q S)⁻¹ * ((secScale C q S) * Matrix.trace W))
      = Matrix.trace W / 2 := by
    field_simp <;> ring
  rw [hA, hB, hC]
  module

/-- Draft equation (15), core form, complex entries: the same decomposition
identity for a complex sector matrix `W` against the coerced real
directions.  This is the form consumed downstream, where `W` is a corner of
a product `A(E_ij)·A(E_kl)` of odd-span graph elements. -/
theorem sec_sym_decompose_complex (C q S : ℝ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.trace ((secK C q S).map Complex.ofReal * W))
        • (secK C q S).map Complex.ofReal
      + (Matrix.trace ((secSdir C q S).map Complex.ofReal * W))
        • (secSdir C q S).map Complex.ofReal
      + (((secScale C q S : ℝ) : ℂ) * Matrix.trace W) • 1
      = ((secScale C q S : ℝ) : ℂ) • (W + Wᵀ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag_apply, secK, secSdir, secScale,
      Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      Matrix.smul_apply, one_apply, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_pow]
  all_goals ring

/-- Draft equation (15), even block, complex entries: the subtraction
identity of `sec_sym_subtract` for a complex sector matrix `W`, with the
multiple of the coerced direction `(secSdir C q S).map Complex.ofReal`
made explicit.  Together with `sec_sym_decompose_complex` this is the
sector-level content of draft (15) available for both parity sectors and
for complex products of graph elements. -/
theorem sec_sym_subtract_complex (C q S : ℝ) (W : Matrix (Fin 2) (Fin 2) ℂ)
    (hk : secScale C q S ≠ 0) :
    (1 / 2 : ℂ) • (W + Wᵀ) - (Matrix.trace W / 2) • 1
      - (Matrix.trace ((secK C q S).map Complex.ofReal * W)
          / (2 * ((secScale C q S : ℝ) : ℂ))) • (secK C q S).map Complex.ofReal
      = (Matrix.trace ((secSdir C q S).map Complex.ofReal * W)
          / (2 * ((secScale C q S : ℝ) : ℂ))) • (secSdir C q S).map Complex.ofReal := by
  have hkc : ((secScale C q S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hdenC : (2:ℂ) * ((secScale C q S : ℝ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hkc
  have hW : W + Wᵀ = ((secScale C q S : ℝ) : ℂ)⁻¹ •
      ((Matrix.trace ((secK C q S).map Complex.ofReal * W))
          • (secK C q S).map Complex.ofReal
        + (Matrix.trace ((secSdir C q S).map Complex.ofReal * W))
          • (secSdir C q S).map Complex.ofReal
        + (((secScale C q S : ℝ) : ℂ) * Matrix.trace W) • 1) := by
    rw [sec_sym_decompose_complex C q S W, smul_smul, inv_mul_cancel₀ hkc, one_smul]
  rw [hW]
  simp only [smul_smul, smul_add]
  have hA : (1 / 2 : ℂ) * (((secScale C q S : ℝ) : ℂ)⁻¹
        * Matrix.trace ((secK C q S).map Complex.ofReal * W))
      = Matrix.trace ((secK C q S).map Complex.ofReal * W)
          / (2 * ((secScale C q S : ℝ) : ℂ)) := by
    field_simp <;> ring
  have hB : (1 / 2 : ℂ) * (((secScale C q S : ℝ) : ℂ)⁻¹
        * Matrix.trace ((secSdir C q S).map Complex.ofReal * W))
      = Matrix.trace ((secSdir C q S).map Complex.ofReal * W)
          / (2 * ((secScale C q S : ℝ) : ℂ)) := by
    field_simp <;> ring
  have hC : (1 / 2 : ℂ) * (((secScale C q S : ℝ) : ℂ)⁻¹
        * (((secScale C q S : ℝ) : ℂ) * Matrix.trace W))
      = Matrix.trace W / 2 := by
    field_simp <;> ring
  rw [hA, hB, hC]
  module

#print axioms secK_sq
#print axioms secSdir_sq
#print axioms trace_secK_mul_secSdir
#print axioms secK_mul_secSdir_add
#print axioms filteredZ1
#print axioms filteredZ2
#print axioms evenLift_sq
#print axioms evenLift_mul_offdiag
#print axioms offdiag_mul_evenLift
#print axioms oddLift_mul_offdiag
#print axioms offdiag_mul_oddLift
#print axioms cComb_Y_line
#print axioms r1_identity
#print axioms r2_identity
#print axioms t1_identity
#print axioms t2_identity
#print axioms y_reconstruction
#print axioms yEven_inversion
#print axioms pair_coefficient_mass
#print axioms ofReal_div_cancel
#print axioms ofReal_div_cancel_neg
#print axioms r1_normalized
#print axioms r2_normalized
#print axioms t1_normalized
#print axioms t2_normalized
#print axioms smul_comb4
#print axioms pythagorean_coefficients
#print axioms cross_coefficients
#print axioms yEven_unconditional_reconstruction
#print axioms yOdd_unconditional_reconstruction
#print axioms yEven_mass_bound
#print axioms yOdd_mass_bound
/-! ## The trace-coefficient table (17), first block

The symmetric-direction subtraction consumes the corners of the products
`W_{ij,kl} = A(E_ij)·A(E_kl)`: the even corner `E_ij·F(E_kl)` and the odd
corner `F(E_ij)·E_kl`.  This section evaluates all four traces entering the
subtraction identity for the draft's two selected products `W_{00,00}` and
`W_{01,01}`, as explicit signed rational functions of the parameters, in the
style of the `F`-table `graphLower_unit00`–`graphLower_unit11`. -/

/-- The even corner `E_ij · F(E_kl)` of the block-diagonal product
`A(E_ij)·A(E_kl)` (draft (12)). -/
def weven (Ce Se Co So u v x z : ℝ) (i j k l : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  unitE i j * graphLower Ce Se Co So u v x z (unitE k l)

/-- The odd corner `F(E_ij) · E_kl` of the same product. -/
def wodd (Ce Se Co So u v x z : ℝ) (i j k l : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  graphLower Ce Se Co So u v x z (unitE i j) * unitE k l

/-- The full block-diagonal product `W_{ij,kl} = A(E_ij)·A(E_kl)` of draft (12),
assembled from its two corners. -/
def wProd (Ce Se Co So u v x z : ℝ) (i j k l : Fin 2) : Matrix Idx Idx ℂ :=
  (fromBlocks (weven Ce Se Co So u v x z i j k l) 0 0
    (wodd Ce Se Co So u v x z i j k l) : Matrix Idx Idx ℂ)

theorem wProd_eq (Ce Se Co So u v x z : ℝ) (i j k l : Fin 2) :
    wProd Ce Se Co So u v x z i j k l
      = Agraph Ce Se Co So u v x z (unitE i j)
        * Agraph Ce Se Co So u v x z (unitE k l) := by
  show (fromBlocks (unitE i j * graphLower Ce Se Co So u v x z (unitE k l)) 0 0
      (graphLower Ce Se Co So u v x z (unitE i j) * unitE k l) : Matrix Idx Idx ℂ) = _
  exact (Agraph_mul Ce Se Co So u v x z (unitE i j) (unitE k l)).symm

/-- Explicit even corner of `W_{00,00}`: the first row of `F(E_00)`. -/
theorem weven_00_00 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 0 0 0 0
      = !![Complex.ofReal (So*Se), Complex.ofReal ((x/u)*(So*Ce));
           (0:ℂ), (0:ℂ)] := by
  show unitE 0 0 * graphLower Ce Se Co So u v x z (unitE 0 0) = _
  rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_{00,00}`: the first column of `F(E_00)`. -/
theorem wodd_00_00 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 0 0 0 0
      = !![Complex.ofReal (So*Se), (0:ℂ);
           Complex.ofReal ((v/u)*(Co*Se)), (0:ℂ)] := by
  show graphLower Ce Se Co So u v x z (unitE 0 0) * unitE 0 0 = _
  rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit even corner of `W_{01,01}`: minus the second row of `F(E_01)`. -/
theorem weven_01_01 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 0 1 0 1
      = !![Complex.ofReal (-(So*Se)), Complex.ofReal (-((z/v)*(So*Ce)));
           (0:ℂ), (0:ℂ)] := by
  show unitE 0 1 * graphLower Ce Se Co So u v x z (unitE 0 1) = _
  rw [graphLower_unit01 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_{01,01}`: minus the diagonal part of `F(E_01)`,
first column to second position. -/
theorem wodd_01_01 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 0 1 0 1
      = !![(0:ℂ), Complex.ofReal ((u/v)*(Co*Se));
           (0:ℂ), Complex.ofReal (-(So*Se))] := by
  show graphLower Ce Se Co So u v x z (unitE 0 1) * unitE 0 1 = _
  rw [graphLower_unit01 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- The draft's (17) table entries `A, B, C, D` (all positive on the
parameter box, each in `[m, 1/m]` there; see `tab_type1_bounds`). -/
def tabA (Ce qe Se u x : ℝ) : ℝ := Ce*Ce*x/u + qe*Se*Se
def tabB (Co qo So u v : ℝ) : ℝ := Co*Co*v/u + qo*So*So
def tabC (Ce qe Se v z : ℝ) : ℝ := Ce*Ce*z/v + qe*Se*Se
def tabD (Co qo So u v : ℝ) : ℝ := Co*Co*u/v + qo*So*So

/-- Draft equation (17), entry `(1,1)`: `tr(S_e · (W_{00,00})_e) = s_o·A`. -/
theorem traceS_W0000_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 0 0 0)
      = Complex.ofReal (So * tabA Ce qe Se u x) := by
  rw [weven_00_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir, tabA,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hu]
  ring

/-- Draft equation (17), entry `(1,2)`: `tr(S_o · (W_{00,00})_o) = s_e·B`. -/
theorem traceS_W0000_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 0 0 0)
      = Complex.ofReal (Se * tabB Co qo So u v) := by
  rw [wodd_00_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir, tabB,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hu]
  ring

/-- Draft equation (17), entry `(2,1)`: `tr(S_e · (W_{01,01})_e) = −s_o·C`. -/
theorem traceS_W0101_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 1 0 1)
      = Complex.ofReal (-(So * tabC Ce qe Se v z)) := by
  rw [weven_01_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir, tabC,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hv]
  ring

/-- Draft equation (17), entry `(2,2)`: `tr(S_o · (W_{01,01})_o) = s_e·D`. -/
theorem traceS_W0101_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 1 0 1)
      = Complex.ofReal (Se * tabD Co qo So u v) := by
  rw [wodd_01_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir, tabD,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hv]

/-- Draft (17) companion, `(1,1)`: the `K`-coefficient trace of the even
corner of `W_{00,00}`. -/
theorem traceK_W0000_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 0 0 0)
      = Complex.ofReal (Ce*(So*Se) - qe*Se*((x/u)*(So*Ce))) := by
  rw [weven_00_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hu]
  ring

/-- Draft (17) companion, `(1,2)`: the `L`-coefficient trace of the odd
corner of `W_{00,00}`. -/
theorem traceK_W0000_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 0 0 0)
      = Complex.ofReal (Co*(So*Se) - qo*So*((v/u)*(Co*Se))) := by
  rw [wodd_00_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hu]
  ring

/-- Draft (17) companion, `(2,1)`: the `K`-coefficient trace of the even
corner of `W_{01,01}`. -/
theorem traceK_W0101_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 1 0 1)
      = Complex.ofReal (-(Ce*(So*Se) - qe*Se*((z/v)*(So*Ce)))) := by
  rw [weven_01_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hv]
  ring

/-- Draft (17) companion, `(2,2)`: the `L`-coefficient trace of the odd
corner of `W_{01,01}`. -/
theorem traceK_W0101_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 1 0 1)
      = Complex.ofReal (Co*(So*Se) - qo*So*((u/v)*(Co*Se))) := by
  rw [wodd_01_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hv]
  ring

/-- Draft (17) companion: the plain traces of both corners of `W_{00,00}`. -/
theorem traceW_W0000_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 0 0 0 0)
      = Complex.ofReal (So*Se) := by
  rw [weven_00_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W0000_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 0 0 0 0)
      = Complex.ofReal (So*Se) := by
  rw [wodd_00_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Draft (17) companion: the plain traces of both corners of `W_{01,01}`. -/
theorem traceW_W0101_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 0 1 0 1)
      = Complex.ofReal (-(So*Se)) := by
  rw [weven_01_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W0101_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 0 1 0 1)
      = Complex.ofReal (-(So*Se)) := by
  rw [wodd_01_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Draft equation (17) verbatim: the matrix of `S`-direction trace
coefficients of the two unprojected products `W_{00,00}` (first row) and
`W_{01,01}` (second row) equals the draft's signed table
`[[s_o·A, s_e·B], [−s_o·C, s_e·D]]`. -/
theorem trace_coeff_matrix (Ce Se Co So qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    !![Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
          * weven Ce Se Co So u v x z 0 0 0 0),
        Matrix.trace ((secSdir Co qo So).map Complex.ofReal
          * wodd Ce Se Co So u v x z 0 0 0 0);
        Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
          * weven Ce Se Co So u v x z 0 1 0 1),
        Matrix.trace ((secSdir Co qo So).map Complex.ofReal
          * wodd Ce Se Co So u v x z 0 1 0 1)]
      = !![Complex.ofReal (So * tabA Ce qe Se u x),
           Complex.ofReal (Se * tabB Co qo So u v);
           Complex.ofReal (-(So * tabC Ce qe Se v z)),
           Complex.ofReal (Se * tabD Co qo So u v)] := by
  rw [traceS_W0000_even Ce Se Co So qe qo u v x z hu hv hx hz,
    traceS_W0000_odd Ce Se Co So qe qo u v x z hu hv hx hz,
    traceS_W0101_even Ce Se Co So qe qo u v x z hu hv hx hz,
    traceS_W0101_odd Ce Se Co So qe qo u v x z hu hv hx hz]

/-! ### The mixed pairs `W_{00,01}` and `W_{01,10}` of the (17) table

The next two pairs in the draft's consumption order extend the corner and
trace evaluation of the first block from the product pairs
`W_{00,00}`, `W_{01,01}` to the mixed products `W_{00,01} = A(E_00)·A(E_01)`
and `W_{01,10} = A(E_01)·A(E_10)`.  The corner mechanism of the first block
is reused verbatim (`E_ij·F(E_kl)` places row `j` of `F(E_kl)` into row
`i`; `F(E_ij)·E_kl` places column `k` of `F(E_ij)` into column `l`); the
twelve trace identities (four `S`-direction, four `K`-direction, four
plain) are evaluated as explicit signed rational functions, completing the
`S_e`/`S_o` and `K`/`L` columns for these two pairs.  Unlike the product
pairs, the plain traces of the two corners of a mixed pair need not agree,
and the values are not used by the `R₀/R₃` inversion (18). -/

/-- Explicit even corner of `W_{00,01}`: the first row of `F(E_01)`. -/
theorem weven_00_01 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 0 0 0 1
      = !![Complex.ofReal ((u/v)*(Co*Se)), Complex.ofReal ((x/v)*(Co*Ce));
           (0:ℂ), (0:ℂ)] := by
  show unitE 0 0 * graphLower Ce Se Co So u v x z (unitE 0 1) = _
  rw [graphLower_unit01 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_{00,01}`: the first column of `F(E_00)`,
in the second column. -/
theorem wodd_00_01 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 0 0 0 1
      = !![(0:ℂ), Complex.ofReal (So*Se);
           (0:ℂ), Complex.ofReal ((v/u)*(Co*Se))] := by
  show graphLower Ce Se Co So u v x z (unitE 0 0) * unitE 0 1 = _
  rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit even corner of `W_{01,10}`: the second row of `F(E_10)`. -/
theorem weven_01_10 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 0 1 1 0
      = !![Complex.ofReal ((v/x)*(Co*Ce)), Complex.ofReal (-((z/x)*(Co*Se)));
           (0:ℂ), (0:ℂ)] := by
  show unitE 0 1 * graphLower Ce Se Co So u v x z (unitE 1 0) = _
  rw [graphLower_unit10 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_{01,10}`: the second column of `F(E_01)`,
in the first column. -/
theorem wodd_01_10 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 0 1 1 0
      = !![Complex.ofReal ((x/v)*(Co*Ce)), (0:ℂ);
           Complex.ofReal (-((z/v)*(So*Ce))), (0:ℂ)] := by
  show graphLower Ce Se Co So u v x z (unitE 0 1) * unitE 1 0 = _
  rw [graphLower_unit01 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Mixed-table (17) extension, `W_{00,01}` even corner: the `S_e` trace. -/
theorem traceS_W0001_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 0 0 1)
      = Complex.ofReal (qe*Se*((u/v)*(Co*Se)) + Ce*((x/v)*(Co*Ce))) := by
  rw [weven_00_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]

/-- Mixed-table (17) extension, `W_{00,01}` odd corner: the `S_o` trace. -/
theorem traceS_W0001_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 0 0 1)
      = Complex.ofReal (Co*(So*Se) - qo*So*((v/u)*(Co*Se))) := by
  rw [wodd_00_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hu]
  ring

/-- Mixed-table (17) extension, `W_{01,10}` even corner: the `S_e` trace. -/
theorem traceS_W0110_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 1 1 0)
      = Complex.ofReal (qe*Se*((v/x)*(Co*Ce)) - Ce*((z/x)*(Co*Se))) := by
  rw [weven_01_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hx]
  ring

/-- Mixed-table (17) extension, `W_{01,10}` odd corner: the `S_o` trace. -/
theorem traceS_W0110_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 1 1 0)
      = Complex.ofReal (qo*So*((x/v)*(Co*Ce)) - Co*((z/v)*(So*Ce))) := by
  rw [wodd_01_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hv]
  ring

/-- Mixed-table (17) extension, `W_{00,01}` even corner: the `K` trace. -/
theorem traceK_W0001_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 0 0 1)
      = Complex.ofReal (Ce*((u/v)*(Co*Se)) - qe*Se*((x/v)*(Co*Ce))) := by
  rw [weven_00_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hv]
  ring

/-- Mixed-table (17) extension, `W_{00,01}` odd corner: the `L` trace. -/
theorem traceK_W0001_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 0 0 1)
      = Complex.ofReal (-(qo*So*(So*Se) + Co*((v/u)*(Co*Se)))) := by
  rw [wodd_00_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr hu]
  ring

/-- Mixed-table (17) extension, `W_{01,10}` even corner: the `K` trace. -/
theorem traceK_W0110_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 1 1 0)
      = Complex.ofReal (Ce*((v/x)*(Co*Ce)) + qe*Se*((z/x)*(Co*Se))) := by
  rw [weven_01_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]

/-- Mixed-table (17) extension, `W_{01,10}` odd corner: the `L` trace. -/
theorem traceK_W0110_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 1 1 0)
      = Complex.ofReal (Co*((x/v)*(Co*Ce)) + qo*So*((z/v)*(So*Ce))) := by
  rw [wodd_01_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]

/-- Mixed-table (17) extension: the plain traces of `W_{00,01}`. -/
theorem traceW_W0001_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 0 0 0 1)
      = Complex.ofReal ((u/v)*(Co*Se)) := by
  rw [weven_00_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W0001_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 0 0 0 1)
      = Complex.ofReal ((v/u)*(Co*Se)) := by
  rw [wodd_00_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Mixed-table (17) extension: the plain traces of `W_{01,10}`. -/
theorem traceW_W0110_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 0 1 1 0)
      = Complex.ofReal ((v/x)*(Co*Ce)) := by
  rw [weven_01_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W0110_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 0 1 1 0)
      = Complex.ofReal ((x/v)*(Co*Ce)) := by
  rw [wodd_01_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-! ## Cross pair (17) extension: the trace pair `W_{00,11}`, `W_{11,00}`

The third pair of the draft's consumption order (the `T₂` combination of
(13) uses `C_{00,11}` and `C_{11,00}`): the same corner-block + trace
machinery as the mixed pairs, with `F(E_11)` and `F(E_00)` supplying the
rows and columns.  As with the mixed pairs, the plain traces of the two
corners need not agree (`(u/z)·Co·Ce` vs `(z/u)·Co·Ce`), and the values
are not consumed by the `R₀/R₃` inversion of (18). -/

/-- Cross pair (17) extension, `W_{00,11}` even corner: the first row of
`F(E_11)`. -/
theorem weven_00_11 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 0 0 1 1
      = !![Complex.ofReal ((u/z)*(Co*Ce)), Complex.ofReal (-((x/z)*(Co*Se)));
           (0:ℂ), (0:ℂ)] := by
  show unitE 0 0 * graphLower Ce Se Co So u v x z (unitE 1 1) = _
  rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cross pair (17) extension, `W_{00,11}` odd corner: the second column
of `F(E_00)`, kept in the second column. -/
theorem wodd_00_11 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 0 0 1 1
      = !![(0:ℂ), Complex.ofReal ((x/u)*(So*Ce));
           (0:ℂ), Complex.ofReal ((z/u)*(Co*Ce))] := by
  show graphLower Ce Se Co So u v x z (unitE 0 0) * unitE 1 1 = _
  rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cross pair (17) extension, `W_{11,00}` even corner: the second row of
`F(E_00)`, kept in the second row. -/
theorem weven_11_00 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 1 1 0 0
      = !![(0:ℂ), (0:ℂ);
           Complex.ofReal ((v/u)*(Co*Se)), Complex.ofReal ((z/u)*(Co*Ce))] := by
  show unitE 1 1 * graphLower Ce Se Co So u v x z (unitE 0 0) = _
  rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cross pair (17) extension, `W_{11,00}` odd corner: the first column of
`F(E_11)`, kept in the first column. -/
theorem wodd_11_00 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 1 1 0 0
      = !![Complex.ofReal ((u/z)*(Co*Ce)), (0:ℂ);
           Complex.ofReal (-((v/z)*(So*Ce))), (0:ℂ)] := by
  show graphLower Ce Se Co So u v x z (unitE 1 1) * unitE 0 0 = _
  rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W0011_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 0 1 1)
      = Complex.ofReal (qe*Se*((u/z)*(Co*Ce)) - Ce*((x/z)*(Co*Se))) := by
  rw [weven_00_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | skip
theorem traceS_W0011_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 0 1 1)
      = Complex.ofReal (Co*((x/u)*(So*Ce)) - qo*So*((z/u)*(Co*Ce))) := by
  rw [wodd_00_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | skip
theorem traceS_W1100_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 1 0 0)
      = Complex.ofReal (-qe*Se*((z/u)*(Co*Ce)) + Ce*((v/u)*(Co*Se))) := by
  rw [weven_11_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | skip
theorem traceS_W1100_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 1 0 0)
      = Complex.ofReal (qo*So*((u/z)*(Co*Ce)) - Co*((v/z)*(So*Ce))) := by
  rw [wodd_11_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | skip
theorem traceK_W0011_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 0 1 1)
      = Complex.ofReal (Ce*((u/z)*(Co*Ce)) + qe*Se*((x/z)*(Co*Se))) := by
  rw [weven_00_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | skip
theorem traceK_W0011_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 0 1 1)
      = Complex.ofReal (-Co*((z/u)*(Co*Ce)) - qo*So*((x/u)*(So*Ce))) := by
  rw [wodd_00_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | skip
theorem traceK_W1100_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 1 0 0)
      = Complex.ofReal (-Ce*((z/u)*(Co*Ce)) - qe*Se*((v/u)*(Co*Se))) := by
  rw [weven_11_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | skip
theorem traceK_W1100_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 1 0 0)
      = Complex.ofReal (Co*((u/z)*(Co*Ce)) + qo*So*((v/z)*(So*Ce))) := by
  rw [wodd_11_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | skip

/-- Cross pair (17) extension: the plain traces of `W_{00,11}`. -/
theorem traceW_W0011_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 0 0 1 1)
      = Complex.ofReal ((u/z)*(Co*Ce)) := by
  rw [weven_00_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W0011_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 0 0 1 1)
      = Complex.ofReal ((z/u)*(Co*Ce)) := by
  rw [wodd_00_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Cross pair (17) extension: the plain traces of `W_{11,00}`. -/
theorem traceW_W1100_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 1 1 0 0)
      = Complex.ofReal ((z/u)*(Co*Ce)) := by
  rw [weven_11_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W1100_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 1 1 0 0)
      = Complex.ofReal ((u/z)*(Co*Ce)) := by
  rw [wodd_11_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-! ### The remaining ten pairs of the (17) trace table

This batch completes the full sixteen-pair corner-and-trace table of (17):
the ten pairs not covered by the first block (`W_{00,00}`, `W_{01,01}`),
the mixed block (`W_{00,01}`, `W_{01,10}`), or the cross block
(`W_{00,11}`, `W_{11,00}`).  The corner mechanism is unchanged (`E_ij·F(E_kl)`
places row `j` of `F(E_kl)` into row `i`; `F(E_ij)·E_kl` places column `k`
of `F(E_ij)` into column `l`), and every one of the twelve traces per pair
(two `S`-direction, two `K/L`-direction, two plain) is an explicit signed
rational function of the parameters.  Two structural notes: the diagonal
pairs `W_{10,10}` and `W_{11,11}` have matching plain corner traces, like
the product pairs of the first block, while for off-diagonal pairs the two
corner traces need not agree; and none of these values is consumed by the
`R₀/R₃` inversion of (18), which uses only the first block.  All corner
values below were cross-checked by exact rational replay before
formalization (R9 scratch verification, 24,000 checks, zero failures).
-/

/-- Explicit even corner of `W_01,11`: the first row of `F(E_11)`. -/
theorem weven_01_11 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 0 1 1 1
      = !![Complex.ofReal (-((v/z)*(So*Ce))), Complex.ofReal ((So*Se));
            (0:ℂ), (0:ℂ)] := by
  show unitE 0 1 * graphLower Ce Se Co So u v x z (unitE 1 1) = _
  rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_01,11`: the second column of `F(E_01)`, kept in the second column. -/
theorem wodd_01_11 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 0 1 1 1
      = !![(0:ℂ), Complex.ofReal ((x/v)*(Co*Ce));
            (0:ℂ), Complex.ofReal (-((z/v)*(So*Ce)))] := by
  show graphLower Ce Se Co So u v x z (unitE 0 1) * unitE 1 1 = _
  rw [graphLower_unit01 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W0111_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 1 1 1)
      = Complex.ofReal (-qe*Se*((v/z)*(So*Ce)) + Ce*(So*Se)) := by
  rw [weven_01_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceS_W0111_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 1 1 1)
      = Complex.ofReal (Co*((x/v)*(Co*Ce)) + qo*So*((z/v)*(So*Ce))) := by
  rw [wodd_01_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W0111_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 1 1 1)
      = Complex.ofReal (-Ce*((v/z)*(So*Ce)) - qe*Se*(So*Se)) := by
  rw [weven_01_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W0111_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 1 1 1)
      = Complex.ofReal (-qo*So*((x/v)*(Co*Ce)) + Co*((z/v)*(So*Ce))) := by
  rw [wodd_01_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceW_W0111_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 0 1 1 1)
      = Complex.ofReal (-((v/z)*(So*Ce))) := by
  rw [weven_01_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W0111_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 0 1 1 1)
      = Complex.ofReal (-((z/v)*(So*Ce))) := by
  rw [wodd_01_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Explicit even corner of `W_10,00`: the first row of `F(E_00)`, placed in the second row. -/
theorem weven_10_00 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 1 0 0 0
      = !![(0:ℂ), (0:ℂ);
            Complex.ofReal ((So*Se)), Complex.ofReal ((x/u)*(So*Ce))] := by
  show unitE 1 0 * graphLower Ce Se Co So u v x z (unitE 0 0) = _
  rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_10,00`: the first column of `F(E_10)`. -/
theorem wodd_10_00 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 1 0 0 0
      = !![Complex.ofReal ((u/x)*(So*Ce)), (0:ℂ);
            Complex.ofReal ((v/x)*(Co*Ce)), (0:ℂ)] := by
  show graphLower Ce Se Co So u v x z (unitE 1 0) * unitE 0 0 = _
  rw [graphLower_unit10 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W1000_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 0 0 0)
      = Complex.ofReal (Ce*(So*Se) - qe*Se*((x/u)*(So*Ce))) := by
  rw [weven_10_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceS_W1000_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 0 0 0)
      = Complex.ofReal (qo*So*((u/x)*(So*Ce)) + Co*((v/x)*(Co*Ce))) := by
  rw [wodd_10_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1000_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 0 0 0)
      = Complex.ofReal (-qe*Se*(So*Se) - Ce*((x/u)*(So*Ce))) := by
  rw [weven_10_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1000_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 0 0 0)
      = Complex.ofReal (Co*((u/x)*(So*Ce)) - qo*So*((v/x)*(Co*Ce))) := by
  rw [wodd_10_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceW_W1000_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 1 0 0 0)
      = Complex.ofReal ((x/u)*(So*Ce)) := by
  rw [weven_10_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W1000_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 1 0 0 0)
      = Complex.ofReal ((u/x)*(So*Ce)) := by
  rw [wodd_10_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Explicit even corner of `W_10,01`: the first row of `F(E_01)`, placed in the second row. -/
theorem weven_10_01 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 1 0 0 1
      = !![(0:ℂ), (0:ℂ);
            Complex.ofReal ((u/v)*(Co*Se)), Complex.ofReal ((x/v)*(Co*Ce))] := by
  show unitE 1 0 * graphLower Ce Se Co So u v x z (unitE 0 1) = _
  rw [graphLower_unit01 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_10,01`: the first column of `F(E_10)`, in the second column. -/
theorem wodd_10_01 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 1 0 0 1
      = !![(0:ℂ), Complex.ofReal ((u/x)*(So*Ce));
            (0:ℂ), Complex.ofReal ((v/x)*(Co*Ce))] := by
  show graphLower Ce Se Co So u v x z (unitE 1 0) * unitE 0 1 = _
  rw [graphLower_unit10 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W1001_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 0 0 1)
      = Complex.ofReal (Ce*((u/v)*(Co*Se)) - qe*Se*((x/v)*(Co*Ce))) := by
  rw [weven_10_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceS_W1001_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 0 0 1)
      = Complex.ofReal (Co*((u/x)*(So*Ce)) - qo*So*((v/x)*(Co*Ce))) := by
  rw [wodd_10_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1001_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 0 0 1)
      = Complex.ofReal (-qe*Se*((u/v)*(Co*Se)) - Ce*((x/v)*(Co*Ce))) := by
  rw [weven_10_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1001_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 0 0 1)
      = Complex.ofReal (-qo*So*((u/x)*(So*Ce)) - Co*((v/x)*(Co*Ce))) := by
  rw [wodd_10_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceW_W1001_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 1 0 0 1)
      = Complex.ofReal ((x/v)*(Co*Ce)) := by
  rw [weven_10_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W1001_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 1 0 0 1)
      = Complex.ofReal ((v/x)*(Co*Ce)) := by
  rw [wodd_10_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Explicit even corner of `W_10,10`: the first row of `F(E_10)`, placed in the second row. -/
theorem weven_10_10 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 1 0 1 0
      = !![(0:ℂ), (0:ℂ);
            Complex.ofReal ((u/x)*(So*Ce)), Complex.ofReal (-(So*Se))] := by
  show unitE 1 0 * graphLower Ce Se Co So u v x z (unitE 1 0) = _
  rw [graphLower_unit10 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_10,10`: the second column of `F(E_10)`, in the first column. -/
theorem wodd_10_10 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 1 0 1 0
      = !![Complex.ofReal (-(So*Se)), (0:ℂ);
            Complex.ofReal (-((z/x)*(Co*Se))), (0:ℂ)] := by
  show graphLower Ce Se Co So u v x z (unitE 1 0) * unitE 1 0 = _
  rw [graphLower_unit10 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W1010_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 0 1 0)
      = Complex.ofReal (Ce*((u/x)*(So*Ce)) + qe*Se*(So*Se)) := by
  rw [weven_10_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceS_W1010_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 0 1 0)
      = Complex.ofReal (-qo*So*(So*Se) - Co*((z/x)*(Co*Se))) := by
  rw [wodd_10_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1010_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 0 1 0)
      = Complex.ofReal (-qe*Se*((u/x)*(So*Ce)) + Ce*(So*Se)) := by
  rw [weven_10_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1010_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 0 1 0)
      = Complex.ofReal (-Co*(So*Se) + qo*So*((z/x)*(Co*Se))) := by
  rw [wodd_10_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceW_W1010_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 1 0 1 0)
      = Complex.ofReal (-(So*Se)) := by
  rw [weven_10_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W1010_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 1 0 1 0)
      = Complex.ofReal (-(So*Se)) := by
  rw [wodd_10_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Explicit even corner of `W_10,11`: the first row of `F(E_11)`, placed in the second row. -/
theorem weven_10_11 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 1 0 1 1
      = !![(0:ℂ), (0:ℂ);
            Complex.ofReal ((u/z)*(Co*Ce)), Complex.ofReal (-((x/z)*(Co*Se)))] := by
  show unitE 1 0 * graphLower Ce Se Co So u v x z (unitE 1 1) = _
  rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_10,11`: the second column of `F(E_10)`, kept in the second column. -/
theorem wodd_10_11 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 1 0 1 1
      = !![(0:ℂ), Complex.ofReal (-(So*Se));
            (0:ℂ), Complex.ofReal (-((z/x)*(Co*Se)))] := by
  show graphLower Ce Se Co So u v x z (unitE 1 0) * unitE 1 1 = _
  rw [graphLower_unit10 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W1011_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 0 1 1)
      = Complex.ofReal (Ce*((u/z)*(Co*Ce)) + qe*Se*((x/z)*(Co*Se))) := by
  rw [weven_10_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceS_W1011_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 0 1 1)
      = Complex.ofReal (-Co*(So*Se) + qo*So*((z/x)*(Co*Se))) := by
  rw [wodd_10_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1011_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 0 1 1)
      = Complex.ofReal (-qe*Se*((u/z)*(Co*Ce)) + Ce*((x/z)*(Co*Se))) := by
  rw [weven_10_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1011_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 0 1 1)
      = Complex.ofReal (qo*So*(So*Se) + Co*((z/x)*(Co*Se))) := by
  rw [wodd_10_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceW_W1011_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 1 0 1 1)
      = Complex.ofReal (-((x/z)*(Co*Se))) := by
  rw [weven_10_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W1011_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 1 0 1 1)
      = Complex.ofReal (-((z/x)*(Co*Se))) := by
  rw [wodd_10_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Explicit even corner of `W_11,01`: the second row of `F(E_01)`, kept in the second row. -/
theorem weven_11_01 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 1 1 0 1
      = !![(0:ℂ), (0:ℂ);
            Complex.ofReal (-(So*Se)), Complex.ofReal (-((z/v)*(So*Ce)))] := by
  show unitE 1 1 * graphLower Ce Se Co So u v x z (unitE 0 1) = _
  rw [graphLower_unit01 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_11,01`: the first column of `F(E_11)`, in the second column. -/
theorem wodd_11_01 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 1 1 0 1
      = !![(0:ℂ), Complex.ofReal ((u/z)*(Co*Ce));
            (0:ℂ), Complex.ofReal (-((v/z)*(So*Ce)))] := by
  show graphLower Ce Se Co So u v x z (unitE 1 1) * unitE 0 1 = _
  rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W1101_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 1 0 1)
      = Complex.ofReal (-Ce*(So*Se) + qe*Se*((z/v)*(So*Ce))) := by
  rw [weven_11_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceS_W1101_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 1 0 1)
      = Complex.ofReal (Co*((u/z)*(Co*Ce)) + qo*So*((v/z)*(So*Ce))) := by
  rw [wodd_11_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1101_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 1 0 1)
      = Complex.ofReal (qe*Se*(So*Se) + Ce*((z/v)*(So*Ce))) := by
  rw [weven_11_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1101_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 1 0 1)
      = Complex.ofReal (-qo*So*((u/z)*(Co*Ce)) + Co*((v/z)*(So*Ce))) := by
  rw [wodd_11_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceW_W1101_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 1 1 0 1)
      = Complex.ofReal (-((z/v)*(So*Ce))) := by
  rw [weven_11_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W1101_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 1 1 0 1)
      = Complex.ofReal (-((v/z)*(So*Ce))) := by
  rw [wodd_11_01 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Explicit even corner of `W_11,10`: the second row of `F(E_10)`, kept in the second row. -/
theorem weven_11_10 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 1 1 1 0
      = !![(0:ℂ), (0:ℂ);
            Complex.ofReal ((v/x)*(Co*Ce)), Complex.ofReal (-((z/x)*(Co*Se)))] := by
  show unitE 1 1 * graphLower Ce Se Co So u v x z (unitE 1 0) = _
  rw [graphLower_unit10 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_11,10`: the second column of `F(E_11)`, in the first column. -/
theorem wodd_11_10 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 1 1 1 0
      = !![Complex.ofReal (-((x/z)*(Co*Se))), (0:ℂ);
            Complex.ofReal ((So*Se)), (0:ℂ)] := by
  show graphLower Ce Se Co So u v x z (unitE 1 1) * unitE 1 0 = _
  rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W1110_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 1 1 0)
      = Complex.ofReal (Ce*((v/x)*(Co*Ce)) + qe*Se*((z/x)*(Co*Se))) := by
  rw [weven_11_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceS_W1110_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 1 1 0)
      = Complex.ofReal (-qo*So*((x/z)*(Co*Se)) + Co*(So*Se)) := by
  rw [wodd_11_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1110_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 1 1 0)
      = Complex.ofReal (-qe*Se*((v/x)*(Co*Ce)) + Ce*((z/x)*(Co*Se))) := by
  rw [weven_11_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1110_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 1 1 0)
      = Complex.ofReal (-Co*((x/z)*(Co*Se)) - qo*So*(So*Se)) := by
  rw [wodd_11_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceW_W1110_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 1 1 1 0)
      = Complex.ofReal (-((z/x)*(Co*Se))) := by
  rw [weven_11_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W1110_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 1 1 1 0)
      = Complex.ofReal (-((x/z)*(Co*Se))) := by
  rw [wodd_11_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Explicit even corner of `W_11,11`: the second row of `F(E_11)`, kept in the second row. -/
theorem weven_11_11 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 1 1 1 1
      = !![(0:ℂ), (0:ℂ);
            Complex.ofReal (-((v/z)*(So*Ce))), Complex.ofReal ((So*Se))] := by
  show unitE 1 1 * graphLower Ce Se Co So u v x z (unitE 1 1) = _
  rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_11,11`: the second column of `F(E_11)`, kept in the second column. -/
theorem wodd_11_11 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 1 1 1 1
      = !![(0:ℂ), Complex.ofReal (-((x/z)*(Co*Se)));
            (0:ℂ), Complex.ofReal ((So*Se))] := by
  show graphLower Ce Se Co So u v x z (unitE 1 1) * unitE 1 1 = _
  rw [graphLower_unit11 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W1111_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 1 1 1)
      = Complex.ofReal (-Ce*((v/z)*(So*Ce)) - qe*Se*(So*Se)) := by
  rw [weven_11_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceS_W1111_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 1 1 1)
      = Complex.ofReal (-Co*((x/z)*(Co*Se)) - qo*So*(So*Se)) := by
  rw [wodd_11_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1111_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 1 1 1 1)
      = Complex.ofReal (qe*Se*((v/z)*(So*Ce)) - Ce*(So*Se)) := by
  rw [weven_11_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W1111_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 1 1 1 1)
      = Complex.ofReal (qo*So*((x/z)*(Co*Se)) - Co*(So*Se)) := by
  rw [wodd_11_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceW_W1111_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 1 1 1 1)
      = Complex.ofReal ((So*Se)) := by
  rw [weven_11_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W1111_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 1 1 1 1)
      = Complex.ofReal ((So*Se)) := by
  rw [wodd_11_11 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Explicit even corner of `W_00,10`: the first row of `F(E_10)`. -/
theorem weven_00_10 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 0 0 1 0
      = !![Complex.ofReal ((u/x)*(So*Ce)), Complex.ofReal (-(So*Se));
            (0:ℂ), (0:ℂ)] := by
  show unitE 0 0 * graphLower Ce Se Co So u v x z (unitE 1 0) = _
  rw [graphLower_unit10 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_00,10`: the second column of `F(E_00)`, in the first column. -/
theorem wodd_00_10 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 0 0 1 0
      = !![Complex.ofReal ((x/u)*(So*Ce)), (0:ℂ);
            Complex.ofReal ((z/u)*(Co*Ce)), (0:ℂ)] := by
  show graphLower Ce Se Co So u v x z (unitE 0 0) * unitE 1 0 = _
  rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W0010_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 0 1 0)
      = Complex.ofReal (qe*Se*((u/x)*(So*Ce)) - Ce*(So*Se)) := by
  rw [weven_00_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceS_W0010_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 0 1 0)
      = Complex.ofReal (qo*So*((x/u)*(So*Ce)) + Co*((z/u)*(Co*Ce))) := by
  rw [wodd_00_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W0010_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 0 1 0)
      = Complex.ofReal (Ce*((u/x)*(So*Ce)) + qe*Se*(So*Se)) := by
  rw [weven_00_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W0010_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 0 1 0)
      = Complex.ofReal (Co*((x/u)*(So*Ce)) - qo*So*((z/u)*(Co*Ce))) := by
  rw [wodd_00_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceW_W0010_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 0 0 1 0)
      = Complex.ofReal ((u/x)*(So*Ce)) := by
  rw [weven_00_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W0010_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 0 0 1 0)
      = Complex.ofReal ((x/u)*(So*Ce)) := by
  rw [wodd_00_10 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Explicit even corner of `W_01,00`: the second row of `F(E_00)`, placed in the first row. -/
theorem weven_01_00 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    weven Ce Se Co So u v x z 0 1 0 0
      = !![Complex.ofReal ((v/u)*(Co*Se)), Complex.ofReal ((z/u)*(Co*Ce));
            (0:ℂ), (0:ℂ)] := by
  show unitE 0 1 * graphLower Ce Se Co So u v x z (unitE 0 0) = _
  rw [graphLower_unit00 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit odd corner of `W_01,00`: the first column of `F(E_01)`. -/
theorem wodd_01_00 (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    wodd Ce Se Co So u v x z 0 1 0 0
      = !![Complex.ofReal ((u/v)*(Co*Se)), (0:ℂ);
            Complex.ofReal (-(So*Se)), (0:ℂ)] := by
  show graphLower Ce Se Co So u v x z (unitE 0 1) * unitE 0 0 = _
  rw [graphLower_unit01 Ce Se Co So u v x z hu hv hx hz]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem traceS_W0100_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 1 0 0)
      = Complex.ofReal (qe*Se*((v/u)*(Co*Se)) + Ce*((z/u)*(Co*Ce))) := by
  rw [weven_01_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceS_W0100_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secSdir Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 1 0 0)
      = Complex.ofReal (qo*So*((u/v)*(Co*Se)) - Co*(So*Se)) := by
  rw [wodd_01_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secSdir,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W0100_even (Ce Se Co So qe _qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z 0 1 0 0)
      = Complex.ofReal (Ce*((v/u)*(Co*Se)) - qe*Se*((z/u)*(Co*Ce))) := by
  rw [weven_01_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceK_W0100_odd (Ce Se Co So _qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z 0 1 0 0)
      = Complex.ofReal (Co*((u/v)*(Co*Se)) + qo*So*(So*Se)) := by
  rw [wodd_01_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply, secK,
    Matrix.mul_apply, Matrix.vecMul_eq_sum, Fin.sum_univ_two,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  first
  | (field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
      Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr hz]
    ; ring)
  | ring
  | skip

theorem traceW_W0100_even (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (weven Ce Se Co So u v x z 0 1 0 0)
      = Complex.ofReal ((v/u)*(Co*Se)) := by
  rw [weven_01_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

theorem traceW_W0100_odd (Ce Se Co So u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    Matrix.trace (wodd Ce Se Co So u v x z 0 1 0 0)
      = Complex.ofReal ((u/v)*(Co*Se)) := by
  rw [wodd_01_00 Ce Se Co So u v x z hu hv hx hz]
  simp [Matrix.trace, Matrix.diag_apply]

/-! ## The `R₀/R₃` binary inversion (18)

Draft (18)–(19): the block-diagonal symmetric subtraction of the two
products `W_{00,00}` and `W_{01,01}` produces explicit multiples of the two
orthogonal sector directions `S_e, S_o` with the trace coefficients of
table (17); when the signed determinant `s_e·s_o·(AD + BC)` is nonzero, both
lifted directions are explicit two-term combinations of `R₀, R₃`.  This is
the symmetric-direction analogue of `yEven_inversion`/`yOdd_inversion`. -/

/-- Bridge: a coerced real half-trace quotient equals the complex-level
quotient by the coerced scale. -/
theorem ofReal_div_two_mul (t k : ℝ) :
    Complex.ofReal (t / (2 * k)) = Complex.ofReal t / (2 * ((k : ℝ) : ℂ)) := by
  rw [Complex.ofReal_div t (2 * k), Complex.ofReal_mul]
  norm_num

theorem fromBlocks_smul_split (a d : ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    (fromBlocks (a • M) 0 0 (d • N) : Matrix Idx Idx ℂ)
      = a • evenLift M + d • oddLift N := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [evenLift, oddLift, fromBlocks, Matrix.smul_apply]

/-- Draft (15), the subtraction applied to one complex sector corner, as a
definition (its left-hand side matches `sec_sym_subtract_complex` verbatim). -/
def symSubEven (C q S : ℝ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (W + Wᵀ) - (Matrix.trace W / 2) • 1
    - (Matrix.trace ((secK C q S).map Complex.ofReal * W)
        / (2 * ((secScale C q S : ℝ) : ℂ))) • (secK C q S).map Complex.ofReal

theorem symSubEven_eq (C q S : ℝ) (W : Matrix (Fin 2) (Fin 2) ℂ)
    (hk : secScale C q S ≠ 0) :
    symSubEven C q S W
      = (Matrix.trace ((secSdir C q S).map Complex.ofReal * W)
          / (2 * ((secScale C q S : ℝ) : ℂ))) • (secSdir C q S).map Complex.ofReal :=
  sec_sym_subtract_complex C q S W hk

/-- Draft (15)+(17): the block-diagonal subtraction `R(W_{ij,kl})`, acting on
the even corner with the even sector parameters and on the odd corner with
the odd sector parameters. -/
def symSub (Ce Se Co So qe qo u v x z : ℝ) (i j k l : Fin 2) : Matrix Idx Idx ℂ :=
  (fromBlocks (symSubEven Ce qe Se (weven Ce Se Co So u v x z i j k l)) 0 0
    (symSubEven Co qo So (wodd Ce Se Co So u v x z i j k l)) : Matrix Idx Idx ℂ)

/-- Draft (18), first line: `R₀ = R(W_{00,00})` is the explicit pair of
direction multiples with coefficients `s_o·A/(2k_e²)`, `s_e·B/(2k_o²)`. -/
theorem symSub_00_00_decompose (Ce Se Co So qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hke : secScale Ce qe Se ≠ 0) (hko : secScale Co qo So ≠ 0) :
    symSub Ce Se Co So qe qo u v x z 0 0 0 0
      = Complex.ofReal (So * tabA Ce qe Se u x / (2 * secScale Ce qe Se))
          • evenLift ((secSdir Ce qe Se).map Complex.ofReal)
        + Complex.ofReal (Se * tabB Co qo So u v / (2 * secScale Co qo So))
          • oddLift ((secSdir Co qo So).map Complex.ofReal) := by
  have hE : symSubEven Ce qe Se (weven Ce Se Co So u v x z 0 0 0 0)
      = (Complex.ofReal (So * tabA Ce qe Se u x / (2 * secScale Ce qe Se)))
          • (secSdir Ce qe Se).map Complex.ofReal := by
    rw [symSubEven_eq Ce qe Se (weven Ce Se Co So u v x z 0 0 0 0) hke,
      traceS_W0000_even Ce Se Co So qe qo u v x z hu hv hx hz,
      ← ofReal_div_two_mul (So * tabA Ce qe Se u x) (secScale Ce qe Se)]
  have hO : symSubEven Co qo So (wodd Ce Se Co So u v x z 0 0 0 0)
      = (Complex.ofReal (Se * tabB Co qo So u v / (2 * secScale Co qo So)))
          • (secSdir Co qo So).map Complex.ofReal := by
    rw [symSubEven_eq Co qo So (wodd Ce Se Co So u v x z 0 0 0 0) hko,
      traceS_W0000_odd Ce Se Co So qe qo u v x z hu hv hx hz,
      ← ofReal_div_two_mul (Se * tabB Co qo So u v) (secScale Co qo So)]
  show (fromBlocks (symSubEven Ce qe Se (weven Ce Se Co So u v x z 0 0 0 0)) 0 0
      (symSubEven Co qo So (wodd Ce Se Co So u v x z 0 0 0 0)) : Matrix Idx Idx ℂ) = _
  rw [hE, hO, fromBlocks_smul_split]

/-- Draft (18), second line: `R₃ = R(W_{01,01})` with coefficients
`−s_o·C/(2k_e²)`, `s_e·D/(2k_o²)`. -/
theorem symSub_01_01_decompose (Ce Se Co So qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hke : secScale Ce qe Se ≠ 0) (hko : secScale Co qo So ≠ 0) :
    symSub Ce Se Co So qe qo u v x z 0 1 0 1
      = Complex.ofReal (-(So * tabC Ce qe Se v z / (2 * secScale Ce qe Se)))
          • evenLift ((secSdir Ce qe Se).map Complex.ofReal)
        + Complex.ofReal (Se * tabD Co qo So u v / (2 * secScale Co qo So))
          • oddLift ((secSdir Co qo So).map Complex.ofReal) := by
  have hE : symSubEven Ce qe Se (weven Ce Se Co So u v x z 0 1 0 1)
      = (Complex.ofReal (-(So * tabC Ce qe Se v z / (2 * secScale Ce qe Se))))
          • (secSdir Ce qe Se).map Complex.ofReal := by
    rw [symSubEven_eq Ce qe Se (weven Ce Se Co So u v x z 0 1 0 1) hke,
      traceS_W0101_even Ce Se Co So qe qo u v x z hu hv hx hz,
      ← ofReal_div_two_mul (-(So * tabC Ce qe Se v z)) (secScale Ce qe Se),
      neg_div]
  have hO : symSubEven Co qo So (wodd Ce Se Co So u v x z 0 1 0 1)
      = (Complex.ofReal (Se * tabD Co qo So u v / (2 * secScale Co qo So)))
          • (secSdir Co qo So).map Complex.ofReal := by
    rw [symSubEven_eq Co qo So (wodd Ce Se Co So u v x z 0 1 0 1) hko,
      traceS_W0101_odd Ce Se Co So qe qo u v x z hu hv hx hz,
      ← ofReal_div_two_mul (Se * tabD Co qo So u v) (secScale Co qo So)]
  show (fromBlocks (symSubEven Ce qe Se (weven Ce Se Co So u v x z 0 1 0 1)) 0 0
      (symSubEven Co qo So (wodd Ce Se Co So u v x z 0 1 0 1)) : Matrix Idx Idx ℂ) = _
  rw [hE, hO, fromBlocks_smul_split]

/-- Two-term inversion combination, even direction: if the paired
coefficient determinant is `1/p`, the first direction is an explicit
two-term combination. -/
theorem pair_inversion_even (p a0 b0 a3 b3 : ℂ) (X Y : Matrix Idx Idx ℂ)
    (h : p * (b3 * a0 - b0 * a3) = 1) :
    p • (b3 • (a0 • X + b0 • Y) - b0 • (a3 • X + b3 • Y)) = X := by
  have hexp : p • (b3 • (a0 • X + b0 • Y) - b0 • (a3 • X + b3 • Y))
      = (p * (b3 * a0 - b0 * a3)) • X + (p * (b3 * b0 - b0 * b3)) • Y := by
    module
  rw [hexp, h, show b3 * b0 - b0 * b3 = 0 from by ring, mul_zero, zero_smul,
    add_zero, one_smul]

/-- Two-term inversion combination, odd direction. -/
theorem pair_inversion_odd (p a0 b0 a3 b3 : ℂ) (X Y : Matrix Idx Idx ℂ)
    (h : p * (a0 * b3 - a3 * b0) = 1) :
    p • (a0 • (a3 • X + b3 • Y) - a3 • (a0 • X + b0 • Y)) = Y := by
  have hexp : p • (a0 • (a3 • X + b3 • Y) - a3 • (a0 • X + b0 • Y))
      = (p * (a0 * a3 - a3 * a0)) • X + (p * (a0 * b3 - a3 * b0)) • Y := by
    module
  rw [hexp, show a0 * a3 - a3 * a0 = 0 from by ring, mul_zero, zero_smul,
    zero_add, h, one_smul]

/-- Draft (18), scalar core, even direction: the paired combination of the
tabulated coefficients collapses to one. -/
@[nolint unusedArguments] -- Keep the named nonzero hypotheses used by the denominator proof.
theorem sym_inversion_scalar_even (Ce Se Co So qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hke : secScale Ce qe Se ≠ 0) (hko : secScale Co qo So ≠ 0)
    (hso : So ≠ 0) (hse : Se ≠ 0)
    (hnd : tabA Ce qe Se u x * tabD Co qo So u v
        + tabB Co qo So u v * tabC Ce qe Se v z ≠ 0) :
    (4 * secScale Ce qe Se * secScale Co qo So
        / (So * Se * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z)))
      * (Se * tabD Co qo So u v / (2 * secScale Co qo So)
          * (So * tabA Ce qe Se u x / (2 * secScale Ce qe Se))
        - Se * tabB Co qo So u v / (2 * secScale Co qo So)
          * (-(So * tabC Ce qe Se v z / (2 * secScale Ce qe Se)))) = 1 := by
  field_simp [tabA, tabB, tabC, tabD, hu, hv, hx, hz, hke, hko, hso, hse, hnd]
  ring

/-- Draft (18), scalar core, odd direction. -/
@[nolint unusedArguments] -- Keep the named nonzero hypotheses used by the denominator proof.
theorem sym_inversion_scalar_odd (Ce Se Co So qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hke : secScale Ce qe Se ≠ 0) (hko : secScale Co qo So ≠ 0)
    (hso : So ≠ 0) (hse : Se ≠ 0)
    (hnd : tabA Ce qe Se u x * tabD Co qo So u v
        + tabB Co qo So u v * tabC Ce qe Se v z ≠ 0) :
    (4 * secScale Ce qe Se * secScale Co qo So
        / (So * Se * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z)))
      * (So * tabA Ce qe Se u x / (2 * secScale Ce qe Se)
          * (Se * tabD Co qo So u v / (2 * secScale Co qo So))
        - (-(So * tabC Ce qe Se v z / (2 * secScale Ce qe Se)))
          * (Se * tabB Co qo So u v / (2 * secScale Co qo So))) = 1 := by
  field_simp [tabA, tabB, tabC, tabD, hu, hv, hx, hz, hke, hko, hso, hse, hnd]
  ring

/-- Draft (18)–(19), even direction: when the signed determinant
`s_e·s_o·(AD + BC)` is nonzero, the lifted even sector direction is the
explicit two-term combination of `R₀, R₃` with coefficient
`4k_e²k_o²/(s_o·s_e·(AD+BC))` — the symmetric-direction analogue of
`yEven_inversion`. -/
theorem sym_inversion_even (Ce Se Co So qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hke : secScale Ce qe Se ≠ 0) (hko : secScale Co qo So ≠ 0)
    (hso : So ≠ 0) (hse : Se ≠ 0)
    (hnd : tabA Ce qe Se u x * tabD Co qo So u v
        + tabB Co qo So u v * tabC Ce qe Se v z ≠ 0) :
    evenLift ((secSdir Ce qe Se).map Complex.ofReal)
      = Complex.ofReal (4 * secScale Ce qe Se * secScale Co qo So
          / (So * Se * (tabA Ce qe Se u x * tabD Co qo So u v
              + tabB Co qo So u v * tabC Ce qe Se v z)))
        • (Complex.ofReal (Se * tabD Co qo So u v / (2 * secScale Co qo So))
            • symSub Ce Se Co So qe qo u v x z 0 0 0 0
          - Complex.ofReal (Se * tabB Co qo So u v / (2 * secScale Co qo So))
            • symSub Ce Se Co So qe qo u v x z 0 1 0 1) := by
  rw [symSub_00_00_decompose Ce Se Co So qe qo u v x z hu hv hx hz hke hko,
      symSub_01_01_decompose Ce Se Co So qe qo u v x z hu hv hx hz hke hko]
  have hscalar : (Complex.ofReal (4 * secScale Ce qe Se * secScale Co qo So
          / (So * Se * (tabA Ce qe Se u x * tabD Co qo So u v
              + tabB Co qo So u v * tabC Ce qe Se v z))))
      * (Complex.ofReal (Se * tabD Co qo So u v / (2 * secScale Co qo So))
          * Complex.ofReal (So * tabA Ce qe Se u x / (2 * secScale Ce qe Se))
        - Complex.ofReal (Se * tabB Co qo So u v / (2 * secScale Co qo So))
          * Complex.ofReal (-(So * tabC Ce qe Se v z / (2 * secScale Ce qe Se))))
      = 1 := by
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub]
    have h := congrArg Complex.ofReal
      (sym_inversion_scalar_even Ce Se Co So qe qo u v x z
        hu hv hx hz hke hko hso hse hnd)
    rwa [Complex.ofReal_one] at h
  exact (pair_inversion_even _ _ _ _ _ _ _ hscalar).symm

/-- Draft (18)–(19), odd direction: the lifted odd sector direction as the
explicit two-term combination of `R₀, R₃`. -/
theorem sym_inversion_odd (Ce Se Co So qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hke : secScale Ce qe Se ≠ 0) (hko : secScale Co qo So ≠ 0)
    (hso : So ≠ 0) (hse : Se ≠ 0)
    (hnd : tabA Ce qe Se u x * tabD Co qo So u v
        + tabB Co qo So u v * tabC Ce qe Se v z ≠ 0) :
    oddLift ((secSdir Co qo So).map Complex.ofReal)
      = Complex.ofReal (4 * secScale Ce qe Se * secScale Co qo So
          / (So * Se * (tabA Ce qe Se u x * tabD Co qo So u v
              + tabB Co qo So u v * tabC Ce qe Se v z)))
        • (Complex.ofReal (So * tabA Ce qe Se u x / (2 * secScale Ce qe Se))
            • symSub Ce Se Co So qe qo u v x z 0 1 0 1
          - Complex.ofReal (-(So * tabC Ce qe Se v z / (2 * secScale Ce qe Se)))
            • symSub Ce Se Co So qe qo u v x z 0 0 0 0) := by
  rw [symSub_00_00_decompose Ce Se Co So qe qo u v x z hu hv hx hz hke hko,
      symSub_01_01_decompose Ce Se Co So qe qo u v x z hu hv hx hz hke hko]
  have hscalar : (Complex.ofReal (4 * secScale Ce qe Se * secScale Co qo So
          / (So * Se * (tabA Ce qe Se u x * tabD Co qo So u v
              + tabB Co qo So u v * tabC Ce qe Se v z))))
      * (Complex.ofReal (So * tabA Ce qe Se u x / (2 * secScale Ce qe Se))
          * Complex.ofReal (Se * tabD Co qo So u v / (2 * secScale Co qo So))
        - Complex.ofReal (-(So * tabC Ce qe Se v z / (2 * secScale Ce qe Se)))
          * Complex.ofReal (Se * tabB Co qo So u v / (2 * secScale Co qo So)))
      = 1 := by
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub]
    have h := congrArg Complex.ofReal
      (sym_inversion_scalar_odd Ce Se Co So qe qo u v x z
        hu hv hx hz hke hko hso hse hnd)
    rwa [Complex.ofReal_one] at h
  exact (pair_inversion_odd _ _ _ _ _ _ _ hscalar).symm

/-! ## Draft (16), coefficient-layer inputs: the parameter-box bounds

The word-mass accounting of draft (16) itself needs a word-mass functional
that this module does not carry; what the subtraction-cost bound consumes on
the coefficient side are the sector-scale floor `k² ≥ m²` and the positivity
of the four table entries `A, B, C, D ∈ [m, 1/m]` (which also powers the
nonvanishing of the determinant `AD + BC` in (18)). -/

/-- The sector scale on the parameter box: `k² = C² + (q·S)² ≥ m²`. -/
theorem secScale_ge (C q S m : ℝ) (hm : 0 < m) (hm1 : m ≤ 1) (hq : m ≤ q)
    (h2 : C * C + S * S = 1) : m * m ≤ secScale C q S := by
  have hmm1 : m * m ≤ 1 := by
    have h := mul_le_mul hm1 hm1 hm.le (by norm_num : (0:ℝ) ≤ 1)
    simpa using h
  have hqq : m * m ≤ q * q := by
    have h1 : 0 ≤ (q - m) * (q + m) := mul_nonneg (by linarith) (by linarith)
    have h2' : (q - m) * (q + m) = q * q - m * m := by ring
    linarith
  have e1 : m * m * (C * C) ≤ C * C := by
    have h := mul_le_mul hmm1 (le_refl (C * C)) (mul_self_nonneg C)
      (by norm_num : (0:ℝ) ≤ 1)
    simpa using h
  have e2 : m * m * (S * S) ≤ q * q * (S * S) :=
    mul_le_mul_of_nonneg_right hqq (mul_self_nonneg S)
  have e3 : m * m * (C * C) + m * m * (S * S) ≤ C * C + q * q * (S * S) :=
    add_le_add e1 e2
  calc m * m = m * m * (C * C + S * S) := by rw [h2, mul_one]
    _ = m * m * (C * C) + m * m * (S * S) := by ring
    _ ≤ C * C + q * q * (S * S) := e3
    _ = secScale C q S := by unfold secScale; ring

/-- The common shape of the four table entries of (17): on the draft's
parameter box each entry lies in `[m, 1/m]` (in particular it is positive). -/
theorem tab_type1_bounds (m C q S a b : ℝ) (hm : 0 < m) (hm1 : m ≤ 1)
    (hq : m ≤ q) (hql : q ≤ 1) (hb : 0 < b) (hbm : m ≤ b) (hbl : b ≤ 1)
    (ham : m ≤ a) (hal : a ≤ 1) (h2 : C * C + S * S = 1) :
    m ≤ C * C * a / b + q * S * S
      ∧ C * C * a / b + q * S * S ≤ 1 / m := by
  have hCC : 0 ≤ C * C := mul_self_nonneg C
  have hSS : 0 ≤ S * S := mul_self_nonneg S
  have hqm : 0 ≤ q := hm.le.trans hq
  have hlo : m ≤ a / b := by
    rw [le_div_iff₀ hb]
    have hmb : m * b ≤ m := by
      have h := mul_le_mul_of_nonneg_left hbl hm.le
      simpa using h
    linarith
  have hhi : a / b ≤ 1 / m := by
    rw [div_le_div_iff₀ hb hm, one_mul]
    have ham1 : a * m ≤ m := by
      have h := mul_le_mul_of_nonneg_right hal hm.le
      simpa using h
    linarith
  have hq1 : q ≤ 1 / m := by
    rw [le_div_iff₀ hm]
    have hqm1 : q * m ≤ 1 := by
      have h := mul_le_mul hql hm1 hm.le (by norm_num : (0:ℝ) ≤ 1)
      simpa using h
    linarith
  constructor
  · have i1 : m * (C * C) ≤ (a / b) * (C * C) :=
      mul_le_mul_of_nonneg_right hlo hCC
    have i2 : m * (S * S) ≤ q * (S * S) :=
      mul_le_mul_of_nonneg_right hq hSS
    have e : m * (C * C) + m * (S * S) ≤ (a / b) * (C * C) + q * (S * S) :=
      add_le_add i1 i2
    calc m = m * (C * C + S * S) := by rw [h2, mul_one]
      _ = m * (C * C) + m * (S * S) := by ring
      _ ≤ (a / b) * (C * C) + q * (S * S) := e
      _ = C * C * a / b + q * S * S := by ring
  · have j1 : (a / b) * (C * C) ≤ (1 / m) * (C * C) :=
      mul_le_mul_of_nonneg_right hhi hCC
    have j2 : q * (S * S) ≤ (1 / m) * (S * S) :=
      mul_le_mul_of_nonneg_right hq1 hSS
    have e2 : (a / b) * (C * C) + q * (S * S)
        ≤ (1 / m) * (C * C) + (1 / m) * (S * S) := add_le_add j1 j2
    calc C * C * a / b + q * S * S = (a / b) * (C * C) + q * (S * S) := by ring
      _ ≤ (1 / m) * (C * C) + (1 / m) * (S * S) := e2
      _ = (1 / m) * (C * C + S * S) := by ring
      _ = 1 / m := by rw [h2, mul_one]

/-- Draft (17) claim, entry `A`: `A ∈ [m, 1/m]` on the parameter box. -/
theorem tabA_bounds (m Ce qe Se u x : ℝ) (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hql : qe ≤ 1) (hu : 0 < u) (hum : m ≤ u) (hul : u ≤ 1)
    (hxm : m ≤ x) (hxl : x ≤ 1) (h2 : Ce * Ce + Se * Se = 1) :
    m ≤ tabA Ce qe Se u x ∧ tabA Ce qe Se u x ≤ 1 / m :=
  tab_type1_bounds m Ce qe Se x u hm hm1 hqe hql hu hum hul hxm hxl h2

/-- Draft (17) claim, entry `B`. -/
theorem tabB_bounds (m Co qo So u v : ℝ) (hm : 0 < m) (hm1 : m ≤ 1)
    (hqo : m ≤ qo) (hql : qo ≤ 1) (hu : 0 < u) (hum : m ≤ u) (hul : u ≤ 1)
    (hvm : m ≤ v) (hvl : v ≤ 1) (h2 : Co * Co + So * So = 1) :
    m ≤ tabB Co qo So u v ∧ tabB Co qo So u v ≤ 1 / m :=
  tab_type1_bounds m Co qo So v u hm hm1 hqo hql hu hum hul hvm hvl h2

/-- Draft (17) claim, entry `C`. -/
theorem tabC_bounds (m Ce qe Se v z : ℝ) (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hql : qe ≤ 1) (hv : 0 < v) (hvm : m ≤ v) (hvl : v ≤ 1)
    (hzm : m ≤ z) (hzl : z ≤ 1) (h2 : Ce * Ce + Se * Se = 1) :
    m ≤ tabC Ce qe Se v z ∧ tabC Ce qe Se v z ≤ 1 / m :=
  tab_type1_bounds m Ce qe Se z v hm hm1 hqe hql hv hvm hvl hzm hzl h2

/-- Draft (17) claim, entry `D`. -/
theorem tabD_bounds (m Co qo So u v : ℝ) (hm : 0 < m) (hm1 : m ≤ 1)
    (hqo : m ≤ qo) (hql : qo ≤ 1) (hv : 0 < v) (hvm : m ≤ v) (hvl : v ≤ 1)
    (hum : m ≤ u) (hul : u ≤ 1) (h2 : Co * Co + So * So = 1) :
    m ≤ tabD Co qo So u v ∧ tabD Co qo So u v ≤ 1 / m :=
  tab_type1_bounds m Co qo So u v hm hm1 hqo hql hv hvm hvl hum hul h2

/-! ## Draft (16) and (19): the word-mass functional and the coefficient budgets

The draft measures every intermediate quantity by its *word mass* — the sum
of the absolute values of the coefficients of its expansion in the available
original-source words.  This module does not carry the original physical
sources (the `physicalFilteredProposal` bridge is a tracked residual), so the
module-level surrogate is the entrywise mass `wordMass W = ∑ ‖W i j‖` of a
sector corner: the four graph units `A(E_ij)` are the module's atomic
letters, and a corner's entries are exactly the coefficients of its unit
expansion.  With this functional the subtraction-cost account of draft (16)
closes in a module self-consistent form: the three word families of the
corner subtraction `symSubEven` (the symmetric-part words `W, Wᵀ`, the two
identity words, and the two sector-`K` words) are bounded by `4/m`, `4/m`,
and `16/m³` respectively, so the per-pair cost `symSubCost` is at most
`24/m³` — the module analogue of the draft's `2m⁻² + 2m⁻⁴ + 2m⁻³ ≤ 6m⁻⁴`
(the draft's constants come from the original-source op-norm account of (9)
and (10), which the module does not reproduce; the differences are recorded
in the workspace README).  On the coefficient side, the floor inequalities
`k_e²·m·(B + D) ≤ AD + BC` and `k_o²·m·(A + C) ≤ AD + BC` give the draft's
(19) factor `2/(|s|·m)` for both inversion coefficient masses, and the
product budget for the two lifted symmetric directions is `48·δ⁻¹·m⁻⁴` —
the module analogue of the draft's `12δ⁻¹m⁻⁵` (same multiplicative structure
`[2/(δm)]·[subtraction cost]`, module constants; `δ` is the draft's uniform
floor `|s_e|, |s_o| ≥ δ > 0`).  A sqrt-free scaled upgrade of the (18)
inversion expresses the rational multiple `k_e²·S_e` of the draft's
normalized direction `S_e/k_e`. -/

/-- The word mass of a complex sector corner: the entrywise `ℓ¹` mass in the
matrix-unit (graph-letter) coordinates. -/
def wordMass (W : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ∑ i, ∑ j, ‖W i j‖

theorem wordMass_eq (W : Matrix (Fin 2) (Fin 2) ℂ) :
    wordMass W = ‖W 0 0‖ + ‖W 0 1‖ + (‖W 1 0‖ + ‖W 1 1‖) := by
  unfold wordMass
  simp [Fin.sum_univ_two]

theorem wordMass_nonneg (W : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ wordMass W := by
  unfold wordMass
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _

/-- Word mass is homogeneous: the mass of `c • W` is `‖c‖` times the mass. -/
theorem wordMass_smul (c : ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    wordMass (c • W) = ‖c‖ * wordMass W := by
  rw [wordMass_eq (c • W), wordMass_eq W]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.norm_mul]
  ring

/-- Word mass is subadditive (the entrywise triangle inequality). -/
theorem wordMass_add (W W' : Matrix (Fin 2) (Fin 2) ℂ) :
    wordMass (W + W') ≤ wordMass W + wordMass W' := by
  unfold wordMass
  have h : ∑ i, ∑ j, ‖(W + W') i j‖ ≤ ∑ i, ∑ j, (‖W i j‖ + ‖W' i j‖) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.add_apply]
    exact norm_add_le _ _
  refine h.trans_eq ?_
  simp only [Finset.sum_add_distrib]

theorem wordMass_transpose (W : Matrix (Fin 2) (Fin 2) ℂ) :
    wordMass Wᵀ = wordMass W := by
  rw [wordMass_eq (Wᵀ), wordMass_eq W]
  simp only [transpose_apply]
  ring

theorem wordMass_one : wordMass (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  have h1 : ‖(1:ℂ)‖ = 1 := by
    rw [show (1:ℂ) = ((1:ℝ):ℂ) from Complex.ofReal_one.symm, Complex.norm_real,
      Real.norm_eq_abs, abs_one]
  rw [wordMass_eq]
  simp [h1]
  norm_num

theorem abs_trace_le_wordMass (W : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Matrix.trace W‖ ≤ wordMass W := by
  have e : Matrix.trace W = W 0 0 + W 1 1 := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  rw [e]
  have h1 : ‖W 0 0 + W 1 1‖ ≤ ‖W 0 0‖ + ‖W 1 1‖ := norm_add_le _ _
  refine le_trans h1 ?_
  rw [wordMass_eq]
  have h2 : (0:ℝ) ≤ ‖W 0 1‖ := norm_nonneg _
  have h3 : (0:ℝ) ≤ ‖W 1 0‖ := norm_nonneg _
  linarith

/-- Entrywise mass of a product trace: if every entry of `W` is bounded by
`t`, then `‖tr (A·W)‖` is at most `t` times the word mass of `A`. -/
theorem abs_trace_mul_le (A W : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (h : ∀ p q, ‖W p q‖ ≤ t) :
    ‖Matrix.trace (A * W)‖ ≤ t * wordMass A := by
  have entry : ∀ p, ‖(A * W) p p‖ ≤ t * ‖A p 0‖ + t * ‖A p 1‖ := by
    intro p
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have x1 : ‖A p 0 * W 0 p‖ ≤ t * ‖A p 0‖ := by
      rw [Complex.norm_mul]
      nlinarith [h 0 p, norm_nonneg (A p 0)]
    have x2 : ‖A p 1 * W 1 p‖ ≤ t * ‖A p 1‖ := by
      rw [Complex.norm_mul]
      nlinarith [h 1 p, norm_nonneg (A p 1)]
    have hx : ‖A p 0 * W 0 p‖ + ‖A p 1 * W 1 p‖
        ≤ t * ‖A p 0‖ + t * ‖A p 1‖ := add_le_add x1 x2
    exact (norm_add_le _ _).trans hx
  have e : Matrix.trace (A * W) = (A * W) 0 0 + (A * W) 1 1 := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have h2 : ‖Matrix.trace (A * W)‖
      ≤ t * ‖A 0 0‖ + t * ‖A 0 1‖ + (t * ‖A 1 0‖ + t * ‖A 1 1‖) := by
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (entry 0) (entry 1))
  calc ‖Matrix.trace (A * W)‖
      ≤ t * ‖A 0 0‖ + t * ‖A 0 1‖ + (t * ‖A 1 0‖ + t * ‖A 1 1‖) := h2
    _ = t * (‖A 0 0‖ + ‖A 0 1‖ + (‖A 1 0‖ + ‖A 1 1‖)) := by ring
    _ = t * wordMass A := by rw [wordMass_eq]

theorem ratio_prod_abs_le (m a b r s : ℝ) (hm : 0 < m) (hb : 0 < b) (ha : 0 < a)
    (hab : a / b ≤ 1 / m) (hr : |r| ≤ 1) (hs : |s| ≤ 1) :
    |(a / b) * (r * s)| ≤ 1 / m := by
  rw [abs_mul, abs_of_pos (div_pos ha hb)]
  have hY : (0:ℝ) ≤ |r * s| := abs_nonneg _
  have h1 : |r * s| ≤ 1 * 1 := by
    rw [abs_mul]
    exact mul_le_mul hr hs (abs_nonneg _) zero_le_one
  have him : (0:ℝ) ≤ 1 / m := div_nonneg zero_le_one hm.le
  calc (a / b) * |r * s| ≤ (1 / m) * |r * s| := mul_le_mul_of_nonneg_right hab hY
    _ ≤ (1 / m) * (1 * 1) := mul_le_mul_of_nonneg_left h1 him
    _ = 1 / m := by ring

theorem neg_ratio_prod_abs_le (m a b r s : ℝ) (hm : 0 < m) (hb : 0 < b)
    (ha : 0 < a) (hab : a / b ≤ 1 / m) (hr : |r| ≤ 1) (hs : |s| ≤ 1) :
    |(-(a / b)) * (r * s)| ≤ 1 / m := by
  rw [abs_mul, abs_neg, abs_of_pos (div_pos ha hb)]
  have hY : (0:ℝ) ≤ |r * s| := abs_nonneg _
  have h1 : |r * s| ≤ 1 * 1 := by
    rw [abs_mul]
    exact mul_le_mul hr hs (abs_nonneg _) zero_le_one
  have him : (0:ℝ) ≤ 1 / m := div_nonneg zero_le_one hm.le
  calc (a / b) * |r * s| ≤ (1 / m) * |r * s| := mul_le_mul_of_nonneg_right hab hY
    _ ≤ (1 / m) * (1 * 1) := mul_le_mul_of_nonneg_left h1 him
    _ = 1 / m := by ring

theorem prod_abs_le (m r s : ℝ) (hm : 0 < m) (hm1 : m ≤ 1) (hr : |r| ≤ 1)
    (hs : |s| ≤ 1) :
    |r * s| ≤ 1 / m := by
  rw [abs_mul, le_div_iff₀ hm]
  have h1 : |r| * |s| ≤ 1 * 1 := mul_le_mul hr hs (abs_nonneg _) zero_le_one
  nlinarith [h1]

/-- Every entry of the graph map at a matrix unit is at most `1/m` on the
draft's parameter box (the module surrogate of the draft's op-norm bound
(9): one factor `m⁻¹` from the Schur inverse `V⁻¹`, and no other factor
exceeding one). -/
theorem graphLower_unit_abs_le (m Ce Se Co So u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (k l p q : Fin 2) :
    ‖graphLower Ce Se Co So u v x z (unitE k l) p q‖ ≤ 1 / m := by
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hxp : 0 < x := lt_of_lt_of_le hm hmx
  have hzp : 0 < z := lt_of_lt_of_le hm hmz
  have hCe : |Ce| ≤ 1 := abs_le.mpr ⟨by nlinarith [hp1, sq_nonneg Se],
    by nlinarith [hp1, sq_nonneg Se]⟩
  have hSe : |Se| ≤ 1 := abs_le.mpr ⟨by nlinarith [hp1, sq_nonneg Ce],
    by nlinarith [hp1, sq_nonneg Ce]⟩
  have hCo : |Co| ≤ 1 := abs_le.mpr ⟨by nlinarith [hp2, sq_nonneg So],
    by nlinarith [hp2, sq_nonneg So]⟩
  have hSo : |So| ≤ 1 := abs_le.mpr ⟨by nlinarith [hp2, sq_nonneg Co],
    by nlinarith [hp2, sq_nonneg Co]⟩
  have hrat : ∀ a b : ℝ, 0 < b → a ≤ 1 → m ≤ b → a / b ≤ 1 / m := by
    intro a b hb ha1 hbm
    rw [div_le_div_iff₀ hb hm]
    have h1 : a * m ≤ 1 * m := mul_le_mul_of_nonneg_right ha1 hm.le
    nlinarith [h1, hbm]
  fin_cases k <;> fin_cases l
  · show ‖graphLower Ce Se Co So u v x z (unitE 0 0) p q‖ ≤ 1 / m
    rw [graphLower_unit00 Ce Se Co So u v x z hup.ne' hvp.ne' hxp.ne' hzp.ne']
    fin_cases p <;> fin_cases q
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        prod_abs_le m So Se hm hm1 hSo hSe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        ratio_prod_abs_le m x u So Ce hm hup hxp (hrat x u hup hx1 hmu) hSo hCe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        ratio_prod_abs_le m v u Co Se hm hup hvp (hrat v u hup hv1 hmu) hCo hSe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        ratio_prod_abs_le m z u Co Ce hm hup hzp (hrat z u hup hz1 hmu) hCo hCe
  · show ‖graphLower Ce Se Co So u v x z (unitE 0 1) p q‖ ≤ 1 / m
    rw [graphLower_unit01 Ce Se Co So u v x z hup.ne' hvp.ne' hxp.ne' hzp.ne']
    fin_cases p <;> fin_cases q
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        ratio_prod_abs_le m u v Co Se hm hvp hup (hrat u v hvp hu1 hmv) hCo hSe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        ratio_prod_abs_le m x v Co Ce hm hvp hxp (hrat x v hvp hx1 hmv) hCo hCe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        prod_abs_le m So Se hm hm1 hSo hSe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        neg_ratio_prod_abs_le m z v So Ce hm hvp hzp (hrat z v hvp hz1 hmv) hSo hCe
  · show ‖graphLower Ce Se Co So u v x z (unitE 1 0) p q‖ ≤ 1 / m
    rw [graphLower_unit10 Ce Se Co So u v x z hup.ne' hvp.ne' hxp.ne' hzp.ne']
    fin_cases p <;> fin_cases q
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        ratio_prod_abs_le m u x So Ce hm hxp hup (hrat u x hxp hu1 hmx) hSo hCe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        prod_abs_le m So Se hm hm1 hSo hSe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        ratio_prod_abs_le m v x Co Ce hm hxp hvp (hrat v x hxp hv1 hmx) hCo hCe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        neg_ratio_prod_abs_le m z x Co Se hm hxp hzp (hrat z x hxp hz1 hmx) hCo hSe
  · show ‖graphLower Ce Se Co So u v x z (unitE 1 1) p q‖ ≤ 1 / m
    rw [graphLower_unit11 Ce Se Co So u v x z hup.ne' hvp.ne' hxp.ne' hzp.ne']
    fin_cases p <;> fin_cases q
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        ratio_prod_abs_le m u z Co Ce hm hzp hup (hrat u z hzp hu1 hmz) hCo hCe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        neg_ratio_prod_abs_le m x z Co Se hm hzp hxp (hrat x z hzp hx1 hmz) hCo hSe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        neg_ratio_prod_abs_le m v z So Ce hm hzp hvp (hrat v z hzp hv1 hmz) hSo hCe
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_div] using
        prod_abs_le m So Se hm hm1 hSo hSe

theorem unitE_mul_apply (i j : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 2) :
    (unitE i j * M) p q = if p = i then M j q else 0 := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_ite, mul_one,
      mul_zero, Fin.isValue]

theorem mul_unitE_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (k l p q : Fin 2) :
    (M * unitE k l) p q = if q = l then M p k else 0 := by
  fin_cases q <;> fin_cases l <;> fin_cases k <;>
    simp [unitE_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_ite, mul_one,
      mul_zero, Fin.isValue]

theorem wordMass_unitE_mul (i j : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    wordMass (unitE i j * M) = ‖M j 0‖ + ‖M j 1‖ := by
  rw [wordMass_eq]
  simp only [unitE_mul_apply]
  fin_cases i <;> simp

theorem wordMass_mul_unitE (M : Matrix (Fin 2) (Fin 2) ℂ) (k l : Fin 2) :
    wordMass (M * unitE k l) = ‖M 0 k‖ + ‖M 1 k‖ := by
  rw [wordMass_eq]
  simp only [mul_unitE_apply]
  fin_cases l <;> simp

theorem weven_abs_le (m Ce Se Co So u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (i j k l p q : Fin 2) :
    ‖weven Ce Se Co So u v x z i j k l p q‖ ≤ 1 / m := by
  show ‖(unitE i j * graphLower Ce Se Co So u v x z (unitE k l)) p q‖ ≤ 1 / m
  rw [unitE_mul_apply]
  by_cases h : p = i
  · rw [if_pos h]
    exact graphLower_unit_abs_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1
      hx1 hz1 hp1 hp2 k l j q
  · rw [if_neg h, norm_zero]
    exact div_nonneg zero_le_one hm.le

theorem wodd_abs_le (m Ce Se Co So u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (i j k l p q : Fin 2) :
    ‖wodd Ce Se Co So u v x z i j k l p q‖ ≤ 1 / m := by
  show ‖(graphLower Ce Se Co So u v x z (unitE i j) * unitE k l) p q‖ ≤ 1 / m
  rw [mul_unitE_apply]
  by_cases h : q = l
  · rw [if_pos h]
    exact graphLower_unit_abs_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1
      hx1 hz1 hp1 hp2 i j p k
  · rw [if_neg h, norm_zero]
    exact div_nonneg zero_le_one hm.le

theorem weven_wordMass_le (m Ce Se Co So u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (i j k l : Fin 2) :
    wordMass (weven Ce Se Co So u v x z i j k l) ≤ 2 / m := by
  have h0 := graphLower_unit_abs_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1
    hx1 hz1 hp1 hp2 k l j 0
  have h1 := graphLower_unit_abs_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1
    hx1 hz1 hp1 hp2 k l j 1
  show wordMass (unitE i j * graphLower Ce Se Co So u v x z (unitE k l)) ≤ 2 / m
  rw [wordMass_unitE_mul]
  exact (add_le_add h0 h1).trans_eq (by ring)

theorem wodd_wordMass_le (m Ce Se Co So u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (i j k l : Fin 2) :
    wordMass (wodd Ce Se Co So u v x z i j k l) ≤ 2 / m := by
  have h0 := graphLower_unit_abs_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1
    hx1 hz1 hp1 hp2 i j 0 k
  have h1 := graphLower_unit_abs_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1
    hx1 hz1 hp1 hp2 i j 1 k
  show wordMass (graphLower Ce Se Co So u v x z (unitE i j) * unitE k l) ≤ 2 / m
  rw [wordMass_mul_unitE]
  exact (add_le_add h0 h1).trans_eq (by ring)

theorem wordMass_secK_le (C q S : ℝ) (hq : |q| ≤ 1) (h2 : C * C + S * S = 1) :
    wordMass ((secK C q S).map Complex.ofReal) ≤ 4 := by
  have hCm : -1 ≤ C := by nlinarith [h2, sq_nonneg S]
  have hCp : C ≤ 1 := by nlinarith [h2, sq_nonneg S]
  have hC : |C| ≤ 1 := abs_le.mpr ⟨hCm, hCp⟩
  have hSm : -1 ≤ S := by nlinarith [h2, sq_nonneg C]
  have hSp : S ≤ 1 := by nlinarith [h2, sq_nonneg C]
  have hS : |S| ≤ 1 := abs_le.mpr ⟨hSm, hSp⟩
  have hqS : |q * S| ≤ 1 := by
    have h1 : |q| * |S| ≤ 1 * 1 := mul_le_mul hq hS (abs_nonneg _) zero_le_one
    rw [abs_mul]
    nlinarith [h1]
  have e00 : ((secK C q S).map Complex.ofReal) 0 0 = Complex.ofReal C := by
    simp [secK, map_apply]
  have e01 : ((secK C q S).map Complex.ofReal) 0 1 = Complex.ofReal (-(q * S)) := by
    simp [secK, map_apply]
  have e10 : ((secK C q S).map Complex.ofReal) 1 0 = Complex.ofReal (-(q * S)) := by
    simp [secK, map_apply]
  have e11 : ((secK C q S).map Complex.ofReal) 1 1 = Complex.ofReal (-C) := by
    simp [secK, map_apply]
  rw [wordMass_eq, e00, e01, e10, e11]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg]
  nlinarith [hC, hqS]

theorem secScale_nonneg (C q S : ℝ) : 0 ≤ secScale C q S := by
  unfold secScale
  positivity

/-- Draft (16), module form: the expression cost of the corner-level
subtraction `symSubEven C q S W` — the masses of its three word families: the
symmetric-part words `W` and `Wᵀ` (coefficients `1/2` each), the identity
word `1₂` with coefficient `‖tr W / 2‖` (using `wordMass 1₂ = 2`, written as
`‖tr W‖`), and the sector-`K` word with coefficient
`‖tr (K·W) / (2k²)‖`. -/
def subCost (C q S : ℝ) (W : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (1 / 2) * (wordMass W + wordMass Wᵀ) + ‖Matrix.trace W‖
    + ‖Matrix.trace ((secK C q S).map Complex.ofReal * W)‖
      * wordMass ((secK C q S).map Complex.ofReal) / (2 * secScale C q S)

/-- Draft (16), module form: the per-pair subtraction cost, summing the
corner costs of the even and odd corners of `W_{ij,kl}`. -/
def symSubCost (Ce Se Co So qe qo u v x z : ℝ) (i j k l : Fin 2) : ℝ :=
  subCost Ce qe Se (weven Ce Se Co So u v x z i j k l)
    + subCost Co qo So (wodd Ce Se Co So u v x z i j k l)

theorem subCost_nonneg (C q S : ℝ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ subCost C q S W := by
  refine add_nonneg (add_nonneg ?_ (norm_nonneg _)) ?_
  · exact mul_nonneg (by norm_num)
      (add_nonneg (wordMass_nonneg _) (wordMass_nonneg _))
  · exact div_nonneg (mul_nonneg (norm_nonneg _) (wordMass_nonneg _))
      (mul_nonneg (by norm_num) (secScale_nonneg C q S))

theorem symSubCost_nonneg (Ce Se Co So qe qo u v x z : ℝ) (i j k l : Fin 2) :
    0 ≤ symSubCost Ce Se Co So qe qo u v x z i j k l :=
  add_nonneg (subCost_nonneg _ _ _ _) (subCost_nonneg _ _ _ _)

/-- Draft (16), first family: the symmetric-part words `W, Wᵀ` of both
corners cost at most `4/m` (module analogue of the draft's `2m⁻²`; the
module's single factor `m⁻¹` is the Schur-inverse cost of one graph letter,
while the draft's `m⁻²` counts two original-source letters per word). -/
theorem symSub_sym_mass (m Ce Se Co So _qe _qo u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (i j k l : Fin 2) :
    (1 / 2) * (wordMass (weven Ce Se Co So u v x z i j k l)
        + wordMass ((weven Ce Se Co So u v x z i j k l)ᵀ))
      + (1 / 2) * (wordMass (wodd Ce Se Co So u v x z i j k l)
        + wordMass ((wodd Ce Se Co So u v x z i j k l)ᵀ)) ≤ 4 / m := by
  have h : ∀ r : ℝ, (1 / 2) * (r + r) = r := fun _ => by ring
  rw [wordMass_transpose, wordMass_transpose,
    h (wordMass (weven Ce Se Co So u v x z i j k l)),
    h (wordMass (wodd Ce Se Co So u v x z i j k l))]
  exact (add_le_add
    (weven_wordMass_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1 hx1 hz1
      hp1 hp2 i j k l)
    (wodd_wordMass_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1 hx1 hz1
      hp1 hp2 i j k l)).trans_eq (by ring)

/-- Draft (16), second family: the two identity words cost at most `4/m`
(module analogue of the draft's `2m⁻⁴`; the draft resolves each identity as
`P = K²/k²` with `‖tr W/2‖ ≤ m⁻²` and word cost `1/k² ≤ m⁻²`, while the
module counts the corner trace against the entrywise unit mass directly). -/
theorem symSub_identity_mass (m Ce Se Co So _qe _qo u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (i j k l : Fin 2) :
    ‖Matrix.trace (weven Ce Se Co So u v x z i j k l)‖
      + ‖Matrix.trace (wodd Ce Se Co So u v x z i j k l)‖ ≤ 4 / m := by
  exact (add_le_add
    ((abs_trace_le_wordMass _).trans
      (weven_wordMass_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1 hx1 hz1
        hp1 hp2 i j k l))
    ((abs_trace_le_wordMass _).trans
      (wodd_wordMass_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1 hx1 hz1
        hp1 hp2 i j k l))).trans_eq (by ring)

/-- Draft (16), third family: the two sector-`K` words cost at most
`16/m³` (module analogue of the draft's `2m⁻³`; the module counts
`‖tr (K·W)‖ ≤ m⁻¹·mass K`, `mass K ≤ 4`, and `1/(2k²) ≤ 1/(2m²)` per
corner). -/
theorem symSub_secK_mass (m Ce Se Co So qe qo u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (i j k l : Fin 2) :
    ‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z i j k l)‖
      * wordMass ((secK Ce qe Se).map Complex.ofReal) / (2 * secScale Ce qe Se)
    + ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z i j k l)‖
      * wordMass ((secK Co qo So).map Complex.ofReal) / (2 * secScale Co qo So)
      ≤ 16 / m ^ 3 := by
  have hqe0 : 0 ≤ qe := hm.le.trans hqe
  have hqo0 : 0 ≤ qo := hm.le.trans hqo
  have hke : m * m ≤ secScale Ce qe Se := secScale_ge Ce qe Se m hm hm1 hqe hp1
  have hko : m * m ≤ secScale Co qo So := secScale_ge Co qo So m hm hm1 hqo hp2
  have hm2p : 0 < 2 * m * m := by nlinarith [hm]
  have hkep : 0 < 2 * secScale Ce qe Se := by nlinarith [hke, hm]
  have hkop : 0 < 2 * secScale Co qo So := by nlinarith [hko, hm]
  have hkeq : |qe| ≤ 1 := by rw [abs_of_nonneg hqe0]; exact hqe1
  have hkoq : |qo| ≤ 1 := by rw [abs_of_nonneg hqo0]; exact hqo1
  have hmKe : wordMass ((secK Ce qe Se).map Complex.ofReal) ≤ 4 :=
    wordMass_secK_le Ce qe Se hkeq hp1
  have hmKo : wordMass ((secK Co qo So).map Complex.ofReal) ≤ 4 :=
    wordMass_secK_le Co qo So hkoq hp2
  have htre : ‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
      * weven Ce Se Co So u v x z i j k l)‖
      ≤ (1 / m) * wordMass ((secK Ce qe Se).map Complex.ofReal) :=
    abs_trace_mul_le _ _ (1 / m)
      (weven_abs_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1 hx1 hz1
        hp1 hp2 i j k l)
  have htro : ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
      * wodd Ce Se Co So u v x z i j k l)‖
      ≤ (1 / m) * wordMass ((secK Co qo So).map Complex.ofReal) :=
    abs_trace_mul_le _ _ (1 / m)
      (wodd_abs_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1 hx1 hz1
        hp1 hp2 i j k l)
  have him : (0:ℝ) ≤ 1 / m := div_nonneg zero_le_one hm.le
  have h4 : (0:ℝ) ≤ (1 / m) * 4 := mul_nonneg him (by norm_num)
  have htre4 : ‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
      * weven Ce Se Co So u v x z i j k l)‖
      ≤ (1 / m) * 4 := htre.trans (mul_le_mul_of_nonneg_left hmKe him)
  have htro4 : ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
      * wodd Ce Se Co So u v x z i j k l)‖
      ≤ (1 / m) * 4 := htro.trans (mul_le_mul_of_nonneg_left hmKo him)
  have hnume : ‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
      * weven Ce Se Co So u v x z i j k l)‖
      * wordMass ((secK Ce qe Se).map Complex.ofReal)
      ≤ 16 / m :=
    (mul_le_mul htre4 hmKe (wordMass_nonneg _) h4).trans_eq (by ring)
  have hnumo : ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
      * wodd Ce Se Co So u v x z i j k l)‖
      * wordMass ((secK Co qo So).map Complex.ofReal)
      ≤ 16 / m :=
    (mul_le_mul htro4 hmKo (wordMass_nonneg _) h4).trans_eq (by ring)
  have hne : (0:ℝ) ≤ ‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
      * weven Ce Se Co So u v x z i j k l)‖
      * wordMass ((secK Ce qe Se).map Complex.ofReal) :=
    mul_nonneg (norm_nonneg _) (wordMass_nonneg _)
  have hno : (0:ℝ) ≤ ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
      * wodd Ce Se Co So u v x z i j k l)‖
      * wordMass ((secK Co qo So).map Complex.ofReal) :=
    mul_nonneg (norm_nonneg _) (wordMass_nonneg _)
  have b1 : ‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
      * weven Ce Se Co So u v x z i j k l)‖
      * wordMass ((secK Ce qe Se).map Complex.ofReal) / (2 * secScale Ce qe Se)
      ≤ 8 / m ^ 3 := by
    have d1 : ‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z i j k l)‖
        * wordMass ((secK Ce qe Se).map Complex.ofReal)
        / (2 * secScale Ce qe Se)
        ≤ ‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
          * weven Ce Se Co So u v x z i j k l)‖
        * wordMass ((secK Ce qe Se).map Complex.ofReal) / (2 * m * m) := by
      rw [div_le_div_iff₀ hkep hm2p]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hke] : (2:ℝ) * m * m ≤ 2 * secScale Ce qe Se) hne
    have d2 : ‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
        * weven Ce Se Co So u v x z i j k l)‖
        * wordMass ((secK Ce qe Se).map Complex.ofReal) / (2 * m * m)
        ≤ 8 / m ^ 3 := by
      rw [div_le_div_iff₀ hm2p (pow_pos hm 3)]
      have hX : ‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
          * weven Ce Se Co So u v x z i j k l)‖
        * wordMass ((secK Ce qe Se).map Complex.ofReal) * m ^ 3
        ≤ (16 / m) * m ^ 3 :=
        mul_le_mul_of_nonneg_right hnume (pow_pos hm 3).le
      have hr : (16 / m) * m ^ 3 = 8 * (2 * m * m) := by
        field_simp [hm.ne']
        ring
      rw [hr] at hX
      exact hX
    exact d1.trans d2
  have b2 : ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
      * wodd Ce Se Co So u v x z i j k l)‖
      * wordMass ((secK Co qo So).map Complex.ofReal) / (2 * secScale Co qo So)
      ≤ 8 / m ^ 3 := by
    have d1 : ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z i j k l)‖
        * wordMass ((secK Co qo So).map Complex.ofReal)
        / (2 * secScale Co qo So)
        ≤ ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
          * wodd Ce Se Co So u v x z i j k l)‖
        * wordMass ((secK Co qo So).map Complex.ofReal) / (2 * m * m) := by
      rw [div_le_div_iff₀ hkop hm2p]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hko] : (2:ℝ) * m * m ≤ 2 * secScale Co qo So) hno
    have d2 : ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
        * wodd Ce Se Co So u v x z i j k l)‖
        * wordMass ((secK Co qo So).map Complex.ofReal) / (2 * m * m)
        ≤ 8 / m ^ 3 := by
      rw [div_le_div_iff₀ hm2p (pow_pos hm 3)]
      have hX : ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
          * wodd Ce Se Co So u v x z i j k l)‖
        * wordMass ((secK Co qo So).map Complex.ofReal) * m ^ 3
        ≤ (16 / m) * m ^ 3 :=
        mul_le_mul_of_nonneg_right hnumo (pow_pos hm 3).le
      have hr : (16 / m) * m ^ 3 = 8 * (2 * m * m) := by
        field_simp [hm.ne']
        ring
      rw [hr] at hX
      exact hX
    exact d1.trans d2
  exact (add_le_add b1 b2).trans_eq (by ring)

/-- Draft (16), total: the per-pair subtraction cost is at most `24/m³` —
the module analogue of the draft's `6m⁻⁴` account, uniformly over all
sixteen pairs `(i,j,k,l)`. -/
theorem symSub_cost_bound (m Ce Se Co So qe qo u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (i j k l : Fin 2) :
    symSubCost Ce Se Co So qe qo u v x z i j k l ≤ 24 / m ^ 3 := by
  have p1 := symSub_sym_mass m Ce Se Co So qe qo u v x z hm hm1 hmu hmv hmx hmz
    hu1 hv1 hx1 hz1 hp1 hp2 i j k l
  have p2 := symSub_identity_mass m Ce Se Co So qe qo u v x z hm hm1 hmu hmv hmx hmz
    hu1 hv1 hx1 hz1 hp1 hp2 i j k l
  have p3 := symSub_secK_mass m Ce Se Co So qe qo u v x z hm hm1 hqe hqe1 hqo hqo1
    hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2 i j k l
  have total : symSubCost Ce Se Co So qe qo u v x z i j k l
      = (1 / 2) * (wordMass (weven Ce Se Co So u v x z i j k l)
          + wordMass ((weven Ce Se Co So u v x z i j k l)ᵀ))
        + (1 / 2) * (wordMass (wodd Ce Se Co So u v x z i j k l)
          + wordMass ((wodd Ce Se Co So u v x z i j k l)ᵀ))
        + (‖Matrix.trace (weven Ce Se Co So u v x z i j k l)‖
          + ‖Matrix.trace (wodd Ce Se Co So u v x z i j k l)‖)
        + (‖Matrix.trace ((secK Ce qe Se).map Complex.ofReal
            * weven Ce Se Co So u v x z i j k l)‖
          * wordMass ((secK Ce qe Se).map Complex.ofReal)
            / (2 * secScale Ce qe Se)
          + ‖Matrix.trace ((secK Co qo So).map Complex.ofReal
            * wodd Ce Se Co So u v x z i j k l)‖
          * wordMass ((secK Co qo So).map Complex.ofReal)
            / (2 * secScale Co qo So)) := by
    unfold symSubCost subCost
    ring
  rw [total]
  have h4m : (4:ℝ) / m + 4 / m + 16 / m ^ 3 ≤ 24 / m ^ 3 := by
    rw [le_div_iff₀ (pow_pos hm 3)]
    have hm2 : m * m ≤ 1 := by
      have := mul_le_mul hm1 hm1 hm.le (by norm_num : (0:ℝ) ≤ 1)
      nlinarith [this]
    field_simp [hm.ne']
    nlinarith [hm2]
  linarith [p1, p2, p3, h4m]

set_option maxHeartbeats 1600000 in
/-- Draft (19), floor inequality, even direction: on the parameter box the
signed determinant `AD + BC` dominates `k_e²·m·(B + D)`.  This is the
coefficient-side input that makes the draft's `2/(|s_o|·m)` coefficient-mass
bound available without any square root (`k_e² = secScale` is rational);
it refines the two positive summands `A, B, C, D ≥ m` by absorbing the
scale-and-sine weights of `B + D`. -/
theorem sym_det_floor_even (m Ce Se Co So qe qo u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (_hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (_hx1 : x ≤ 1) (_hz1 : z ≤ 1)
    (_hp1 : Ce * Ce + Se * Se = 1) (_hp2 : Co * Co + So * So = 1) :
    secScale Ce qe Se * m * (tabB Co qo So u v + tabD Co qo So u v)
      ≤ tabA Ce qe Se u x * tabD Co qo So u v
        + tabB Co qo So u v * tabC Ce qe Se v z := by
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hqe0 : 0 ≤ qe := hm.le.trans hqe
  have hqo0 : 0 ≤ qo := hm.le.trans hqo
  have nCo : 0 ≤ Co * Co := mul_self_nonneg Co
  have nCe : 0 ≤ Ce * Ce := mul_self_nonneg Ce
  have nqeSe : 0 ≤ qe * (Se * Se) :=
    mul_nonneg hqe0 (mul_self_nonneg Se)
  have nqoSo : 0 ≤ qo * (So * So) :=
    mul_nonneg hqo0 (mul_self_nonneg So)
  have hxp : 0 < x := lt_of_lt_of_le hm hmx
  have hzp : 0 < z := lt_of_lt_of_le hm hmz
  have nratio : 0 ≤ v / u + u / v :=
    add_nonneg (div_nonneg hvp.le hup.le) (div_nonneg hup.le hvp.le)
  have hmqe : qe * m ≤ 1 := by
    have h := mul_le_mul hqe1 hm1 hm.le (by norm_num : (0:ℝ) ≤ 1)
    linarith [h]
  have stepA : secScale Ce qe Se * m ≤ qe * Se * Se + m * Ce * Ce := by
    have e : (qe * Se * Se) * (qe * m - 1) ≤ 0 := by
      have h2 : qe * m - 1 ≤ 0 := by linarith
      nlinarith [nqeSe, h2]
    unfold secScale
    nlinarith [e]
  have stepC : secScale Ce qe Se ≤ Ce * Ce + qe * Se * Se := by
    have hqq : qe * qe - qe ≤ 0 := by nlinarith [hqe0, hqe1]
    have e : (Se * Se) * (qe * qe - qe) ≤ 0 := by
      nlinarith [mul_self_nonneg Se, hqq]
    unfold secScale
    nlinarith [e]
  have bfu : m * (v / u + u / v) ≤ x / v + z / u := by
    have f1 : v / u ≤ 1 / u := (div_le_div_iff₀ hup hup).mpr (by nlinarith [hv1, hup])
    have f2 : u / v ≤ 1 / v := (div_le_div_iff₀ hvp hvp).mpr (by nlinarith [hu1, hvp])
    have f3 : m * (1 / u) ≤ z / u := by
      rw [mul_one_div, div_le_div_iff₀ hup hup]
      exact mul_le_mul_of_nonneg_right hmz hup.le
    have f4 : m * (1 / v) ≤ x / v := by
      rw [mul_one_div, div_le_div_iff₀ hvp hvp]
      exact mul_le_mul_of_nonneg_right hmx hvp.le
    calc m * (v / u + u / v) = m * (v / u) + m * (u / v) := by ring
      _ ≤ m * (1 / u) + m * (1 / v) :=
        add_le_add (mul_le_mul_of_nonneg_left f1 hm.le)
          (mul_le_mul_of_nonneg_left f2 hm.le)
      _ ≤ z / u + x / v := add_le_add f3 f4
      _ = x / v + z / u := by ring
  have bfu2 : 2 * m ≤ x / u + z / v := by
    have g1 : m ≤ x / u := by
      rw [le_div_iff₀ hup]
      nlinarith [hmu, hmx]
    have g2 : m ≤ z / v := by
      rw [le_div_iff₀ hvp]
      nlinarith [hmz, hmv]
    nlinarith [g1, g2]
  have DET : tabA Ce qe Se u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce qe Se v z
      = Ce * Ce * Co * Co * (x / v + z / u) + qe * Se * Se * Co * Co * (u / v + v / u)
        + Ce * Ce * qo * So * So * (x / u + z / v)
        + 2 * qe * qo * Se * Se * So * So := by
    unfold tabA tabB tabC tabD
    field_simp [hup.ne', hvp.ne', hxp.ne', hzp.ne']
    ring
  have BD : tabB Co qo So u v + tabD Co qo So u v
      = Co * Co * (v / u + u / v) + 2 * qo * So * So := by
    unfold tabB tabD
    ring
  have h1 : 0 ≤ Co * Co * (v / u + u / v) := mul_nonneg nCo nratio
  have h2 : 0 ≤ m * (2 * qo * So * So) := by nlinarith [hqo0, mul_self_nonneg So]
  have h3 : 0 ≤ (Co * Co) * (Ce * Ce) := mul_nonneg nCo nCe
  have h4 : 0 ≤ (Ce * Ce) * (qo * (So * So)) := mul_nonneg nCe nqoSo
  have p2 : (m * Ce * Ce) * (Co * Co * (v / u + u / v))
      ≤ Ce * Ce * Co * Co * (x / v + z / u) := by
    calc (m * Ce * Ce) * (Co * Co * (v / u + u /v))
        = (Co * Co * (Ce * Ce)) * (m * (v / u + u / v)) := by ring
      _ ≤ (Co * Co * (Ce * Ce)) * (x / v + z / u) :=
          mul_le_mul_of_nonneg_left bfu h3
      _ = Ce * Ce * Co * Co * (x / v + z / u) := by ring
  have p4 : (Ce * Ce) * (m * (2 * qo * So * So))
      ≤ Ce * Ce * qo * So * So * (x / u + z / v) := by
    calc (Ce * Ce) * (m * (2 * qo * So * So))
        = ((Ce * Ce) * (qo * (So * So))) * (2 * m) := by ring
      _ ≤ ((Ce * Ce) * (qo * (So * So))) * (x / u + z / v) :=
          mul_le_mul_of_nonneg_left bfu2 h4
      _ = Ce * Ce * qo * So * So * (x / u + z / v) := by ring
  have p5 : (qe * Se * Se) * (m * (2 * qo * So * So))
      ≤ 2 * qe * qo * Se * Se * So * So := by
    have h6 : 0 ≤ qe * Se * Se * (qo * So * So) := by nlinarith [hqe0, hqo0]
    have h7 : (2:ℝ) * m ≤ 2 := by linarith
    have e1 : (qe * Se * Se) * (m * (2 * qo * So * So))
        = (qe * Se * Se * (qo * So * So)) * (2 * m) := by ring
    have e2 : (2:ℝ) * qe * qo * Se * Se * So * So
        = (qe * Se * Se * (qo * So * So)) * 2 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h7 h6
  calc secScale Ce qe Se * m * (tabB Co qo So u v + tabD Co qo So u v)
      = secScale Ce qe Se * m * (Co * Co * (v / u + u / v))
          + secScale Ce qe Se * (m * (2 * qo * So * So)) := by
        rw [BD]; ring
    _ ≤ (qe * Se * Se + m * Ce * Ce) * (Co * Co * (v / u + u / v))
          + (Ce * Ce + qe * Se * Se) * (m * (2 * qo * So * So)) :=
        add_le_add (mul_le_mul_of_nonneg_right stepA h1)
          (mul_le_mul_of_nonneg_right stepC h2)
    _ = (qe * Se * Se) * (Co * Co * (v / u + u / v))
          + (m * Ce * Ce) * (Co * Co * (v / u + u / v))
          + ((Ce * Ce) * (m * (2 * qo * So * So))
            + (qe * Se * Se) * (m * (2 * qo * So * So))) := by rw [add_mul, add_mul]
    _ ≤ qe * Se * Se * Co * Co * (u / v + v / u)
          + Ce * Ce * Co * Co * (x / v + z / u)
          + (Ce * Ce * qo * So * So * (x / u + z / v)
            + 2 * qe * qo * Se * Se * So * So) :=
        add_le_add (add_le_add (le_of_eq (by ring)) p2) (add_le_add p4 p5)
    _ = tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z := by rw [DET]; ring

set_option maxHeartbeats 1600000 in
/-- Draft (19), floor inequality, odd direction. -/
theorem sym_det_floor_odd (m Ce Se Co So qe qo u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (_hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (_hx1 : x ≤ 1) (_hz1 : z ≤ 1)
    (_hp1 : Ce * Ce + Se * Se = 1) (_hp2 : Co * Co + So * So = 1) :
    secScale Co qo So * m * (tabA Ce qe Se u x + tabC Ce qe Se v z)
      ≤ tabA Ce qe Se u x * tabD Co qo So u v
        + tabB Co qo So u v * tabC Ce qe Se v z := by
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hqe0 : 0 ≤ qe := hm.le.trans hqe
  have hqo0 : 0 ≤ qo := hm.le.trans hqo
  have nCo : 0 ≤ Co * Co := mul_self_nonneg Co
  have nCe : 0 ≤ Ce * Ce := mul_self_nonneg Ce
  have nqeSe : 0 ≤ qe * (Se * Se) :=
    mul_nonneg hqe0 (mul_self_nonneg Se)
  have nqoSo : 0 ≤ qo * (So * So) :=
    mul_nonneg hqo0 (mul_self_nonneg So)
  have hxp : 0 < x := lt_of_lt_of_le hm hmx
  have hzp : 0 < z := lt_of_lt_of_le hm hmz
  have nratio2 : 0 ≤ x / u + z / v :=
    add_nonneg (div_nonneg hxp.le hup.le) (div_nonneg hzp.le hvp.le)
  have hmqo : qo * m ≤ 1 := by
    have h := mul_le_mul hqo1 hm1 hm.le (by norm_num : (0:ℝ) ≤ 1)
    linarith [h]
  have stepA : secScale Co qo So * m ≤ qo * So * So + m * Co * Co := by
    have e : (qo * So * So) * (qo * m - 1) ≤ 0 := by
      have h2 : qo * m - 1 ≤ 0 := by linarith
      nlinarith [nqoSo, h2]
    unfold secScale
    nlinarith [e]
  have stepC : secScale Co qo So ≤ Co * Co + qo * So * So := by
    have hqq : qo * qo - qo ≤ 0 := by nlinarith [hqo0, hqo1]
    have e : (So * So) * (qo * qo - qo) ≤ 0 := by
      nlinarith [mul_self_nonneg So, hqq]
    unfold secScale
    nlinarith [e]
  have bfu : m * (x / u + z / v) ≤ x / v + z / u := by
    have f1 : m * x / u ≤ x / v := by
      rw [div_le_div_iff₀ hup hvp]
      have c1 : m * x * v ≤ m * x := by
        calc m * x * v = (m * x) * v := by ring
          _ ≤ (m * x) * 1 := mul_le_mul_of_nonneg_left hv1 (mul_nonneg hm.le hxp.le)
          _ = m * x := by ring
      have c2 : m * x ≤ x * u := by
        calc m * x = x * m := by ring
          _ ≤ x * u := mul_le_mul_of_nonneg_left hmu hxp.le
      linarith
    have f2 : m * z / v ≤ z / u := by
      rw [div_le_div_iff₀ hvp hup]
      have c1 : m * z * u ≤ m * z := by
        calc m * z * u = (m * z) * u := by ring
          _ ≤ (m * z) * 1 := mul_le_mul_of_nonneg_left hu1 (mul_nonneg hm.le hzp.le)
          _ = m * z := by ring
      have c2 : m * z ≤ z * v := by
        calc m * z = z * m := by ring
          _ ≤ z * v := mul_le_mul_of_nonneg_left hmv hzp.le
      linarith
    calc m * (x / u + z / v) = m * x / u + m * z / v := by ring
      _ ≤ x / v + z / u := add_le_add f1 f2
  have bfu2 : 2 * m ≤ u / v + v / u := by
    have g1 : m ≤ u / v := by
      rw [le_div_iff₀ hvp]
      nlinarith [hmu, hmv]
    have g2 : m ≤ v / u := by
      rw [le_div_iff₀ hup]
      nlinarith [hmv, hmu]
    nlinarith [g1, g2]
  have DET : tabA Ce qe Se u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce qe Se v z
      = Ce * Ce * Co * Co * (x / v + z / u) + qe * Se * Se * Co * Co * (u / v + v / u)
        + Ce * Ce * qo * So * So * (x / u + z / v)
        + 2 * qe * qo * Se * Se * So * So := by
    unfold tabA tabB tabC tabD
    field_simp [hup.ne', hvp.ne', hxp.ne', hzp.ne']
    ring
  have AC : tabA Ce qe Se u x + tabC Ce qe Se v z
      = Ce * Ce * (x / u + z / v) + 2 * qe * Se * Se := by
    unfold tabA tabC
    field_simp [hup.ne', hvp.ne', hxp.ne', hzp.ne']
    ring
  have h1 : 0 ≤ Ce * Ce * (x / u + z / v) := mul_nonneg nCe nratio2
  have h2 : 0 ≤ m * (2 * qe * Se * Se) := by nlinarith [hqe0, mul_self_nonneg Se]
  have h3 : 0 ≤ (Ce * Ce) * (Co * Co) := mul_nonneg nCe nCo
  have h4 : 0 ≤ (Co * Co) * (qe * (Se * Se)) := mul_nonneg nCo nqeSe
  have p2 : (m * Co * Co) * (Ce * Ce * (x / u + z / v))
      ≤ Ce * Ce * Co * Co * (x / v + z / u) := by
    calc (m * Co * Co) * (Ce * Ce * (x / u + z / v))
        = ((Ce * Ce) * (Co * Co)) * (m * (x / u + z / v)) := by ring
      _ ≤ ((Ce * Ce) * (Co * Co)) * (x / v + z / u) :=
          mul_le_mul_of_nonneg_left bfu h3
      _ = Ce * Ce * Co * Co * (x / v + z / u) := by ring
  have p4 : (Co * Co) * (m * (2 * qe * Se * Se))
      ≤ Co * Co * qe * Se * Se * (u / v + v / u) := by
    calc (Co * Co) * (m * (2 * qe * Se * Se))
        = ((Co * Co) * (qe * (Se * Se))) * (2 * m) := by ring
      _ ≤ ((Co * Co) * (qe * (Se * Se))) * (u / v + v / u) :=
          mul_le_mul_of_nonneg_left bfu2 h4
      _ = Co * Co * qe * Se * Se * (u / v + v / u) := by ring
  have p5 : (qo * So * So) * (m * (2 * qe * Se * Se))
      ≤ 2 * qe * qo * Se * Se * So * So := by
    have h6 : 0 ≤ qo * So * So * (qe * Se * Se) := by nlinarith [hqo0, hqe0]
    have h7 : (2:ℝ) * m ≤ 2 := by linarith
    have e1 : (qo * So * So) * (m * (2 * qe * Se * Se))
        = (qo * So * So * (qe * Se * Se)) * (2 * m) := by ring
    have e2 : (2:ℝ) * qe * qo * Se * Se * So * So
        = (qo * So * So * (qe * Se * Se)) * 2 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h7 h6
  calc secScale Co qo So * m * (tabA Ce qe Se u x + tabC Ce qe Se v z)
      = secScale Co qo So * m * (Ce * Ce * (x / u + z / v))
          + secScale Co qo So * (m * (2 * qe * Se * Se)) := by
        rw [AC]; ring
    _ ≤ (qo * So * So + m * Co * Co) * (Ce * Ce * (x / u + z / v))
          + (Co * Co + qo * So * So) * (m * (2 * qe * Se * Se)) :=
        add_le_add (mul_le_mul_of_nonneg_right stepA h1)
          (mul_le_mul_of_nonneg_right stepC h2)
    _ = (qo * So * So) * (Ce * Ce * (x / u + z / v))
          + (m * Co * Co) * (Ce * Ce * (x / u + z / v))
          + ((Co * Co) * (m * (2 * qe * Se * Se))
            + (qo * So * So) * (m * (2 * qe * Se * Se))) := by rw [add_mul, add_mul]
    _ ≤ Ce * Ce * qo * So * So * (x / u + z / v)
          + Ce * Ce * Co * Co * (x / v + z / u)
          + (Co * Co * qe * Se * Se * (u / v + v / u)
            + 2 * qe * qo * Se * Se * So * So) :=
        add_le_add (add_le_add (le_of_eq (by ring)) p2) (add_le_add p4 p5)
    _ = tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z := by rw [DET]; ring

set_option maxHeartbeats 1600000 in
/-- Draft (19), even direction: the coefficient mass of the two-term
inversion combination of `sym_inversion_even` (the absolute coefficients on
`R₀` and `R₃`) is at most `2/(δ·m)` whenever `δ ≤ |s_o|` — the draft's
factor `2k_e(B+D)/(|s_o|(AD+BC)) ≤ 2/(|s_o|·m) ≤ 2/(δ·m)`, here with the
rational `k_e² = secScale` in place of `k_e`. -/
theorem sym_inversion_coeff_mass_even (m Ce Se Co So qe qo u v x z δ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (hδ : 0 < δ) (hso : δ ≤ |So|) :
    |2 * secScale Ce qe Se * tabD Co qo So u v
        / (So * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))|
      + |2 * secScale Ce qe Se * tabB Co qo So u v
        / (So * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))|
      ≤ 2 / (δ * m) := by
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hSoN : So ≠ 0 := by
    intro h
    rw [h, abs_zero] at hso
    linarith
  have hSoP : 0 < |So| := abs_pos.mpr hSoN
  have hBm : m ≤ tabB Co qo So u v :=
    (tabB_bounds m Co qo So u v hm hm1 hqo hqo1 hup hmu hu1 hmv hv1 hp2).1
  have hDm : m ≤ tabD Co qo So u v :=
    (tabD_bounds m Co qo So u v hm hm1 hqo hqo1 hvp hmv hv1 hmu hu1 hp2).1
  have hf := sym_det_floor_even m Ce Se Co So qe qo u v x z hm hm1 hqe hqe1 hqo hqo1
    hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2
  have hdetpos : 0 < tabA Ce qe Se u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce qe Se v z := by
    have hke := secScale_ge Ce qe Se m hm hm1 hqe hp1
    have nBD : 0 ≤ tabB Co qo So u v + tabD Co qo So u v := by
      nlinarith [hBm, hDm, hm.le]
    have nmm : 0 ≤ m * m * m := by nlinarith [hm]
    have s2 : m * m * m * (m + m)
        ≤ m * m * m * (tabB Co qo So u v + tabD Co qo So u v) :=
      mul_le_mul_of_nonneg_left (add_le_add hBm hDm) nmm
    have s1 : m * m * m * (tabB Co qo So u v + tabD Co qo So u v)
        ≤ secScale Ce qe Se * m * (tabB Co qo So u v + tabD Co qo So u v) := by
      have h := mul_le_mul_of_nonneg_right hke (mul_nonneg hm.le nBD)
      calc m * m * m * (tabB Co qo So u v + tabD Co qo So u v)
          = (m * m) * (m * (tabB Co qo So u v + tabD Co qo So u v)) := by ring
        _ ≤ secScale Ce qe Se * (m * (tabB Co qo So u v + tabD Co qo So u v)) := h
        _ = secScale Ce qe Se * m * (tabB Co qo So u v + tabD Co qo So u v) := by ring
    have s3 : m * m * m * (m + m) = 2 * m * m * m * m := by ring
    have fin : 2 * m * m * m * m
        ≤ tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z := by
      rw [← s3]
      exact s2.trans (s1.trans hf)
    have mp : 0 < m * m := mul_pos hm hm
    have pos : 0 < 2 * m * m * m * m := by
      have := mul_pos mp mp
      nlinarith [this]
    linarith [fin, pos]
  have hnumD : 0 ≤ 2 * secScale Ce qe Se * tabD Co qo So u v :=
    mul_nonneg (mul_nonneg (by norm_num) (secScale_nonneg Ce qe Se))
      (by nlinarith [hDm, hm.le])
  have hnumB : 0 ≤ 2 * secScale Ce qe Se * tabB Co qo So u v :=
    mul_nonneg (mul_nonneg (by norm_num) (secScale_nonneg Ce qe Se))
      (by nlinarith [hBm, hm.le])
  have h2ke : 0 ≤ 2 * secScale Ce qe Se :=
    mul_nonneg (by norm_num) (secScale_nonneg Ce qe Se)
  have hDpos : 0 ≤ tabD Co qo So u v := by nlinarith [hDm, hm.le]
  have hBpos : 0 ≤ tabB Co qo So u v := by nlinarith [hBm, hm.le]
  have e1 : |2 * secScale Ce qe Se * tabD Co qo So u v
      / (So * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z))|
      = 2 * secScale Ce qe Se * tabD Co qo So u v
        / (|So| * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z)) := by
    have hnum : |2 * secScale Ce qe Se * tabD Co qo So u v|
        = 2 * secScale Ce qe Se * tabD Co qo So u v := by
      rw [abs_mul, abs_of_nonneg h2ke, abs_of_nonneg hDpos]
    have hden : |So * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z)|
        = |So| * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z) := by
      rw [abs_mul, abs_of_pos hdetpos]
    rw [abs_div, hnum, hden]
  have e2 : |2 * secScale Ce qe Se * tabB Co qo So u v
      / (So * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z))|
      = 2 * secScale Ce qe Se * tabB Co qo So u v
        / (|So| * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z)) := by
    have hnum : |2 * secScale Ce qe Se * tabB Co qo So u v|
        = 2 * secScale Ce qe Se * tabB Co qo So u v := by
      rw [abs_mul, abs_of_nonneg h2ke, abs_of_nonneg hBpos]
    have hden : |So * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z)|
        = |So| * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z) := by
      rw [abs_mul, abs_of_pos hdetpos]
    rw [abs_div, hnum, hden]
  rw [e1, e2]
  have comb : 2 * secScale Ce qe Se * tabD Co qo So u v
        / (|So| * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))
      + 2 * secScale Ce qe Se * tabB Co qo So u v
        / (|So| * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))
      = 2 * secScale Ce qe Se * (tabD Co qo So u v + tabB Co qo So u v)
        / (|So| * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z)) := by ring
  rw [comb]
  have key : 2 * secScale Ce qe Se * (tabD Co qo So u v + tabB Co qo So u v)
      / (|So| * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z))
      ≤ 2 / (|So| * m) := by
    rw [div_le_div_iff₀ (mul_pos hSoP hdetpos) (mul_pos hSoP hm)]
    have hnn : (0:ℝ) ≤ 2 * |So| := by nlinarith [hSoP]
    have c2 : (2 * |So|) * (secScale Ce qe Se * m
          * (tabB Co qo So u v + tabD Co qo So u v))
        ≤ (2 * |So|) * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z) :=
      mul_le_mul_of_nonneg_left hf hnn
    calc 2 * secScale Ce qe Se * (tabD Co qo So u v + tabB Co qo So u v)
          * (|So| * m)
        = (2 * |So|) * (secScale Ce qe Se * m
            * (tabB Co qo So u v + tabD Co qo So u v)) := by ring
      _ ≤ (2 * |So|) * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z) := c2
      _ = 2 * (|So| * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z)) := by ring
  exact key.trans (div_le_div_iff₀ (mul_pos hSoP hm) (mul_pos hδ hm) |>.mpr
    (by nlinarith [hso, hm.le]))

set_option maxHeartbeats 1600000 in
/-- Draft (19), odd direction: the coefficient mass of the two-term
inversion combination of `sym_inversion_odd` is at most `2/(δ·m)` whenever
`δ ≤ |s_e|`. -/
theorem sym_inversion_coeff_mass_odd (m Ce Se Co So qe qo u v x z δ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (hδ : 0 < δ) (hse : δ ≤ |Se|) :
    |2 * secScale Co qo So * tabA Ce qe Se u x
        / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))|
      + |2 * secScale Co qo So * tabC Ce qe Se v z
        / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))|
      ≤ 2 / (δ * m) := by
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hSeN : Se ≠ 0 := by
    intro h
    rw [h, abs_zero] at hse
    linarith
  have hSeP : 0 < |Se| := abs_pos.mpr hSeN
  have hAm : m ≤ tabA Ce qe Se u x :=
    (tabA_bounds m Ce qe Se u x hm hm1 hqe hqe1 hup hmu hu1 hmx hx1 hp1).1
  have hCm : m ≤ tabC Ce qe Se v z :=
    (tabC_bounds m Ce qe Se v z hm hm1 hqe hqe1 hvp hmv hv1 hmz hz1 hp1).1
  have hf := sym_det_floor_odd m Ce Se Co So qe qo u v x z hm hm1 hqe hqe1 hqo hqo1
    hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2
  have hdetpos : 0 < tabA Ce qe Se u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce qe Se v z := by
    have hko := secScale_ge Co qo So m hm hm1 hqo hp2
    have hBm : m ≤ tabB Co qo So u v :=
      (tabB_bounds m Co qo So u v hm hm1 hqo hqo1 hup hmu hu1 hmv hv1 hp2).1
    have hDm : m ≤ tabD Co qo So u v :=
      (tabD_bounds m Co qo So u v hm hm1 hqo hqo1 hvp hmv hv1 hmu hu1 hp2).1
    have nAC : 0 ≤ tabA Ce qe Se u x + tabC Ce qe Se v z := by
      nlinarith [hAm, hCm, hm.le]
    have nmm : 0 ≤ m * m * m := by nlinarith [hm]
    have s2 : m * m * m * (m + m)
        ≤ m * m * m * (tabA Ce qe Se u x + tabC Ce qe Se v z) :=
      mul_le_mul_of_nonneg_left (add_le_add hAm hCm) nmm
    have s1 : m * m * m * (tabA Ce qe Se u x + tabC Ce qe Se v z)
        ≤ secScale Co qo So * m * (tabA Ce qe Se u x + tabC Ce qe Se v z) := by
      have h := mul_le_mul_of_nonneg_right hko (mul_nonneg hm.le nAC)
      calc m * m * m * (tabA Ce qe Se u x + tabC Ce qe Se v z)
          = (m * m) * (m * (tabA Ce qe Se u x + tabC Ce qe Se v z)) := by ring
        _ ≤ secScale Co qo So * (m * (tabA Ce qe Se u x + tabC Ce qe Se v z)) := h
        _ = secScale Co qo So * m * (tabA Ce qe Se u x + tabC Ce qe Se v z) := by ring
    have s3 : m * m * m * (m + m) = 2 * m * m * m * m := by ring
    have fin : 2 * m * m * m * m
        ≤ tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z := by
      rw [← s3]
      exact s2.trans (s1.trans hf)
    have mp : 0 < m * m := mul_pos hm hm
    have pos : 0 < 2 * m * m * m * m := by
      have := mul_pos mp mp
      nlinarith [this]
    linarith [fin, pos]
  have hnumA : 0 ≤ 2 * secScale Co qo So * tabA Ce qe Se u x :=
    mul_nonneg (mul_nonneg (by norm_num) (secScale_nonneg Co qo So))
      (by nlinarith [hAm, hm.le])
  have hnumC : 0 ≤ 2 * secScale Co qo So * tabC Ce qe Se v z :=
    mul_nonneg (mul_nonneg (by norm_num) (secScale_nonneg Co qo So))
      (by nlinarith [hCm, hm.le])
  have h2ko : 0 ≤ 2 * secScale Co qo So :=
    mul_nonneg (by norm_num) (secScale_nonneg Co qo So)
  have hApos : 0 ≤ tabA Ce qe Se u x := by nlinarith [hAm, hm.le]
  have hCpos : 0 ≤ tabC Ce qe Se v z := by nlinarith [hCm, hm.le]
  have e1 : |2 * secScale Co qo So * tabA Ce qe Se u x
      / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z))|
      = 2 * secScale Co qo So * tabA Ce qe Se u x
        / (|Se| * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z)) := by
    have hnum : |2 * secScale Co qo So * tabA Ce qe Se u x|
        = 2 * secScale Co qo So * tabA Ce qe Se u x := by
      rw [abs_mul, abs_of_nonneg h2ko, abs_of_nonneg hApos]
    have hden : |Se * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z)|
        = |Se| * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z) := by
      rw [abs_mul, abs_of_pos hdetpos]
    rw [abs_div, hnum, hden]
  have e2 : |2 * secScale Co qo So * tabC Ce qe Se v z
      / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z))|
      = 2 * secScale Co qo So * tabC Ce qe Se v z
        / (|Se| * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z)) := by
    have hnum : |2 * secScale Co qo So * tabC Ce qe Se v z|
        = 2 * secScale Co qo So * tabC Ce qe Se v z := by
      rw [abs_mul, abs_of_nonneg h2ko, abs_of_nonneg hCpos]
    have hden : |Se * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z)|
        = |Se| * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z) := by
      rw [abs_mul, abs_of_pos hdetpos]
    rw [abs_div, hnum, hden]
  rw [e1, e2]
  have comb : 2 * secScale Co qo So * tabA Ce qe Se u x
        / (|Se| * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))
      + 2 * secScale Co qo So * tabC Ce qe Se v z
        / (|Se| * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))
      = 2 * secScale Co qo So * (tabA Ce qe Se u x + tabC Ce qe Se v z)
        / (|Se| * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z)) := by ring
  rw [comb]
  have key : 2 * secScale Co qo So * (tabA Ce qe Se u x + tabC Ce qe Se v z)
      / (|Se| * (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z))
      ≤ 2 / (|Se| * m) := by
    rw [div_le_div_iff₀ (mul_pos hSeP hdetpos) (mul_pos hSeP hm)]
    have hnn : (0:ℝ) ≤ 2 * |Se| := by nlinarith [hSeP]
    have c2 : (2 * |Se|) * (secScale Co qo So * m
          * (tabA Ce qe Se u x + tabC Ce qe Se v z))
        ≤ (2 * |Se|) * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z) :=
      mul_le_mul_of_nonneg_left hf hnn
    calc 2 * secScale Co qo So * (tabA Ce qe Se u x + tabC Ce qe Se v z)
          * (|Se| * m)
        = (2 * |Se|) * (secScale Co qo So * m
            * (tabA Ce qe Se u x + tabC Ce qe Se v z)) := by ring
      _ ≤ (2 * |Se|) * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z) := c2
      _ = 2 * (|Se| * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z)) := by ring
  exact key.trans (div_le_div_iff₀ (mul_pos hSeP hm) (mul_pos hδ hm) |>.mpr
    (by nlinarith [hse, hm.le]))

/-- Draft (19), even-direction budget: the full expression mass of the
even lifted symmetric direction — the absolute inversion coefficients times
the per-pair subtraction costs of `R₀` and `R₃` — is at most
`48·δ⁻¹·m⁻⁴` on the box with `δ ≤ |s_o|`.  This is the module analogue of
the draft's `12δ⁻¹m⁻⁵` (the draft multiplies `2/(δm)` with `6m⁻⁴`; the
module multiplies the same `2/(δm)` factor with its `24/m³` cost). -/
theorem sym_direction_budget_even (m Ce Se Co So qe qo u v x z δ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (hδ : 0 < δ) (hso : δ ≤ |So|) :
    |2 * secScale Ce qe Se * tabD Co qo So u v
        / (So * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))|
      * symSubCost Ce Se Co So qe qo u v x z 0 0 0 0
    + |2 * secScale Ce qe Se * tabB Co qo So u v
        / (So * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))|
      * symSubCost Ce Se Co So qe qo u v x z 0 1 0 1
      ≤ 48 / (δ * m ^ 4) := by
  have h1 := sym_inversion_coeff_mass_even m Ce Se Co So qe qo u v x z δ hm hm1
    hqe hqe1 hqo hqo1 hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2 hδ hso
  have h2 := symSub_cost_bound m Ce Se Co So qe qo u v x z hm hm1 hqe hqe1 hqo hqo1
    hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2 0 0 0 0
  have h3 := symSub_cost_bound m Ce Se Co So qe qo u v x z hm hm1 hqe hqe1 hqo hqo1
    hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2 0 1 0 1
  have h24 : (0:ℝ) ≤ 24 / m ^ 3 := div_nonneg (by norm_num) (pow_pos hm 3).le
  have h2δm : (0:ℝ) ≤ 2 / (δ * m) := div_nonneg (by norm_num) (mul_pos hδ hm).le
  calc |2 * secScale Ce qe Se * tabD Co qo So u v
          / (So * (tabA Ce qe Se u x * tabD Co qo So u v
              + tabB Co qo So u v * tabC Ce qe Se v z))|
        * symSubCost Ce Se Co So qe qo u v x z 0 0 0 0
      + |2 * secScale Ce qe Se * tabB Co qo So u v
          / (So * (tabA Ce qe Se u x * tabD Co qo So u v
              + tabB Co qo So u v * tabC Ce qe Se v z))|
        * symSubCost Ce Se Co So qe qo u v x z 0 1 0 1
      ≤ |2 * secScale Ce qe Se * tabD Co qo So u v
            / (So * (tabA Ce qe Se u x * tabD Co qo So u v
                + tabB Co qo So u v * tabC Ce qe Se v z))|
          * (24 / m ^ 3)
        + |2 * secScale Ce qe Se * tabB Co qo So u v
            / (So * (tabA Ce qe Se u x * tabD Co qo So u v
                + tabB Co qo So u v * tabC Ce qe Se v z))|
          * (24 / m ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
    _ = (|2 * secScale Ce qe Se * tabD Co qo So u v
            / (So * (tabA Ce qe Se u x * tabD Co qo So u v
                + tabB Co qo So u v * tabC Ce qe Se v z))|
        + |2 * secScale Ce qe Se * tabB Co qo So u v
            / (So * (tabA Ce qe Se u x * tabD Co qo So u v
                + tabB Co qo So u v * tabC Ce qe Se v z))|)
        * (24 / m ^ 3) := by ring
    _ ≤ 2 / (δ * m) * (24 / m ^ 3) :=
        mul_le_mul h1 (le_refl _) h24 h2δm
    _ = 48 / (δ * m ^ 4) := by
        field_simp [hδ.ne', hm.ne', (pow_pos hm 3).ne']
        ring

/-- Draft (19), odd-direction budget. -/
theorem sym_direction_budget_odd (m Ce Se Co So qe qo u v x z δ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (hδ : 0 < δ) (hse : δ ≤ |Se|) :
    |2 * secScale Co qo So * tabA Ce qe Se u x
        / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))|
      * symSubCost Ce Se Co So qe qo u v x z 0 1 0 1
    + |2 * secScale Co qo So * tabC Ce qe Se v z
        / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))|
      * symSubCost Ce Se Co So qe qo u v x z 0 0 0 0
      ≤ 48 / (δ * m ^ 4) := by
  have h1 := sym_inversion_coeff_mass_odd m Ce Se Co So qe qo u v x z δ hm hm1
    hqe hqe1 hqo hqo1 hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2 hδ hse
  have h2 := symSub_cost_bound m Ce Se Co So qe qo u v x z hm hm1 hqe hqe1 hqo hqo1
    hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2 0 1 0 1
  have h3 := symSub_cost_bound m Ce Se Co So qe qo u v x z hm hm1 hqe hqe1 hqo hqo1
    hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2 0 0 0 0
  have h24 : (0:ℝ) ≤ 24 / m ^ 3 := div_nonneg (by norm_num) (pow_pos hm 3).le
  have h2δm : (0:ℝ) ≤ 2 / (δ * m) := div_nonneg (by norm_num) (mul_pos hδ hm).le
  calc |2 * secScale Co qo So * tabA Ce qe Se u x
          / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
              + tabB Co qo So u v * tabC Ce qe Se v z))|
        * symSubCost Ce Se Co So qe qo u v x z 0 1 0 1
      + |2 * secScale Co qo So * tabC Ce qe Se v z
          / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
              + tabB Co qo So u v * tabC Ce qe Se v z))|
        * symSubCost Ce Se Co So qe qo u v x z 0 0 0 0
      ≤ |2 * secScale Co qo So * tabA Ce qe Se u x
            / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
                + tabB Co qo So u v * tabC Ce qe Se v z))|
          * (24 / m ^ 3)
        + |2 * secScale Co qo So * tabC Ce qe Se v z
            / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
                + tabB Co qo So u v * tabC Ce qe Se v z))|
          * (24 / m ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
    _ = (|2 * secScale Co qo So * tabA Ce qe Se u x
            / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
                + tabB Co qo So u v * tabC Ce qe Se v z))|
        + |2 * secScale Co qo So * tabC Ce qe Se v z
            / (Se * (tabA Ce qe Se u x * tabD Co qo So u v
                + tabB Co qo So u v * tabC Ce qe Se v z))|)
        * (24 / m ^ 3) := by ring
    _ ≤ 2 / (δ * m) * (24 / m ^ 3) :=
        mul_le_mul h1 (le_refl _) h24 h2δm
    _ = 48 / (δ * m ^ 4) := by
        field_simp [hδ.ne', hm.ne', (pow_pos hm 3).ne']
        ring

/-- Draft (18), sqrt-free scaled upgrade, even direction: the rational
multiple `k_e²·S_e` of the draft's normalized direction `S_e/k_e` (namely
`k_e²·S_e = k_e³·(S_e/k_e)`) is the same two-term rational combination of
`R₀, R₃` with the leading coefficient multiplied by `k_e²`; the draft's
`1/k_e` normalization itself would need `Real.sqrt` and stays a tracked
residual. -/
theorem sym_inversion_even_scaled (Ce Se Co So qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hke : secScale Ce qe Se ≠ 0) (hko : secScale Co qo So ≠ 0)
    (hso : So ≠ 0) (hse : Se ≠ 0)
    (hnd : tabA Ce qe Se u x * tabD Co qo So u v
        + tabB Co qo So u v * tabC Ce qe Se v z ≠ 0) :
    (Complex.ofReal (secScale Ce qe Se))
      • evenLift ((secSdir Ce qe Se).map Complex.ofReal)
      = Complex.ofReal (secScale Ce qe Se
        * (4 * secScale Ce qe Se * secScale Co qo So
            / (So * Se * (tabA Ce qe Se u x * tabD Co qo So u v
                + tabB Co qo So u v * tabC Ce qe Se v z))))
        • (Complex.ofReal (Se * tabD Co qo So u v / (2 * secScale Co qo So))
          • symSub Ce Se Co So qe qo u v x z 0 0 0 0
          - Complex.ofReal (Se * tabB Co qo So u v / (2 * secScale Co qo So))
            • symSub Ce Se Co So qe qo u v x z 0 1 0 1) := by
  have h := sym_inversion_even Ce Se Co So qe qo u v x z hu hv hx hz hke hko hso hse hnd
  refine (congrArg (fun X =>
    (Complex.ofReal (secScale Ce qe Se)) • X) h).trans ?_
  rw [smul_smul, ← Complex.ofReal_mul]

/-- Draft (18), sqrt-free scaled upgrade, odd direction. -/
theorem sym_inversion_odd_scaled (Ce Se Co So qe qo u v x z : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (hke : secScale Ce qe Se ≠ 0) (hko : secScale Co qo So ≠ 0)
    (hso : So ≠ 0) (hse : Se ≠ 0)
    (hnd : tabA Ce qe Se u x * tabD Co qo So u v
        + tabB Co qo So u v * tabC Ce qe Se v z ≠ 0) :
    (Complex.ofReal (secScale Co qo So))
      • oddLift ((secSdir Co qo So).map Complex.ofReal)
      = Complex.ofReal (secScale Co qo So
        * (4 * secScale Ce qe Se * secScale Co qo So
            / (So * Se * (tabA Ce qe Se u x * tabD Co qo So u v
                + tabB Co qo So u v * tabC Ce qe Se v z))))
        • (Complex.ofReal (So * tabA Ce qe Se u x / (2 * secScale Ce qe Se))
          • symSub Ce Se Co So qe qo u v x z 0 1 0 1
          - Complex.ofReal (-(So * tabC Ce qe Se v z / (2 * secScale Ce qe Se)))
            • symSub Ce Se Co So qe qo u v x z 0 0 0 0) := by
  have h := sym_inversion_odd Ce Se Co So qe qo u v x z hu hv hx hz hke hko hso hse hnd
  refine (congrArg (fun X =>
    (Complex.ofReal (secScale Co qo So)) • X) h).trans ?_
  rw [smul_smul, ← Complex.ofReal_mul]

/-! ## Draft (22), second block: the Neumann inversion budget, module form

The draft's Neumann step after (23): when the selection error operator
satisfies `‖𝒯 − I‖ ≤ 32·B₀·d` and the right side is at most `1/2`, its
Neumann inverse has norm at most two, and composing the reference
coefficient selection (mass `B₀ = 24m⁻³` of (22)) with that inverse
recovers every target exactly with mass at most `2B₀ = 48m⁻³`.  The
module carries no operator on the target matrix space, so the step is
transplanted to the module's own mass world: the error is a two-by-two
complex matrix `E` measured in the *column* ℓ¹ mass — the induced
operator mass for the entrywise ℓ¹ coefficient accounting of `wordMass`,
in which the unit has column mass one, as in the draft's operator-norm
semantics.  Invertibility of `1 − E` comes from the exact determinant
floor `|det (1 − E)| ≥ 1/4`, the column-mass bound `≤ 2` from the
absorbing identity `S = 1 + S·E` (the first Neumann step, no topology),
and the composition bound `wordMass (S·M) ≤ 2 · wordMass M` is the
module form of the draft's `mass(σ ∘ A) ≤ mass(σ) · ‖A‖`.  With the
reference budget mass `B₀ = 24/m³` this recovers the draft's constant
`2B₀ = 48/m³` exactly; the stand-in character (error matrix in place of
the selection operator `𝒯`) is recorded in the workspace README. -/

section NeumannBudget

/-- Draft (22) Neumann inversion, module form: if the error matrix `E`
has column-ℓ¹ mass at most `1/2` (the ℓ¹-induced operator budget), then
`1 − E` is invertible with determinant of modulus at least `1/4`, and
its inverse — the module stand-in for the Neumann inverse of `𝒯` — has
column-ℓ¹ mass at most `2`, the draft's "norm at most two". -/
theorem neumann_inv_colMass_le (E : Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ k, ∑ i, ‖E i k‖ ≤ 1 / 2) :
    (1 - E)⁻¹ * (1 - E) = 1 ∧ (1 - E) * (1 - E)⁻¹ = 1
      ∧ ∀ k, ∑ i, ‖(1 - E)⁻¹ i k‖ ≤ 2 := by
  -- entrywise bound from the column mass
  have he00 : ‖E 0 0‖ ≤ 1 / 2 := by
    have h := hE 0
    have hn : (0:ℝ) ≤ ‖E 1 0‖ := norm_nonneg _
    simp only [Fin.sum_univ_two] at h
    linarith
  have he01 : ‖E 0 1‖ ≤ 1 / 2 := by
    have h := hE 1
    have hn : (0:ℝ) ≤ ‖E 1 1‖ := norm_nonneg _
    simp only [Fin.sum_univ_two] at h
    linarith
  have he10 : ‖E 1 0‖ ≤ 1 / 2 := by
    have h := hE 0
    have hn : (0:ℝ) ≤ ‖E 0 0‖ := norm_nonneg _
    simp only [Fin.sum_univ_two] at h
    linarith
  have he11 : ‖E 1 1‖ ≤ 1 / 2 := by
    have h := hE 1
    have hn : (0:ℝ) ≤ ‖E 0 1‖ := norm_nonneg _
    simp only [Fin.sum_univ_two] at h
    linarith
  have hcol0 : ‖E 0 0‖ + ‖E 1 0‖ ≤ 1 / 2 := by
    have h := hE 0
    simp only [Fin.sum_univ_two] at h
    linarith [he00, he10]
  have hcol1 : ‖E 0 1‖ + ‖E 1 1‖ ≤ 1 / 2 := by
    have h := hE 1
    simp only [Fin.sum_univ_two] at h
    linarith [he01, he11]
  -- reverse-triangle lower bounds for the diagonal entries of 1 - E
  have hX : 1 - ‖E 0 0‖ ≤ ‖1 - E 0 0‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (E 0 0)
    rw [norm_one] at h1
    have h2 : 0 ≤ 1 - ‖E 0 0‖ := by linarith
    linarith
  have hY : 1 - ‖E 1 1‖ ≤ ‖1 - E 1 1‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (E 1 1)
    rw [norm_one] at h1
    have h2 : 0 ≤ 1 - ‖E 1 1‖ := by linarith
    linarith
  -- exact determinant floor 1/4
  have hdetabs : 1 / 4 ≤ ‖(1 - E : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
    have hexp : (1 - E : Matrix (Fin 2) (Fin 2) ℂ).det
        = (1 - E 0 0) * (1 - E 1 1) - E 0 1 * E 1 0 := by
      rw [Matrix.det_fin_two]
      simp [Matrix.sub_apply, Matrix.one_apply]
    have hbc : ‖E 0 1‖ * ‖E 1 0‖
        ≤ (1 / 2 - ‖E 1 1‖) * (1 / 2 - ‖E 0 0‖) := by
      refine mul_le_mul (by linarith) (by linarith) (by positivity)
        (by linarith)
    have hq : 1 / 4 ≤ (1 - ‖E 0 0‖) * (1 - ‖E 1 1‖) - ‖E 0 1‖ * ‖E 1 0‖ := by
      have hsum : ‖E 0 0‖ + ‖E 1 1‖ ≤ 1 := by linarith
      nlinarith [hbc, hsum]
    have hge : (1 - ‖E 0 0‖) * (1 - ‖E 1 1‖) - ‖E 0 1‖ * ‖E 1 0‖
        ≤ ‖(1 - E 0 0) * (1 - E 1 1) - E 0 1 * E 1 0‖ := by
      have hn := norm_sub_norm_le ((1 - E 0 0) * (1 - E 1 1)) (E 0 1 * E 1 0)
      rw [norm_mul, norm_mul] at hn
      have hstep : (1 - ‖E 0 0‖) * (1 - ‖E 1 1‖) ≤ ‖1 - E 0 0‖ * ‖1 - E 1 1‖ := by
        have hn1 : 0 ≤ 1 - ‖E 1 1‖ := by linarith
        have hn2 : 0 ≤ ‖1 - E 0 0‖ := norm_nonneg _
        exact mul_le_mul hX hY hn1 hn2
      linarith
    rw [hexp]
    exact le_trans hq hge
  have hdetne : (1 - E : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hdetabs
    norm_num at hdetabs
  have hunit : IsUnit (1 - E : Matrix (Fin 2) (Fin 2) ℂ).det :=
    isUnit_iff_ne_zero.mpr hdetne
  have hleft : (1 - E)⁻¹ * (1 - E) = 1 := Matrix.nonsing_inv_mul (1 - E) hunit
  have hright : (1 - E) * (1 - E)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - E) hunit
  -- the absorbing identity (first Neumann step): S = 1 + S * E
  have hSub : (1 - E)⁻¹ - (1 - E)⁻¹ * E = 1 := by
    have h := Matrix.nonsing_inv_mul (1 - E) hunit
    rw [mul_sub, mul_one] at h
    exact h
  have hS : (1 - E)⁻¹ = 1 + (1 - E)⁻¹ * E := by
    calc (1 - E)⁻¹
        = ((1 - E)⁻¹ - (1 - E)⁻¹ * E) + (1 - E)⁻¹ * E := by noncomm_ring
      _ = 1 + (1 - E)⁻¹ * E := by rw [hSub]
  -- the column mass of the unit is one
  have hone : ∀ k, ∑ i, ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i k‖ = 1 := by
    intro k
    fin_cases k <;> simp [Fin.sum_univ_two, Matrix.one_apply]
  -- absorbing bound: every column of S has mass at most 1 + cmax / 2
  have hcolS : ∀ k, ∑ i, ‖(1 - E)⁻¹ i k‖
      ≤ 1 + (((∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖))) * (1 / 2) := by
    intro k
    have hrew : ∑ i, ‖(1 - E)⁻¹ i k‖
        = ∑ i, ‖(1 + (1 - E)⁻¹ * E) i k‖ := by
      conv_lhs => rw [hS]
    rw [hrew]
    have htri : ∀ i, ‖(1 + (1 - E)⁻¹ * E) i k‖
        ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i k‖ + ‖((1 - E)⁻¹ * E) i k‖ := by
      intro i
      have h := norm_add_le ((1 : Matrix (Fin 2) (Fin 2) ℂ) i k)
        (((1 - E)⁻¹ * E) i k)
      have happly : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 - E)⁻¹ * E) i k
          = (1 : Matrix (Fin 2) (Fin 2) ℂ) i k + ((1 - E)⁻¹ * E) i k := by
        rw [Matrix.add_apply]
      simpa [happly] using h
    have hswap : ∑ i, ∑ l, ‖(1 - E)⁻¹ i l * E l k‖
        = ∑ l, (∑ i, ‖(1 - E)⁻¹ i l‖) * ‖E l k‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => norm_mul _ _
    have hcolE : ∑ l, ‖E l k‖ ≤ 1 / 2 := hE k
    have hcmax : ∀ l : Fin 2,
        ∑ i, ‖(1 - E)⁻¹ i l‖ ≤ (∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖) := by
      intro l
      fin_cases l
      · exact le_max_left (∑ i, ‖(1 - E)⁻¹ i 0‖) (∑ i, ‖(1 - E)⁻¹ i 1‖)
      · exact le_max_right (∑ i, ‖(1 - E)⁻¹ i 0‖) (∑ i, ‖(1 - E)⁻¹ i 1‖)
    have hcmnn : 0 ≤ (∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖) :=
      le_sup_of_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    calc ∑ i, ‖(1 + (1 - E)⁻¹ * E) i k‖
        ≤ ∑ i, (‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i k‖
          + ‖((1 - E)⁻¹ * E) i k‖) :=
          Finset.sum_le_sum fun i _ => htri i
      _ = ∑ i, ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i k‖
          + ∑ i, ‖((1 - E)⁻¹ * E) i k‖ :=
          Finset.sum_add_distrib
      _ = 1 + ∑ i, ‖((1 - E)⁻¹ * E) i k‖ := by rw [hone k]
      _ ≤ 1 + ∑ i, ∑ l, ‖(1 - E)⁻¹ i l * E l k‖ := by
          refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) 1
          rw [Matrix.mul_apply]
          exact norm_sum_le _ _
      _ = 1 + ∑ l, (∑ i, ‖(1 - E)⁻¹ i l‖) * ‖E l k‖ := by rw [hswap]
      _ ≤ 1 + ∑ l, (((∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖))
          * ‖E l k‖) := by
          refine add_le_add_right (Finset.sum_le_sum fun l _ => ?_) 1
          exact mul_le_mul_of_nonneg_right (hcmax l) (norm_nonneg _)
      _ = 1 + ((∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖))
          * (∑ l, ‖E l k‖) := by
          rw [Finset.mul_sum]
      _ ≤ 1 + ((∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖)) * (1 / 2) := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left hcolE hcmnn) 1
  have hc0 : 0 ≤ ∑ i, ‖(1 - E)⁻¹ i 0‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc1 : 0 ≤ ∑ i, ‖(1 - E)⁻¹ i 1‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmaxle : ((∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖)) ≤ 2 := by
    have hsup := sup_le (hcolS 0) (hcolS 1)
    have hrw : ((∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖)) * (1 / 2)
        = ((∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖)) / 2 := by ring
    rw [hrw] at hsup
    linarith
  refine ⟨hleft, hright, fun k => ?_⟩
  have hstep := hcolS k
  have hrw2 : ((∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖)) * (1 / 2)
      = ((∑ i, ‖(1 - E)⁻¹ i 0‖) ⊔ (∑ i, ‖(1 - E)⁻¹ i 1‖)) / 2 := by ring
  rw [hrw2] at hstep
  linarith

/-- Composition bound: left-multiplication by a matrix whose column-ℓ¹
mass is at most `t` scales the entrywise ℓ¹ mass by at most `t` — the
module form of the draft's `mass(σ ∘ A) ≤ mass(σ) · ‖A‖`. -/
theorem wordMass_mul_colMass_le (S M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (hS : ∀ k, ∑ i, ‖S i k‖ ≤ t) :
    wordMass (S * M) ≤ t * wordMass M := by
  have h1 : ∀ i j, ‖(S * M) i j‖ ≤ ∑ l, ‖S i l‖ * ‖M l j‖ := by
    intro i j
    rw [Matrix.mul_apply]
    calc ‖∑ l, S i l * M l j‖ ≤ ∑ l, ‖S i l * M l j‖ := norm_sum_le _ _
      _ = ∑ l, ‖S i l‖ * ‖M l j‖ :=
          Finset.sum_congr rfl fun l _ => norm_mul _ _
  have hswap : ∑ i, ∑ j, ∑ l, ‖S i l‖ * ‖M l j‖
      = ∑ l, (∑ i, ‖S i l‖) * (∑ j, ‖M l j‖) := by
    simp only [Fin.sum_univ_two]
    ring
  have hwm : wordMass (S * M) = ∑ i, ∑ j, ‖(S * M) i j‖ := by
    rw [wordMass_eq (S * M)]
    simp [Fin.sum_univ_two]
  have hwm2 : wordMass M = ∑ i, ∑ j, ‖M i j‖ := by
    rw [wordMass_eq M]
    simp [Fin.sum_univ_two]
  rw [hwm, hwm2]
  calc ∑ i, ∑ j, ‖(S * M) i j‖ ≤ ∑ i, ∑ j, ∑ l, ‖S i l‖ * ‖M l j‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = ∑ l, (∑ i, ‖S i l‖) * (∑ j, ‖M l j‖) := hswap
    _ ≤ ∑ l, t * (∑ j, ‖M l j‖) :=
        Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_right (hS l) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = t * (∑ l, ∑ j, ‖M l j‖) := by rw [Finset.mul_sum]

/-- Draft (22) Neumann budget, module form: composing the Neumann inverse
of the error matrix with any word carrying the reference budget mass
`B₀ = 24/m³` (the accounting consumed at the reference parameter point
by `ref_sector_cost_bound`) gives mass at most `2B₀ = 48/m³` — the exact
constant of the draft's Neumann recovery `2B₀ = 48m⁻³`. -/
theorem neumann_ref_budget (E M : Matrix (Fin 2) (Fin 2) ℂ) (m : ℝ)
    (hE : ∀ k, ∑ i, ‖E i k‖ ≤ 1 / 2)
    (hM : wordMass M ≤ 24 / m ^ 3) :
    wordMass ((1 - E)⁻¹ * M) ≤ 48 / m ^ 3 := by
  obtain ⟨_, _, hcol⟩ := neumann_inv_colMass_le E hE
  have h2 := wordMass_mul_colMass_le (1 - E)⁻¹ M 2 hcol
  have hfinal : 2 * wordMass M ≤ 48 / m ^ 3 := by
    refine le_trans (mul_le_mul_of_nonneg_left hM (by norm_num)) ?_
    rw [show (2:ℝ) * (24 / m ^ 3) = 48 / m ^ 3 by ring]
  linarith

end NeumannBudget

/-! ## Draft (23), first block: Schur-block perturbation propagation

The draft's perturbation argument (23) starts from two energy-basis
unitaries `U, U₀` with `d = ‖U − U₀‖_op` and propagates `d` through the
filtered sources to the reference coefficient selection, reaching
`‖𝒯 − I‖ ≤ 32·B₀·d`.  This module carries neither the unitary nor the
filter layer, so that full chain is not stated here; the leg it does
carry exactly is the *Schur-block* one: on the draft's parameter box,
with the sector directions held fixed, each trace-coefficient table
entry (17), the signed determinant `AD + BC` of (18), and the two
`R₀/R₃` inversion coefficients of (19) are Lipschitz in the four entries
of the cross-sector block `V = [[u, v], [x, z]]` under the entrywise
sup-distance `d`.  The output constants (`2/m²` per table entry, `8/m³`
for the determinant, `12/(δ·m⁸)` for the inversion-coefficient pair) are
module-level stand-ins for the draft's `32·B₀` propagation factor; they
are recorded with their derivation in the workspace README.  A companion
lemma covers the second perturbation source at table level — the sector
direction `(C, S)` itself, which is where the draft's rotation perturbation
enters the table. -/

section SchurPerturb

/-- Perturbation helper: on the box `[m, 1]`, the quotient map
`(a, b) ↦ a / b` is `2/m²`-Lipschitz in the entrywise sup-distance `d`. -/
theorem abs_ratio_sub_le (m d a b a₀ b₀ : ℝ) (hm : 0 < m)
    (hbm : m ≤ b) (hb0m : m ≤ b₀) (hb1 : b ≤ 1) (ha1 : |a| ≤ 1)
    (hab : |a - a₀| ≤ d) (hbb : |b - b₀| ≤ d) :
    |a / b - a₀ / b₀| ≤ 2 * d / m ^ 2 := by
  have hbp : 0 < b := lt_of_lt_of_le hm hbm
  have hb0p : 0 < b₀ := lt_of_lt_of_le hm hb0m
  have hd0 : 0 ≤ d := (abs_nonneg (a - a₀)).trans hab
  have e : a / b - a₀ / b₀ = (a * b₀ - a₀ * b) / (b * b₀) := by
    field_simp
  have e2 : a * b₀ - a₀ * b = a * (b₀ - b) + (a - a₀) * b := by ring
  have hbb' : |b| ≤ 1 := by rw [abs_of_nonneg hbp.le]; exact hb1
  have hb0r : |b₀ - b| ≤ d := by rw [abs_sub_comm]; exact hbb
  have h1 : |a * (b₀ - b)| ≤ d := by
    calc |a * (b₀ - b)| = |a| * |b₀ - b| := abs_mul a (b₀ - b)
      _ ≤ 1 * d := mul_le_mul ha1 hb0r (abs_nonneg _) (by norm_num)
      _ = d := by ring
  have h2 : |(a - a₀) * b| ≤ d := by
    calc |(a - a₀) * b| = |a - a₀| * |b| := abs_mul (a - a₀) b
      _ ≤ d * 1 := mul_le_mul hab hbb' (abs_nonneg _) hd0
      _ = d := by ring
  have hnum : |a * b₀ - a₀ * b| ≤ d + d := by
    rw [e2]
    exact (abs_add_le _ _).trans (by linarith)
  have hden : m * m ≤ |b * b₀| := by
    rw [abs_mul, abs_of_nonneg hbp.le, abs_of_nonneg hb0p.le]
    exact mul_le_mul hbm hb0m hm.le hbp.le
  have hmm : (0:ℝ) < m * m := mul_pos hm hm
  have hmsq : (m:ℝ) * m = m ^ 2 := by ring
  calc |a / b - a₀ / b₀| = |a * b₀ - a₀ * b| / |b * b₀| := by rw [e, abs_div]
    _ ≤ (d + d) / (m * m) := by
        rw [div_le_div_iff₀ (abs_pos.mpr (mul_pos hbp hb0p).ne') hmm]
        exact mul_le_mul hnum hden hmm.le (add_nonneg hd0 hd0)
    _ = 2 * d / m ^ 2 := by rw [hmsq]; ring

/-- The sector scale on the parameter box is at most one (companion of
`secScale_ge`): `k² = C² + (q·S)² ≤ 1`. -/
theorem secScale_le_one (C q S : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1)
    (h2 : C * C + S * S = 1) : secScale C q S ≤ 1 := by
  have h1 : q * q ≤ 1 := by nlinarith [hq0, hq]
  unfold secScale
  nlinarith [mul_self_nonneg S, h1, h2]

/-- Draft (23) leg 1, generic form: on the box, a table entry
`C²·(a/b) + q·S²` of shape (17) is `2d/m²`-Lipschitz in the two
`V`-entries `a, b` (the sector direction `(C, q, S)` is fixed, so the
`q·S²` summand cancels). -/
theorem tab_type1_perturb (m d C q S a b a₀ b₀ : ℝ) (hm : 0 < m)
    (hbm : m ≤ b) (hb0m : m ≤ b₀) (hb1 : b ≤ 1) (ha1 : |a| ≤ 1)
    (hab : |a - a₀| ≤ d) (hbb : |b - b₀| ≤ d) (h2 : C * C + S * S = 1) :
    |C * C * a / b + q * S * S - (C * C * a₀ / b₀ + q * S * S)|
      ≤ 2 * d / m ^ 2 := by
  have hC1 : C * C ≤ 1 := by nlinarith [mul_self_nonneg S, h2]
  have e : C * C * a / b + q * S * S - (C * C * a₀ / b₀ + q * S * S)
      = C * C * (a / b - a₀ / b₀) := by ring
  rw [e, abs_mul, abs_of_nonneg (mul_self_nonneg C)]
  calc C * C * |a / b - a₀ / b₀| ≤ 1 * |a / b - a₀ / b₀| :=
        mul_le_mul_of_nonneg_right hC1 (abs_nonneg _)
    _ = |a / b - a₀ / b₀| := by ring
    _ ≤ 2 * d / m ^ 2 :=
        abs_ratio_sub_le m d a b a₀ b₀ hm hbm hb0m hb1 ha1 hab hbb

/-- Draft (23) leg 1, entry `A`: `|A − A₀| ≤ 2d/m²` in the `V`-entries,
sector direction fixed. -/
theorem tabA_perturb (m d Ce qe Se u x u₀ x₀ : ℝ) (hm : 0 < m)
    (hum : m ≤ u) (hu1 : u ≤ 1) (hu0m : m ≤ u₀)
    (hxm : m ≤ x) (hx1 : x ≤ 1)
    (hdu : |u - u₀| ≤ d) (hdx : |x - x₀| ≤ d) (h2 : Ce * Ce + Se * Se = 1) :
    |tabA Ce qe Se u x - tabA Ce qe Se u₀ x₀| ≤ 2 * d / m ^ 2 := by
  have hx0 : 0 ≤ x := hm.le.trans hxm
  unfold tabA
  exact tab_type1_perturb m d Ce qe Se x u x₀ u₀ hm hum hu0m hu1
    (abs_le.mpr ⟨by linarith, hx1⟩) hdx hdu h2

/-- Draft (23) leg 1, entry `B`. -/
theorem tabB_perturb (m d Co qo So u v u₀ v₀ : ℝ) (hm : 0 < m)
    (hum : m ≤ u) (hu1 : u ≤ 1) (hu0m : m ≤ u₀)
    (hvm : m ≤ v) (hv1 : v ≤ 1)
    (hdu : |u - u₀| ≤ d) (hdv : |v - v₀| ≤ d) (h2 : Co * Co + So * So = 1) :
    |tabB Co qo So u v - tabB Co qo So u₀ v₀| ≤ 2 * d / m ^ 2 := by
  have hv0 : 0 ≤ v := hm.le.trans hvm
  unfold tabB
  exact tab_type1_perturb m d Co qo So v u v₀ u₀ hm hum hu0m hu1
    (abs_le.mpr ⟨by linarith, hv1⟩) hdv hdu h2

/-- Draft (23) leg 1, entry `C`. -/
theorem tabC_perturb (m d Ce qe Se v z v₀ z₀ : ℝ) (hm : 0 < m)
    (hvm : m ≤ v) (hv1 : v ≤ 1) (hv0m : m ≤ v₀)
    (hzm : m ≤ z) (hz1 : z ≤ 1)
    (hdv : |v - v₀| ≤ d) (hdz : |z - z₀| ≤ d) (h2 : Ce * Ce + Se * Se = 1) :
    |tabC Ce qe Se v z - tabC Ce qe Se v₀ z₀| ≤ 2 * d / m ^ 2 := by
  have hz0 : 0 ≤ z := hm.le.trans hzm
  unfold tabC
  exact tab_type1_perturb m d Ce qe Se z v z₀ v₀ hm hvm hv0m hv1
    (abs_le.mpr ⟨by linarith, hz1⟩) hdz hdv h2

/-- Draft (23) leg 1, entry `D`. -/
theorem tabD_perturb (m d Co qo So u v u₀ v₀ : ℝ) (hm : 0 < m)
    (hvm : m ≤ v) (hv1 : v ≤ 1) (hv0m : m ≤ v₀)
    (hum : m ≤ u) (hu1 : u ≤ 1)
    (hdv : |v - v₀| ≤ d) (hdu : |u - u₀| ≤ d) (h2 : Co * Co + So * So = 1) :
    |tabD Co qo So u v - tabD Co qo So u₀ v₀| ≤ 2 * d / m ^ 2 := by
  have hu0 : 0 ≤ u := hm.le.trans hum
  unfold tabD
  exact tab_type1_perturb m d Co qo So u v u₀ v₀ hm hvm hv0m hv1
    (abs_le.mpr ⟨by linarith, hu1⟩) hdu hdv h2

/-- Draft (23) companion leg, generic form: a table entry of shape (17)
is `4d/m`-Lipschitz in the sector direction `(C, S)` itself (the
`V`-block is fixed) — the table-level form of the draft's
rotation-angle perturbation source, since the doubled-angle parameters
`(C, S)` are where the rotation `R_θ` enters the table. -/
theorem tab_type1_sector_perturb (m d C q S C₀ S₀ a b : ℝ) (hm : 0 < m)
    (hm1 : m ≤ 1) (hq0 : 0 ≤ q) (hq : q ≤ 1)
    (hbm : m ≤ b) (_hb1 : b ≤ 1) (ham : m ≤ a) (ha1 : a ≤ 1)
    (h2 : C * C + S * S = 1) (h20 : C₀ * C₀ + S₀ * S₀ = 1)
    (hdC : |C - C₀| ≤ d) (hdS : |S - S₀| ≤ d) :
    |C * C * a / b + q * S * S - (C₀ * C₀ * a / b + q * S₀ * S₀)|
      ≤ 4 * d / m := by
  have hd0 : 0 ≤ d := (abs_nonneg (C - C₀)).trans hdC
  have hC1 : |C| ≤ 1 := by
    have hCm : 0 ≤ C * C := mul_self_nonneg C
    have hCle : C * C ≤ 1 := by nlinarith [hCm, mul_self_nonneg S, h2]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hC01 : |C₀| ≤ 1 := by
    have hCm : 0 ≤ C₀ * C₀ := mul_self_nonneg C₀
    have hCle : C₀ * C₀ ≤ 1 := by nlinarith [hCm, mul_self_nonneg S₀, h20]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hS1 : |S| ≤ 1 := by
    have hSm : 0 ≤ S * S := mul_self_nonneg S
    have hSle : S * S ≤ 1 := by nlinarith [hSm, mul_self_nonneg C, h2]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hS01 : |S₀| ≤ 1 := by
    have hSm : 0 ≤ S₀ * S₀ := mul_self_nonneg S₀
    have hSle : S₀ * S₀ ≤ 1 := by nlinarith [hSm, mul_self_nonneg C₀, h20]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hCC : |C * C - C₀ * C₀| ≤ 2 * d := by
    have e : C * C - C₀ * C₀ = (C - C₀) * (C + C₀) := by ring
    have hsum : |C + C₀| ≤ 2 := by
      calc |C + C₀| ≤ |C| + |C₀| := abs_add_le C C₀
        _ ≤ 2 := by linarith
    rw [e, abs_mul]
    calc |C - C₀| * |C + C₀| ≤ d * 2 :=
          mul_le_mul hdC hsum (abs_nonneg _) hd0
      _ = 2 * d := by ring
  have hSS : |S * S - S₀ * S₀| ≤ 2 * d := by
    have e : S * S - S₀ * S₀ = (S - S₀) * (S + S₀) := by ring
    have hsum : |S + S₀| ≤ 2 := by
      calc |S + S₀| ≤ |S| + |S₀| := abs_add_le S S₀
        _ ≤ 2 := by linarith
    rw [e, abs_mul]
    calc |S - S₀| * |S + S₀| ≤ d * 2 :=
          mul_le_mul hdS hsum (abs_nonneg _) hd0
      _ = 2 * d := by ring
  have hbp : 0 < b := lt_of_lt_of_le hm hbm
  have hamb : a * m ≤ 1 * b := by nlinarith [ha1, hbm, hm.le]
  have hab : |a / b| ≤ 1 / m := by
    have hlo : a / b ≤ 1 / m := by
      rw [div_le_div_iff₀ hbp hm]
      exact hamb
    rw [abs_of_nonneg (div_nonneg (hm.le.trans ham) hbp.le)]
    exact hlo
  have e : C * C * a / b + q * S * S - (C₀ * C₀ * a / b + q * S₀ * S₀)
      = (C * C - C₀ * C₀) * (a / b) + q * (S * S - S₀ * S₀) := by ring
  rw [e]
  have t1 : |(C * C - C₀ * C₀) * (a / b)| ≤ (2 * d) * (1 / m) := by
    calc |(C * C - C₀ * C₀) * (a / b)|
        = |C * C - C₀ * C₀| * |a / b| := abs_mul _ _
      _ ≤ (2 * d) * (1 / m) := mul_le_mul hCC hab (abs_nonneg _) (by positivity)
  have hq1 : |q| ≤ 1 := by rw [abs_of_nonneg hq0]; exact hq
  have t2 : |q * (S * S - S₀ * S₀)| ≤ 1 * (2 * d) := by
    calc |q * (S * S - S₀ * S₀)| = |q| * |S * S - S₀ * S₀| := abs_mul _ _
      _ ≤ 1 * (2 * d) := mul_le_mul hq1 hSS (abs_nonneg _) (by positivity)
  calc |(C * C - C₀ * C₀) * (a / b) + q * (S * S - S₀ * S₀)|
      ≤ |(C * C - C₀ * C₀) * (a / b)| + |q * (S * S - S₀ * S₀)| :=
        abs_add_le _ _
    _ ≤ (2 * d) * (1 / m) + 1 * (2 * d) := add_le_add t1 t2
    _ ≤ 4 * d / m := by
        rw [le_div_iff₀ hm]
        field_simp [hm.ne']
        nlinarith [hm, hm1, hd0]

set_option maxHeartbeats 400000 in
/-- Draft (18) input, crude box floor: the determinant `AD + BC` dominates
`2m²` — two positive summands `A, B, C, D ≥ m` each.  (A cruder scale
than `sym_det_floor_even`/`odd` but with no sine weights; this is the
denominator floor consumed by the perturbation legs below.) -/
theorem tab_AD_BC_ge (m Ce Se Co So qe qo u v x z : ℝ) (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1) :
    2 * m * m ≤ tabA Ce qe Se u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce qe Se v z := by
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hAm := (tabA_bounds m Ce qe Se u x hm hm1 hqe hqe1 hup hmu hu1 hmx hx1 hp1).1
  have hBm := (tabB_bounds m Co qo So u v hm hm1 hqo hqo1 hup hmu hu1 hmv hv1 hp2).1
  have hCm := (tabC_bounds m Ce qe Se v z hm hm1 hqe hqe1 hvp hmv hv1 hmz hz1 hp1).1
  have hDm := (tabD_bounds m Co qo So u v hm hm1 hqo hqo1 hvp hmv hv1 hmu hu1 hp2).1
  have hApos : 0 ≤ tabA Ce qe Se u x := by linarith [hAm, hm.le]
  have hBpos : 0 ≤ tabB Co qo So u v := by linarith [hBm, hm.le]
  have e1 : m * m ≤ tabA Ce qe Se u x * tabD Co qo So u v :=
    mul_le_mul hAm hDm hm.le hApos
  have e2 : m * m ≤ tabB Co qo So u v * tabC Ce qe Se v z :=
    mul_le_mul hBm hCm hm.le hBpos
  linarith

set_option maxHeartbeats 1600000 in
/-- Draft (23) leg 2: the signed determinant `AD + BC` of (18) is
`8d/m³`-Lipschitz in the `V`-entries. -/
theorem tab_AD_BC_perturb (m d Ce Se Co So qe qo u v x z u₀ v₀ x₀ z₀ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hmu0 : m ≤ u₀) (hmv0 : m ≤ v₀) (_hmx0 : m ≤ x₀) (hmz0 : m ≤ z₀)
    (hu10 : u₀ ≤ 1) (hv10 : v₀ ≤ 1) (_hx10 : x₀ ≤ 1) (hz10 : z₀ ≤ 1)
    (hdu : |u - u₀| ≤ d) (hdv : |v - v₀| ≤ d) (hdx : |x - x₀| ≤ d)
    (hdz : |z - z₀| ≤ d)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1) :
    |(tabA Ce qe Se u x * tabD Co qo So u v
        + tabB Co qo So u v * tabC Ce qe Se v z)
      - (tabA Ce qe Se u₀ x₀ * tabD Co qo So u₀ v₀
          + tabB Co qo So u₀ v₀ * tabC Ce qe Se v₀ z₀)| ≤ 8 * d / m ^ 3 := by
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hup0 : 0 < u₀ := lt_of_lt_of_le hm hmu0
  have hvp0 : 0 < v₀ := lt_of_lt_of_le hm hmv0
  set A := tabA Ce qe Se u x with hAdef
  set B := tabB Co qo So u v with hBdef
  set C := tabC Ce qe Se v z with hCdef
  set D := tabD Co qo So u v with hDdef
  set A0 := tabA Ce qe Se u₀ x₀ with hA0def
  set B0 := tabB Co qo So u₀ v₀ with hB0def
  set C0 := tabC Ce qe Se v₀ z₀ with hC0def
  set D0 := tabD Co qo So u₀ v₀ with hD0def
  have hAm : m ≤ A := (tabA_bounds m Ce qe Se u x hm hm1 hqe hqe1 hup hmu hu1 hmx hx1 hp1).1
  have hB0m : m ≤ B0 := (tabB_bounds m Co qo So u₀ v₀ hm hm1 hqo hqo1 hup0 hmu0 hu10 hmv0 hv10 hp2).1
  have hBm : m ≤ B := (tabB_bounds m Co qo So u v hm hm1 hqo hqo1 hup hmu hu1 hmv hv1 hp2).1
  have hC0m : m ≤ C0 := (tabC_bounds m Ce qe Se v₀ z₀ hm hm1 hqe hqe1 hvp0 hmv0 hv10 hmz0 hz10 hp1).1
  have hA1 : A ≤ 1 / m := (tabA_bounds m Ce qe Se u x hm hm1 hqe hqe1 hup hmu hu1 hmx hx1 hp1).2
  have hB1 : B ≤ 1 / m := (tabB_bounds m Co qo So u v hm hm1 hqo hqo1 hup hmu hu1 hmv hv1 hp2).2
  have hC01 : C0 ≤ 1 / m := (tabC_bounds m Ce qe Se v₀ z₀ hm hm1 hqe hqe1 hvp0 hmv0 hv10 hmz0 hz10 hp1).2
  have hD01 : D0 ≤ 1 / m := (tabD_bounds m Co qo So u₀ v₀ hm hm1 hqo hqo1 hvp0 hmv0 hv10 hmu0 hu10 hp2).2
  have hpA : |A - A0| ≤ 2 * d / m ^ 2 :=
    tabA_perturb m d Ce qe Se u x u₀ x₀ hm hmu hu1 hmu0 hmx hx1 hdu hdx hp1
  have hpB : |B - B0| ≤ 2 * d / m ^ 2 :=
    tabB_perturb m d Co qo So u v u₀ v₀ hm hmu hu1 hmu0 hmv hv1 hdu hdv hp2
  have hpC : |C - C0| ≤ 2 * d / m ^ 2 :=
    tabC_perturb m d Ce qe Se v z v₀ z₀ hm hmv hv1 hmv0 hmz hz1 hdv hdz hp1
  have hpD : |D - D0| ≤ 2 * d / m ^ 2 :=
    tabD_perturb m d Co qo So u v u₀ v₀ hm hmv hv1 hmv0 hmu hu1 hdv hdu hp2
  have hApos : 0 ≤ A := by nlinarith [hAm, hm.le]
  have hBpos : 0 ≤ B := by nlinarith [hBm, hm.le]
  have hC0pos : 0 ≤ C0 := by nlinarith [hC0m, hm.le]
  have hD0m : m ≤ D0 := (tabD_bounds m Co qo So u₀ v₀ hm hm1 hqo hqo1 hvp0 hmv0 hv10 hmu0 hu10 hp2).1
  have hD0pos : 0 ≤ D0 := by nlinarith [hD0m, hm.le]
  have hd0 : 0 ≤ d := (abs_nonneg (u - u₀)).trans hdu
  have him : (0:ℝ) ≤ 1 / m := div_nonneg zero_le_one hm.le
  have h2dm2 : (0:ℝ) ≤ 2 * d / m ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hd0) (pow_pos hm 2).le
  have hAD : |A * D - A0 * D0| ≤ 4 * d / m ^ 3 := by
    have e1 : A * D - A0 * D0 = A * (D - D0) + (A - A0) * D0 := by ring
    have s1 : |A * (D - D0)| ≤ (1 / m) * (2 * d / m ^ 2) := by
      calc |A * (D - D0)| = A * |D - D0| := by
            rw [abs_mul, abs_of_nonneg hApos]
        _ ≤ (1 / m) * (2 * d / m ^ 2) :=
            mul_le_mul hA1 hpD (abs_nonneg _) him
    have s2 : |(A - A0) * D0| ≤ (2 * d / m ^ 2) * (1 / m) := by
      calc |(A - A0) * D0| = |A - A0| * D0 := by
            rw [abs_mul, abs_of_nonneg hD0pos]
        _ ≤ (2 * d / m ^ 2) * (1 / m) :=
            mul_le_mul hpA hD01 hD0pos h2dm2
    have hrw : (4:ℝ) * d / m ^ 3
        = (1 / m) * (2 * d / m ^ 2) + (2 * d / m ^ 2) * (1 / m) := by
      field_simp [(pow_pos hm 3).ne']
      ring
    rw [e1, hrw]
    exact (abs_add_le _ _).trans (add_le_add s1 s2)
  have hBC : |B * C - B0 * C0| ≤ 4 * d / m ^ 3 := by
    have e1 : B * C - B0 * C0 = B * (C - C0) + (B - B0) * C0 := by ring
    have s1 : |B * (C - C0)| ≤ (1 / m) * (2 * d / m ^ 2) := by
      calc |B * (C - C0)| = B * |C - C0| := by
            rw [abs_mul, abs_of_nonneg hBpos]
        _ ≤ (1 / m) * (2 * d / m ^ 2) :=
            mul_le_mul hB1 hpC (abs_nonneg _) him
    have s2 : |(B - B0) * C0| ≤ (2 * d / m ^ 2) * (1 / m) := by
      calc |(B - B0) * C0| = |B - B0| * C0 := by
            rw [abs_mul, abs_of_nonneg hC0pos]
        _ ≤ (2 * d / m ^ 2) * (1 / m) :=
            mul_le_mul hpB hC01 hC0pos h2dm2
    have hrw : (4:ℝ) * d / m ^ 3
        = (1 / m) * (2 * d / m ^ 2) + (2 * d / m ^ 2) * (1 / m) := by
      field_simp [(pow_pos hm 3).ne']
      ring
    rw [e1, hrw]
    exact (abs_add_le _ _).trans (add_le_add s1 s2)
  have hsplit : A * D + B * C - (A0 * D0 + B0 * C0)
      = (A * D - A0 * D0) + (B * C - B0 * C0) := by ring
  have h8 : (8:ℝ) * d / m ^ 3 = 4 * d / m ^ 3 + 4 * d / m ^ 3 := by ring
  rw [hsplit, h8]
  exact (abs_add_le _ _).trans (add_le_add hAD hBC)

set_option maxHeartbeats 1600000 in
/-- Draft (23) leg 3, even direction: the two `R₀/R₃` inversion
coefficients of (18)–(19) (the coefficient pair whose mass is bounded by
`sym_inversion_coeff_mass_even`) are jointly `12d/(δ·m⁸)`-Lipschitz in the
`V`-entries on the box — the module analogue of the draft's selection
operator bound `‖𝒯 − I‖ ≤ 32·B₀·d` of (23), with the sector directions
fixed and the perturbation applied to the Schur block alone. -/
theorem sym_inversion_coeff_perturb_even (m Ce Se Co So qe qo u v x z
      u₀ v₀ x₀ z₀ d δ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hmu0 : m ≤ u₀) (hmv0 : m ≤ v₀) (hmx0 : m ≤ x₀) (hmz0 : m ≤ z₀)
    (hu10 : u₀ ≤ 1) (hv10 : v₀ ≤ 1) (hx10 : x₀ ≤ 1) (hz10 : z₀ ≤ 1)
    (hdu : |u - u₀| ≤ d) (hdv : |v - v₀| ≤ d) (hdx : |x - x₀| ≤ d)
    (hdz : |z - z₀| ≤ d)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (hδ : 0 < δ) (hso : δ ≤ |So|) :
    |2 * secScale Ce qe Se * tabD Co qo So u v
        / (So * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))
      - 2 * secScale Ce qe Se * tabD Co qo So u₀ v₀
        / (So * (tabA Ce qe Se u₀ x₀ * tabD Co qo So u₀ v₀
            + tabB Co qo So u₀ v₀ * tabC Ce qe Se v₀ z₀))|
    + |2 * secScale Ce qe Se * tabB Co qo So u v
        / (So * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))
      - 2 * secScale Ce qe Se * tabB Co qo So u₀ v₀
        / (So * (tabA Ce qe Se u₀ x₀ * tabD Co qo So u₀ v₀
            + tabB Co qo So u₀ v₀ * tabC Ce qe Se v₀ z₀))|
    ≤ 12 * d / (δ * m ^ 8) := by
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hup0 : 0 < u₀ := lt_of_lt_of_le hm hmu0
  have hvp0 : 0 < v₀ := lt_of_lt_of_le hm hmv0
  have hd0 : 0 ≤ d := (abs_nonneg (u - u₀)).trans hdu
  have hSoN : So ≠ 0 := by
    intro h
    rw [h, abs_zero] at hso
    linarith
  have hke0 : 0 ≤ secScale Ce qe Se := secScale_nonneg Ce qe Se
  have hke1 : secScale Ce qe Se ≤ 1 :=
    secScale_le_one Ce qe Se (hm.le.trans hqe) hqe1 hp1
  set A := tabA Ce qe Se u x with hAdef
  set B := tabB Co qo So u v with hBdef
  set C := tabC Ce qe Se v z with hCdef
  set D := tabD Co qo So u v with hDdef
  set A0 := tabA Ce qe Se u₀ x₀ with hA0def
  set B0 := tabB Co qo So u₀ v₀ with hB0def
  set C0 := tabC Ce qe Se v₀ z₀ with hC0def
  set D0 := tabD Co qo So u₀ v₀ with hD0def
  set Q := A * D + B * C with hQdef
  set Q0 := A0 * D0 + B0 * C0 with hQ0def
  have hQ2 : 2 * m * m ≤ Q := tab_AD_BC_ge m Ce Se Co So qe qo u v x z hm hm1
    hqe hqe1 hqo hqo1 hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2
  have hQ02 : 2 * m * m ≤ Q0 := tab_AD_BC_ge m Ce Se Co So qe qo u₀ v₀ x₀ z₀ hm hm1
    hqe hqe1 hqo hqo1 hmu0 hmv0 hmx0 hmz0 hu10 hv10 hx10 hz10 hp1 hp2
  have hQp : 0 < Q := by nlinarith [hQ2, mul_pos hm hm]
  have hQ0p : 0 < Q0 := by nlinarith [hQ02, mul_pos hm hm]
  have hD0m : m ≤ D0 :=
    (tabD_bounds m Co qo So u₀ v₀ hm hm1 hqo hqo1 hvp0 hmv0 hv10 hmu0 hu10 hp2).1
  have hB0m : m ≤ B0 :=
    (tabB_bounds m Co qo So u₀ v₀ hm hm1 hqo hqo1 hup0 hmu0 hu10 hmv0 hv10 hp2).1
  have hD01 : D0 ≤ 1 / m :=
    (tabD_bounds m Co qo So u₀ v₀ hm hm1 hqo hqo1 hvp0 hmv0 hv10 hmu0 hu10 hp2).2
  have hB01 : B0 ≤ 1 / m :=
    (tabB_bounds m Co qo So u₀ v₀ hm hm1 hqo hqo1 hup0 hmu0 hu10 hmv0 hv10 hp2).2
  have hpD : |D - D0| ≤ 2 * d / m ^ 2 :=
    tabD_perturb m d Co qo So u v u₀ v₀ hm hmv hv1 hmv0 hmu hu1 hdv hdu hp2
  have hpB : |B - B0| ≤ 2 * d / m ^ 2 :=
    tabB_perturb m d Co qo So u v u₀ v₀ hm hmu hu1 hmu0 hmv hv1 hdu hdv hp2
  have hQp8 : |Q - Q0| ≤ 8 * d / m ^ 3 :=
    tab_AD_BC_perturb m d Ce Se Co So qe qo u v x z u₀ v₀ x₀ z₀ hm hm1
      hqe hqe1 hqo hqo1 hmu hmv hmx hmz hu1 hv1 hx1 hz1 hmu0 hmv0 hmx0 hmz0
      hu10 hv10 hx10 hz10 hdu hdv hdx hdz hp1 hp2
  have hmm : (0:ℝ) ≤ m * m := mul_nonneg hm.le hm.le
  have h2dm2 : (0:ℝ) ≤ 2 * d / m ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hd0) (pow_pos hm 2).le
  have hm26 : m ^ 6 ≤ m * m := by
    have h2 : m * m ≤ 1 := by nlinarith [hm, hm1]
    have h4 : m * m * m * m ≤ 1 := by
      have h := mul_le_mul h2 h2 hmm (by norm_num : (0:ℝ) ≤ 1)
      nlinarith [h]
    calc m ^ 6 = (m * m) * (m * m * m * m) := by ring
      _ ≤ (m * m) * 1 := mul_le_mul_of_nonneg_left h4 hmm
      _ = m * m := by ring
  have hQp8r : |Q0 - Q| ≤ 8 * d / m ^ 3 := by rw [abs_sub_comm]; exact hQp8
  have key : ∀ W W0 : ℝ, m ≤ W0 → |W - W0| ≤ 2 * d / m ^ 2 → W0 ≤ 1 / m →
      |2 * secScale Ce qe Se * W / (So * Q)
        - 2 * secScale Ce qe Se * W0 / (So * Q0)| ≤ 6 * d / (δ * m ^ 8) := by
    intro W W0 hW0m hW hW1
    have hW0p : 0 ≤ W0 := by nlinarith [hW0m, hm.le]
    have e1 : 2 * secScale Ce qe Se * W / (So * Q)
        - 2 * secScale Ce qe Se * W0 / (So * Q0)
        = (2 * secScale Ce qe Se * (W * Q0 - W0 * Q)) / (So * (Q * Q0)) := by
      field_simp
    have e2 : W * Q0 - W0 * Q = (W - W0) * Q0 + W0 * (Q0 - Q) := by ring
    have hinner : |W * Q0 - W0 * Q|
        ≤ (2 * d / m ^ 2) * Q0 + (1 / m) * (8 * d / m ^ 3) := by
      have s1 : |(W - W0) * Q0| ≤ (2 * d / m ^ 2) * Q0 := by
        calc |(W - W0) * Q0| = |W - W0| * Q0 := by
              rw [abs_mul, abs_of_pos hQ0p]
          _ ≤ (2 * d / m ^ 2) * Q0 := mul_le_mul hW le_rfl hQ0p.le h2dm2
      have s2 : |W0 * (Q0 - Q)| ≤ (1 / m) * (8 * d / m ^ 3) := by
        calc |W0 * (Q0 - Q)| = W0 * |Q0 - Q| := by
              rw [abs_mul, abs_of_nonneg hW0p]
          _ ≤ (1 / m) * (8 * d / m ^ 3) :=
              mul_le_mul hW1 hQp8r (abs_nonneg _) (by positivity)
      rw [e2]
      exact (abs_add_le _ _).trans (add_le_add s1 s2)
    have hnum : |2 * secScale Ce qe Se * (W * Q0 - W0 * Q)|
        ≤ 2 * ((2 * d / m ^ 2) * Q0 + (1 / m) * (8 * d / m ^ 3)) := by
      have hprod : (1 - secScale Ce qe Se) * |W * Q0 - W0 * Q| ≥ 0 :=
        mul_nonneg (by nlinarith [hke1]) (abs_nonneg _)
      calc |2 * secScale Ce qe Se * (W * Q0 - W0 * Q)|
          = 2 * secScale Ce qe Se * |W * Q0 - W0 * Q| := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hke0)]
        _ ≤ 2 * 1 * |W * Q0 - W0 * Q| := by nlinarith [hprod]
        _ ≤ 2 * 1 * ((2 * d / m ^ 2) * Q0 + (1 / m) * (8 * d / m ^ 3)) := by
            refine mul_le_mul_of_nonneg_left hinner (by norm_num : (0:ℝ) ≤ 2 * 1)
        _ = 2 * ((2 * d / m ^ 2) * Q0 + (1 / m) * (8 * d / m ^ 3)) := by ring
    have hdenpos : (0:ℝ) < |So| * (Q * Q0) :=
      mul_pos (abs_pos.mpr hSoN) (mul_pos hQp hQ0p)
    have hdenabs : |So * (Q * Q0)| = |So| * (Q * Q0) := by
      rw [abs_mul, abs_of_pos (mul_pos hQp hQ0p)]
    have hstep1 : δ * (Q * Q0) ≤ |So| * (Q * Q0) :=
      mul_le_mul_of_nonneg_right hso (mul_nonneg hQp.le hQ0p.le)
    have hstep3 : δ * ((2 * m * m) * Q0) ≤ δ * (Q * Q0) := by
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      exact mul_le_mul_of_nonneg_right hQ2 hQ0p.le
    have h6d : (0:ℝ) ≤ 6 * d := by nlinarith [hd0]
    have hR : (12:ℝ) * δ * d * (m * m) * Q0 ≤ 6 * d * (|So| * (Q * Q0)) := by
      calc (12:ℝ) * δ * d * (m * m) * Q0 = 6 * d * (δ * ((2 * m * m) * Q0)) := by ring
        _ ≤ 6 * d * (δ * (Q * Q0)) :=
            mul_le_mul_of_nonneg_left hstep3 h6d
        _ ≤ 6 * d * (|So| * (Q * Q0)) :=
            mul_le_mul_of_nonneg_left hstep1 h6d
    have key4 : 4 * δ * d * Q0 * m ^ 6 ≤ 4 * δ * d * Q0 * (m * m) := by
      have hnn : (0:ℝ) ≤ 4 * δ * d * Q0 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hδ.le) hd0)
          hQ0p.le
      calc 4 * δ * d * Q0 * m ^ 6 = (4 * δ * d * Q0) * m ^ 6 := by ring
        _ ≤ (4 * δ * d * Q0) * (m * m) := mul_le_mul_of_nonneg_left hm26 hnn
        _ = 4 * δ * d * Q0 * (m * m) := by ring
    have key16 : 16 * δ * d * m ^ 4 ≤ 8 * δ * d * (m * m) * Q0 := by
      have h8m2 : (0:ℝ) ≤ 8 * (m * m) :=
        mul_nonneg (by norm_num) (mul_nonneg hm.le hm.le)
      have base : 16 * m ^ 4 ≤ 8 * (m * m) * Q0 := by
        calc 16 * m ^ 4 = 8 * (m * m) * (2 * m * m) := by ring
          _ ≤ 8 * (m * m) * Q0 := mul_le_mul_of_nonneg_left hQ02 h8m2
      have nn : (0:ℝ) ≤ δ * d := mul_nonneg hδ.le hd0
      have nR : (0:ℝ) ≤ 8 * (m * m) * Q0 :=
        mul_nonneg h8m2 hQ0p.le
      calc 16 * δ * d * m ^ 4 = (16 * m ^ 4) * (δ * d) := by ring
        _ ≤ (8 * (m * m) * Q0) * (δ * d) := mul_le_mul base le_rfl nn nR
        _ = 8 * δ * d * (m * m) * Q0 := by ring
    have hL : 2 * ((2 * d / m ^ 2) * Q0 + (1 / m) * (8 * d / m ^ 3)) * (δ * m ^ 8)
        ≤ 12 * δ * d * (m * m) * Q0 := by
      have splitw : 2 * ((2 * d / m ^ 2) * Q0 + (1 / m) * (8 * d / m ^ 3)) * (δ * m ^ 8)
          = 2 * (2 * d / m ^ 2) * Q0 * (δ * m ^ 8)
            + 2 * (1 / m) * (8 * d / m ^ 3) * (δ * m ^ 8) := by ring
      have p1 : 2 * (2 * d / m ^ 2) * Q0 * (δ * m ^ 8)
          ≤ 4 * δ * d * Q0 * (m * m) := by
        have ep1 : 2 * (2 * d / m ^ 2) * Q0 * (δ * m ^ 8)
            = 4 * δ * d * Q0 * m ^ 6 := by
          field_simp [hm.ne', (pow_ne_zero 2 hm.ne')]
          ring
        rw [ep1]
        exact key4
      have p2 : 2 * (1 / m) * (8 * d / m ^ 3) * (δ * m ^ 8)
          ≤ 8 * δ * d * (m * m) * Q0 := by
        have ep2 : 2 * (1 / m) * (8 * d / m ^ 3) * (δ * m ^ 8)
            = 16 * δ * d * m ^ 4 := by
          field_simp [hm.ne', (pow_ne_zero 3 hm.ne')]
          ring
        rw [ep2]
        exact key16
      have hfin : 4 * δ * d * Q0 * (m * m) + 8 * δ * d * (m * m) * Q0
          = 12 * δ * d * (m * m) * Q0 := by ring
      rw [splitw]
      calc 2 * (2 * d / m ^ 2) * Q0 * (δ * m ^ 8)
          + 2 * (1 / m) * (8 * d / m ^ 3) * (δ * m ^ 8)
          ≤ 4 * δ * d * Q0 * (m * m) + 8 * δ * d * (m * m) * Q0 :=
            add_le_add p1 p2
        _ = 12 * δ * d * (m * m) * Q0 := hfin
    rw [e1, abs_div, hdenabs]
    rw [div_le_div_iff₀ hdenpos (mul_pos hδ (pow_pos hm 8))]
    calc |2 * secScale Ce qe Se * (W * Q0 - W0 * Q)| * (δ * m ^ 8)
        ≤ 2 * ((2 * d / m ^ 2) * Q0 + (1 / m) * (8 * d / m ^ 3)) * (δ * m ^ 8) :=
          mul_le_mul_of_nonneg_right hnum (mul_nonneg hδ.le (pow_nonneg hm.le 8))
      _ ≤ 12 * δ * d * (m * m) * Q0 := hL
      _ ≤ 6 * d * (|So| * (Q * Q0)) := hR
  calc |2 * secScale Ce qe Se * D / (So * Q)
          - 2 * secScale Ce qe Se * D0 / (So * Q0)|
      + |2 * secScale Ce qe Se * B / (So * Q)
          - 2 * secScale Ce qe Se * B0 / (So * Q0)|
      ≤ 6 * d / (δ * m ^ 8) + 6 * d / (δ * m ^ 8) :=
        add_le_add (key D D0 hD0m hpD hD01) (key B B0 hB0m hpB hB01)
    _ = 12 * d / (δ * m ^ 8) := by ring

set_option maxHeartbeats 1600000 in
/-- Draft (23), full-chain leg via the sector direction: the
even-direction `R₀/R₃` inversion-coefficient pair of (18)–(19) is
jointly `16d/(δ·m⁷)`-Lipschitz in the even sector direction `(Ce, Se)`
itself, with the `V`-block and the odd direction `(Co, qo, So)` held
fixed.  This composes the table-level companion leg
`tab_type1_sector_perturb` (`≤ 4d/m` per entry), the scale perturbation
`|k² − k₀²| ≤ 4d`, the determinant perturbation `≤ 8d/m²`, and the
coefficient algebra, closing the rotation-perturbation entry point into
the inversion coefficients; combined with the rotation layer (21) this
is the module form of the draft's rotation-angle → coefficient chain of
(23). -/
theorem sym_inversion_coeff_sector_perturb_even (m Ce Se Co So qe qo u v x z
      Ce₀ Se₀ d δ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp10 : Ce₀ * Ce₀ + Se₀ * Se₀ = 1)
    (hp2 : Co * Co + So * So = 1)
    (hdC : |Ce - Ce₀| ≤ d) (hdS : |Se - Se₀| ≤ d)
    (hδ : 0 < δ) (hso : δ ≤ |So|) :
    |2 * secScale Ce qe Se * tabD Co qo So u v
        / (So * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))
      - 2 * secScale Ce₀ qe Se₀ * tabD Co qo So u v
        / (So * (tabA Ce₀ qe Se₀ u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce₀ qe Se₀ v z))|
    + |2 * secScale Ce qe Se * tabB Co qo So u v
        / (So * (tabA Ce qe Se u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce qe Se v z))
      - 2 * secScale Ce₀ qe Se₀ * tabB Co qo So u v
        / (So * (tabA Ce₀ qe Se₀ u x * tabD Co qo So u v
            + tabB Co qo So u v * tabC Ce₀ qe Se₀ v z))|
    ≤ 16 * d / (δ * m ^ 7) := by
  have hq0e : 0 ≤ qe := hm.le.trans hqe
  have hSoN : So ≠ 0 := by
    intro h
    rw [h, abs_zero] at hso
    linarith
  have hCe1 : |Ce| ≤ 1 := by
    have h1 : Ce * Ce ≤ 1 := by nlinarith [mul_self_nonneg Se, hp1]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hCe01 : |Ce₀| ≤ 1 := by
    have h1 : Ce₀ * Ce₀ ≤ 1 := by nlinarith [mul_self_nonneg Se₀, hp10]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hSe1 : |Se| ≤ 1 := by
    have h1 : Se * Se ≤ 1 := by nlinarith [mul_self_nonneg Ce, hp1]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hSe01 : |Se₀| ≤ 1 := by
    have h1 : Se₀ * Se₀ ≤ 1 := by nlinarith [mul_self_nonneg Ce₀, hp10]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hd0 : 0 ≤ d := (abs_nonneg (Ce - Ce₀)).trans hdC
  -- scale perturbation |k^2 - k0^2| <= 4d
  have hCC : |Ce * Ce - Ce₀ * Ce₀| ≤ 2 * d := by
    have e : Ce * Ce - Ce₀ * Ce₀ = (Ce - Ce₀) * (Ce + Ce₀) := by ring
    have hsum : |Ce + Ce₀| ≤ 2 := by
      calc |Ce + Ce₀| ≤ |Ce| + |Ce₀| := abs_add_le Ce Ce₀
        _ ≤ 2 := by linarith
    rw [e, abs_mul]
    calc |Ce - Ce₀| * |Ce + Ce₀| ≤ d * 2 :=
          mul_le_mul hdC hsum (abs_nonneg _) hd0
      _ = 2 * d := by ring
  have hSS : |Se * Se - Se₀ * Se₀| ≤ 2 * d := by
    have e : Se * Se - Se₀ * Se₀ = (Se - Se₀) * (Se + Se₀) := by ring
    have hsum : |Se + Se₀| ≤ 2 := by
      calc |Se + Se₀| ≤ |Se| + |Se₀| := abs_add_le Se Se₀
        _ ≤ 2 := by linarith
    rw [e, abs_mul]
    calc |Se - Se₀| * |Se + Se₀| ≤ d * 2 :=
          mul_le_mul hdS hsum (abs_nonneg _) hd0
      _ = 2 * d := by ring
  have hk2 : |secScale Ce qe Se - secScale Ce₀ qe Se₀| ≤ 4 * d := by
    have hqe1' : |qe| ≤ 1 := by rw [abs_of_nonneg hq0e]; exact hqe1
    have hexp : secScale Ce qe Se - secScale Ce₀ qe Se₀
        = (Ce * Ce - Ce₀ * Ce₀) + qe * (qe * (Se * Se - Se₀ * Se₀)) := by
      unfold secScale
      ring
    have hSS' : |qe * (qe * (Se * Se - Se₀ * Se₀))| ≤ 2 * d := by
      rw [abs_mul, abs_mul]
      have hqe0 : |qe| * |qe| ≤ 1 := by
        calc |qe| * |qe| ≤ 1 * 1 :=
              mul_le_mul hqe1' hqe1' (abs_nonneg _) (by norm_num)
          _ = 1 := by ring
      calc |qe| * (|qe| * |Se * Se - Se₀ * Se₀|)
          = |qe| * |qe| * |Se * Se - Se₀ * Se₀| := by ring
        _ ≤ 1 * (2 * d) :=
            mul_le_mul hqe0 hSS (abs_nonneg _) (by positivity)
        _ = 2 * d := by ring
    rw [hexp]
    calc |(Ce * Ce - Ce₀ * Ce₀) + qe * (qe * (Se * Se - Se₀ * Se₀))|
        ≤ |Ce * Ce - Ce₀ * Ce₀| + |qe * (qe * (Se * Se - Se₀ * Se₀))| :=
          abs_add_le _ _
      _ ≤ 2 * d + 2 * d := add_le_add hCC hSS'
      _ = 4 * d := by ring
  -- table entries A, C (the even-direction entries; B, D fixed)
  have hA : |tabA Ce qe Se u x - tabA Ce₀ qe Se₀ u x| ≤ 4 * d / m := by
    unfold tabA
    exact tab_type1_sector_perturb m d Ce qe Se Ce₀ Se₀ x u hm hm1 hq0e hqe1
      hmu hu1 hmx hx1 hp1 hp10 hdC hdS
  have hC : |tabC Ce qe Se v z - tabC Ce₀ qe Se₀ v z| ≤ 4 * d / m := by
    unfold tabC
    exact tab_type1_sector_perturb m d Ce qe Se Ce₀ Se₀ z v hm hm1 hq0e hqe1
      hmv hv1 hmz hz1 hp1 hp10 hdC hdS
  -- B, D bounds (fixed odd direction)
  have hup : 0 < u := lt_of_lt_of_le hm hmu
  have hvp : 0 < v := lt_of_lt_of_le hm hmv
  have hBm : m ≤ tabB Co qo So u v :=
    (tabB_bounds m Co qo So u v hm hm1 hqo hqo1 hup hmu hu1 hmv hv1 hp2).1
  have hB1b : tabB Co qo So u v ≤ 1 / m :=
    (tabB_bounds m Co qo So u v hm hm1 hqo hqo1 hup hmu hu1 hmv hv1 hp2).2
  have hDm : m ≤ tabD Co qo So u v :=
    (tabD_bounds m Co qo So u v hm hm1 hqo hqo1 hvp hmv hv1 hmu hu1 hp2).1
  have hD1b : tabD Co qo So u v ≤ 1 / m :=
    (tabD_bounds m Co qo So u v hm hm1 hqo hqo1 hvp hmv hv1 hmu hu1 hp2).2
  have hBpos : 0 ≤ tabB Co qo So u v := by linarith
  have hDpos : 0 ≤ tabD Co qo So u v := by linarith
  -- determinant floors at both directions
  have hQ2 : 2 * m * m ≤ tabA Ce qe Se u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce qe Se v z :=
    tab_AD_BC_ge m Ce Se Co So qe qo u v x z hm hm1 hqe hqe1 hqo hqo1
      hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp1 hp2
  have hQ02 : 2 * m * m ≤ tabA Ce₀ qe Se₀ u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce₀ qe Se₀ v z :=
    tab_AD_BC_ge m Ce₀ Se₀ Co So qe qo u v x z hm hm1 hqe hqe1 hqo hqo1
      hmu hmv hmx hmz hu1 hv1 hx1 hz1 hp10 hp2
  -- determinant perturbation
  have hQpert : |(tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z)
        - (tabA Ce₀ qe Se₀ u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce₀ qe Se₀ v z)| ≤ 8 * d / m ^ 2 := by
    have e : (tabA Ce qe Se u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce qe Se v z)
        - (tabA Ce₀ qe Se₀ u x * tabD Co qo So u v
          + tabB Co qo So u v * tabC Ce₀ qe Se₀ v z)
        = tabD Co qo So u v * (tabA Ce qe Se u x - tabA Ce₀ qe Se₀ u x)
          + tabB Co qo So u v * (tabC Ce qe Se v z - tabC Ce₀ qe Se₀ v z) := by
      ring
    have s1 : |tabD Co qo So u v * (tabA Ce qe Se u x - tabA Ce₀ qe Se₀ u x)|
        ≤ (1 / m) * (4 * d / m) := by
      rw [abs_mul, abs_of_nonneg hDpos]
      exact mul_le_mul hD1b hA (abs_nonneg _) (by positivity)
    have s2 : |tabB Co qo So u v * (tabC Ce qe Se v z - tabC Ce₀ qe Se₀ v z)|
        ≤ (1 / m) * (4 * d / m) := by
      rw [abs_mul, abs_of_nonneg hBpos]
      exact mul_le_mul hB1b hC (abs_nonneg _) (by positivity)
    have hrw : (8:ℝ) * d / m ^ 2
        = (1 / m) * (4 * d / m) + (1 / m) * (4 * d / m) := by
      field_simp [(pow_pos hm 2).ne']
      ring
    rw [e, hrw]
    exact (abs_add_le _ _).trans (add_le_add s1 s2)
  -- scale ceilings
  have hk0 : 0 ≤ secScale Ce qe Se := secScale_nonneg Ce qe Se
  have hk1 : secScale Ce qe Se ≤ 1 := secScale_le_one Ce qe Se hq0e hqe1 hp1
  have hk00 : 0 ≤ secScale Ce₀ qe Se₀ := secScale_nonneg Ce₀ qe Se₀
  have hk01 : secScale Ce₀ qe Se₀ ≤ 1 := secScale_le_one Ce₀ qe Se₀ hq0e hqe1 hp10
  -- the generic coefficient core
  have key : ∀ (W k2 k20 Q Q0 : ℝ), m ≤ W → W ≤ 1 / m → 0 ≤ k2 → k2 ≤ 1 →
      0 ≤ k20 → k20 ≤ 1 → 2 * m * m ≤ Q → 2 * m * m ≤ Q0 →
      |k2 - k20| ≤ 4 * d → |Q - Q0| ≤ 8 * d / m ^ 2 →
      |2 * k2 * W / (So * Q) - 2 * k20 * W / (So * Q0)|
        ≤ 8 * d / (δ * m ^ 7) := by
    intro W k2 k20 Q Q0 hWm hW1 hk0' hk1' hk00' hk01' hQ2' hQ02' hf hgd
    have hWpos : 0 ≤ W := by linarith
    have hQp : 0 < Q := by nlinarith [hQ2', mul_pos hm hm]
    have hQ0p : 0 < Q0 := by nlinarith [hQ02', mul_pos hm hm]
    have e1 : 2 * k2 * W / (So * Q) - 2 * k20 * W / (So * Q0)
        = 2 * W * (k2 * Q0 - k20 * Q) / (So * (Q * Q0)) := by
      field_simp
    have hinner : |k2 * Q0 - k20 * Q| ≤ Q0 * (4 * d) + 8 * d / m ^ 2 := by
      have e2 : k2 * Q0 - k20 * Q = Q0 * (k2 - k20) + k20 * (Q0 - Q) := by ring
      have hgd' : |Q0 - Q| ≤ 8 * d / m ^ 2 := by rw [abs_sub_comm]; exact hgd
      have s1 : |Q0 * (k2 - k20)| ≤ Q0 * (4 * d) := by
        rw [abs_mul, abs_of_pos hQ0p]
        exact mul_le_mul_of_nonneg_left hf hQ0p.le
      have s2 : |k20 * (Q0 - Q)| ≤ 8 * d / m ^ 2 := by
        rw [abs_mul, abs_of_nonneg hk00']
        calc k20 * |Q0 - Q| ≤ 1 * (8 * d / m ^ 2) :=
              mul_le_mul hk01' hgd' (abs_nonneg _) (by positivity)
          _ = 8 * d / m ^ 2 := by ring
      rw [e2]
      exact (abs_add_le _ _).trans (add_le_add s1 s2)
    have hnum : |2 * W * (k2 * Q0 - k20 * Q)|
        ≤ 2 * (1 / m) * (Q0 * (4 * d) + 8 * d / m ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg hWpos]
      have hnn : 0 ≤ Q0 * (4 * d) + 8 * d / m ^ 2 :=
        add_nonneg (mul_nonneg hQ0p.le (by positivity))
          (div_nonneg (by positivity) (pow_pos hm 2).le)
      calc 2 * W * |k2 * Q0 - k20 * Q|
          = 2 * (W * |k2 * Q0 - k20 * Q|) := by ring
        _ ≤ 2 * ((1 / m) * (Q0 * (4 * d) + 8 * d / m ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)
            exact mul_le_mul hW1 hinner (abs_nonneg _) (by positivity)
        _ = 2 * (1 / m) * (Q0 * (4 * d) + 8 * d / m ^ 2) := by ring
    have hdenpos : (0:ℝ) < |So| * (Q * Q0) :=
      mul_pos (abs_pos.mpr hSoN) (mul_pos hQp hQ0p)
    have hdenabs : |So * (Q * Q0)| = |So| * (Q * Q0) := by
      rw [abs_mul, abs_of_pos (mul_pos hQp hQ0p)]
    have hstep1 : δ * (Q * Q0) ≤ |So| * (Q * Q0) :=
      mul_le_mul_of_nonneg_right hso (mul_nonneg hQp.le hQ0p.le)
    have hstep3 : δ * ((2 * m * m) * Q0) ≤ δ * (Q * Q0) := by
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      exact mul_le_mul_of_nonneg_right hQ2' hQ0p.le
    have h6d : (0:ℝ) ≤ 8 * d := by positivity
    have hR : 16 * δ * d * (m * m) * Q0 ≤ 8 * d * (|So| * (Q * Q0)) := by
      calc 16 * δ * d * (m * m) * Q0 = 8 * d * (δ * ((2 * m * m) * Q0)) := by ring
        _ ≤ 8 * d * (δ * (Q * Q0)) := mul_le_mul_of_nonneg_left hstep3 h6d
        _ ≤ 8 * d * (|So| * (Q * Q0)) := mul_le_mul_of_nonneg_left hstep1 h6d
    have hmm : (0:ℝ) ≤ m * m := mul_nonneg hm.le hm.le
    have hm26 : m ^ 6 ≤ m * m := by
      have h2 : m * m ≤ 1 := by nlinarith [hm, hm1]
      have h4 : m * m * m * m ≤ 1 := by
        have h := mul_le_mul h2 h2 hmm (by norm_num : (0:ℝ) ≤ 1)
        nlinarith [h]
      calc m ^ 6 = (m * m) * (m * m * m * m) := by ring
        _ ≤ (m * m) * 1 := mul_le_mul_of_nonneg_left h4 hmm
        _ = m * m := by ring
    have hL : 2 * (1 / m) * (Q0 * (4 * d) + 8 * d / m ^ 2) * (δ * m ^ 7)
        ≤ 16 * δ * d * (m * m) * Q0 := by
      have hsplit : 2 * (1 / m) * (Q0 * (4 * d) + 8 * d / m ^ 2) * (δ * m ^ 7)
          = 2 * (1 / m) * (Q0 * (4 * d)) * (δ * m ^ 7)
            + 2 * (1 / m) * (8 * d / m ^ 2) * (δ * m ^ 7) := by ring
      have p1 : 2 * (1 / m) * (Q0 * (4 * d)) * (δ * m ^ 7)
          ≤ 8 * δ * d * Q0 * (m * m) := by
        have ep1 : 2 * (1 / m) * (Q0 * (4 * d)) * (δ * m ^ 7)
            = 8 * δ * d * Q0 * m ^ 6 := by
          field_simp [(pow_pos hm 7).ne']
          ring
        rw [ep1]
        have hnn : (0:ℝ) ≤ 8 * δ * d * Q0 := by positivity
        calc 8 * δ * d * Q0 * m ^ 6 = (8 * δ * d * Q0) * m ^ 6 := by ring
          _ ≤ (8 * δ * d * Q0) * (m * m) := mul_le_mul_of_nonneg_left hm26 hnn
          _ = 8 * δ * d * Q0 * (m * m) := by ring
      have p2 : 2 * (1 / m) * (8 * d / m ^ 2) * (δ * m ^ 7)
          ≤ 8 * δ * d * (m * m) * Q0 := by
        have ep2 : 2 * (1 / m) * (8 * d / m ^ 2) * (δ * m ^ 7)
            = 16 * δ * d * m ^ 4 := by
          field_simp [(pow_pos hm 2).ne', (pow_pos hm 7).ne']
          ring
        rw [ep2]
        have base : 16 * m ^ 4 ≤ 8 * (m * m) * Q0 := by
          calc 16 * m ^ 4 = 8 * (m * m) * (2 * m * m) := by ring
            _ ≤ 8 * (m * m) * Q0 :=
                mul_le_mul_of_nonneg_left hQ02' (mul_nonneg (by norm_num) hmm)
        have nn : (0:ℝ) ≤ δ * d := mul_nonneg hδ.le (by positivity)
        have nR : (0:ℝ) ≤ 8 * (m * m) * Q0 :=
          mul_nonneg (mul_nonneg (by norm_num) hmm) hQ0p.le
        calc 16 * δ * d * m ^ 4 = (16 * m ^ 4) * (δ * d) := by ring
          _ ≤ (8 * (m * m) * Q0) * (δ * d) := mul_le_mul base le_rfl nn nR
          _ = 8 * δ * d * (m * m) * Q0 := by ring
      rw [hsplit]
      calc 2 * (1 / m) * (Q0 * (4 * d)) * (δ * m ^ 7)
            + 2 * (1 / m) * (8 * d / m ^ 2) * (δ * m ^ 7)
          ≤ 8 * δ * d * Q0 * (m * m) + 8 * δ * d * (m * m) * Q0 :=
            add_le_add p1 p2
        _ = 16 * δ * d * (m * m) * Q0 := by ring
    rw [e1, abs_div, hdenabs]
    rw [div_le_div_iff₀ hdenpos (mul_pos hδ (pow_pos hm 7))]
    calc |2 * W * (k2 * Q0 - k20 * Q)| * (δ * m ^ 7)
        ≤ 2 * (1 / m) * (Q0 * (4 * d) + 8 * d / m ^ 2) * (δ * m ^ 7) :=
          mul_le_mul_of_nonneg_right hnum
            (mul_nonneg hδ.le (pow_nonneg hm.le 7))
      _ ≤ 16 * δ * d * (m * m) * Q0 := hL
      _ ≤ 8 * d * (|So| * (Q * Q0)) := hR
  have hDterm := key (tabD Co qo So u v) (secScale Ce qe Se)
    (secScale Ce₀ qe Se₀)
    (tabA Ce qe Se u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce qe Se v z)
    (tabA Ce₀ qe Se₀ u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce₀ qe Se₀ v z)
    hDm hD1b hk0 hk1 hk00 hk01 hQ2 hQ02 hk2 hQpert
  have hBterm := key (tabB Co qo So u v) (secScale Ce qe Se)
    (secScale Ce₀ qe Se₀)
    (tabA Ce qe Se u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce qe Se v z)
    (tabA Ce₀ qe Se₀ u x * tabD Co qo So u v
      + tabB Co qo So u v * tabC Ce₀ qe Se₀ v z)
    hBm hB1b hk0 hk1 hk00 hk01 hQ2 hQ02 hk2 hQpert
  exact le_trans (add_le_add hDterm hBterm) (le_of_eq (by ring))

end SchurPerturb

/-! ## The near-product stable patch (21): the sector rotation layer

Draft (21) replaces a nearly degenerate sector rotation `R_θ` with
`|sin 2θ| ≤ δ` by a nearest multiple `θ₀` of `π/2`, at operator-norm cost
at most `δ`.  This section is the rotation layer of that argument: the
reference matrix `rot2 θ`, its exact operator-norm difference identity
`‖R_θ − R_θ₀‖ = 2·|sin((θ−θ₀)/2)|`, the draft's middle inequality
`2·|sin(Δ/2)| ≤ |sin 2Δ|` for `|Δ| ≤ π/4` (proved via
`2·cos(Δ/2)·|cos Δ| ≥ 2·(√2/2)·(√2/2) = 1`, the draft's
`2cos((θ−θ₀)/2)cos(θ−θ₀) ≥ 1` in absolute-value form), and the combined
near-product estimate.  The same statement applies verbatim to the odd
rotation `R_φ` (the draft's `|s_o| ≤ δ` case) by applying it to `φ`.

Two honest adaptations are recorded in the workspace README: (i) unlike
the rest of the module, these statements live in the half-angle
(trigonometric) world of the actual energy-basis unitaries — the
double-angle sector parameters `(Ce, Se)` determine `θ` only up to the
half-angle choice, so the patch is stated directly for `θ`; and (ii) the
draft's `‖·‖_op` is realized as Mathlib's scoped `L2` operator norm on
real matrices (`Matrix.Norms.L2Operator`), via the C*-identity
`‖Aᴴ·A‖ = ‖A‖²` on `Aᵀ·A = (2 − 2cos Δ)·1`.  The remaining parts of the
draft's patch — the reference one-product-sector coefficient selection
(22) and the filtered-source perturbation bounds (23)–(24) — are not
formalized here. -/

section Rot2Patch

open scoped Matrix.Norms.L2Operator

/-- The reference sector rotation `R_θ` of draft (21). -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem rot2_zero : rot2 0 = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [rot2]

/-- The rotation angle adds: `R_(a+b) = R_a · R_b`. -/
theorem rot2_add (a b : ℝ) : rot2 (a + b) = rot2 a * rot2 b := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [rot2, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_add, Real.cos_add]
  all_goals ring

/-- Rotations are orthogonal: `R_θᵀ · R_θ = 1`. -/
theorem rot2_transpose_mul_self (a : ℝ) : (rot2 a)ᵀ * rot2 a = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [rot2, transpose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals linarith [Real.sin_sq_add_cos_sq a]

/-- Difference of two rotations: the transpose square is exactly
`(2 − 2cos Δ)·1` with `Δ` the angle difference. -/
theorem rot2_sub_transpose_mul_self (a b : ℝ) :
    (rot2 a - rot2 b)ᵀ * (rot2 a - rot2 b) = (2 - 2 * Real.cos (a - b)) • 1 := by
  have hsplit : rot2 a - rot2 b = rot2 b * (rot2 (a - b) - 1) := by
    have h : rot2 (b + (a - b)) = rot2 b * rot2 (a - b) := rot2_add b (a - b)
    rw [show b + (a - b) = a by ring] at h
    rw [h]; simp [mul_sub]
  have hT : (rot2 a - rot2 b)ᵀ * (rot2 a - rot2 b)
      = (rot2 (a - b) - 1)ᵀ * ((rot2 b)ᵀ * rot2 b) * (rot2 (a - b) - 1) := by
    rw [hsplit, Matrix.transpose_mul]
    noncomm_ring
  rw [hT, rot2_transpose_mul_self b, Matrix.mul_one]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [rot2, transpose_apply, Matrix.sub_apply, Matrix.add_apply, one_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two]
  all_goals nlinarith [Real.sin_sq_add_cos_sq (a - b)]

/-- Draft (21), first identity: the operator norm of the difference of two
rotations is exactly `2·|sin(Δ/2)`. -/
theorem rot2_sub_opNorm (a b : ℝ) :
    ‖rot2 a - rot2 b‖ = 2 * |Real.sin ((a - b) / 2)| := by
  have key := Matrix.l2_opNorm_conjTranspose_mul_self (rot2 a - rot2 b)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, rot2_sub_transpose_mul_self] at key
  have hcos : 0 ≤ 2 - 2 * Real.cos (a - b) := by
    have := Real.cos_le_one (a - b); linarith
  rw [norm_smul, Real.norm_of_nonneg hcos, norm_one, mul_one] at key
  have hsq : 2 - 2 * Real.cos (a - b)
      = (2 * |Real.sin ((a - b) / 2)|) * (2 * |Real.sin ((a - b) / 2)|) := by
    have h2 : Real.cos (2 * ((a - b) / 2)) = 2 * Real.cos ((a - b) / 2) ^ 2 - 1 :=
      Real.cos_two_mul _
    rw [show 2 * ((a - b) / 2) = (a - b) by ring] at h2
    have h3 : Real.sin ((a - b) / 2) ^ 2 + Real.cos ((a - b) / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    have habs : |Real.sin ((a - b) / 2)| * |Real.sin ((a - b) / 2)|
        = Real.sin ((a - b) / 2) * Real.sin ((a - b) / 2) :=
      abs_mul_abs_self _
    nlinarith [h2, h3, habs]
  rw [hsq] at key
  have hs : 0 ≤ 2 * |Real.sin ((a - b) / 2)| := by positivity
  have hn := norm_nonneg (rot2 a - rot2 b)
  nlinarith [sq_nonneg (‖rot2 a - rot2 b‖ - 2 * |Real.sin ((a - b) / 2)|)]

/-- Auxiliary: on `|t| ≤ π/4` the cosine stays above `√2/2` in absolute
value (the draft's `cos(θ−θ₀) ≥ √2/2` bound). -/
theorem abs_cos_ge_sqrt_two_div_two {t : ℝ} (h : |t| ≤ Real.pi / 4) :
    Real.sqrt 2 / 2 ≤ |Real.cos t| := by
  have h0 : 0 ≤ |t| := abs_nonneg t
  have hpi : Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
  have hle : |t| ≤ Real.pi := h.trans hpi
  have hcpos : 0 ≤ Real.cos t := by
    rw [← Real.cos_abs]
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> linarith
  rw [abs_of_nonneg hcpos, ← Real.cos_abs]
  calc Real.sqrt 2 / 2 = Real.cos (Real.pi / 4) := Real.cos_pi_div_four.symm
    _ ≤ Real.cos |t| := Real.cos_le_cos_of_nonneg_of_le_pi h0 hpi h

/-- Draft (21), middle inequality: for `|Δ| ≤ π/4`,
`2·|sin(Δ/2)| ≤ |sin 2Δ|`. -/
theorem two_abs_sin_half_le_abs_sin_two_mul (Δ : ℝ) (h : |Δ| ≤ Real.pi / 4) :
    2 * |Real.sin (Δ / 2)| ≤ |Real.sin (2 * Δ)| := by
  have e2 : Real.sin Δ = 2 * Real.sin (Δ / 2) * Real.cos (Δ / 2) := by
    have hsin := Real.sin_two_mul (Δ / 2)
    rw [show 2 * (Δ / 2) = Δ by ring] at hsin
    exact hsin
  have hc1 : Real.sqrt 2 / 2 ≤ |Real.cos (Δ / 2)| :=
    abs_cos_ge_sqrt_two_div_two (by
      rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith [Real.pi_pos])
  have hc2 : Real.sqrt 2 / 2 ≤ |Real.cos Δ| := abs_cos_ge_sqrt_two_div_two h
  have hprod : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) ≤ |Real.cos (Δ / 2)| * |Real.cos Δ| :=
    mul_le_mul hc1 hc2 (by positivity) (by positivity)
  have hsq2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    field_simp
    exact Real.sq_sqrt (by norm_num)
  have hnorm : |Real.sin (2 * Δ)|
      = 4 * |Real.sin (Δ / 2)| * (|Real.cos (Δ / 2)| * |Real.cos Δ|) := by
    rw [Real.sin_two_mul, e2]
    simp only [abs_mul, abs_two]
    ring
  rw [hnorm]
  have hcprod : (1 : ℝ) / 2 ≤ |Real.cos (Δ / 2)| * |Real.cos Δ| :=
    hsq2.symm.trans_le hprod
  nlinarith [abs_nonneg (Real.sin (Δ / 2)), hcprod]

/-- Draft (21), sign reduction: for a multiple `θ₀` of `π/2` the doubled
angle `2θ` has the same sine in absolute value as `2(θ−θ₀)`. -/
theorem abs_sin_two_mul_eq_of_half_pi_mul (θ θ₀ : ℝ) (k : ℤ)
    (h : θ₀ = (k : ℝ) * (Real.pi / 2)) :
    |Real.sin (2 * θ)| = |Real.sin (2 * (θ - θ₀))| := by
  have hsplit : 2 * θ = (k : ℝ) * Real.pi + 2 * (θ - θ₀) := by
    rw [h]; ring
  rw [hsplit, Real.sin_add, Real.sin_int_mul_pi, zero_mul, zero_add,
    Real.cos_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- Draft (21): if `|sin 2θ| ≤ δ` and `θ₀` is a nearest multiple of `π/2`
(`|θ − θ₀| ≤ π/4`), then the reference rotation moves by at most `δ` in
operator norm. -/
theorem rot2_near_product_opNorm_le (θ θ₀ δ : ℝ) (k : ℤ)
    (h₀ : θ₀ = (k : ℝ) * (Real.pi / 2)) (h₁ : |θ - θ₀| ≤ Real.pi / 4)
    (hδ : |Real.sin (2 * θ)| ≤ δ) :
    ‖rot2 θ - rot2 θ₀‖ ≤ δ := by
  rw [rot2_sub_opNorm]
  calc 2 * |Real.sin ((θ - θ₀) / 2)|
      ≤ |Real.sin (2 * (θ - θ₀))| := two_abs_sin_half_le_abs_sin_two_mul _ h₁
    _ = |Real.sin (2 * θ)| := (abs_sin_two_mul_eq_of_half_pi_mul θ θ₀ k h₀).symm
    _ ≤ δ := hδ

/-- Draft (22), selection rule: every angle admits a nearest multiple of
`π/2` within `π/4` (obtained by rounding `2θ/π`). -/
theorem exists_half_pi_mul_near (θ : ℝ) :
    ∃ k : ℤ, |θ - (k : ℝ) * (Real.pi / 2)| ≤ Real.pi / 4 := by
  refine ⟨round (2 * θ / Real.pi), ?_⟩
  have hr := abs_sub_round (2 * θ / Real.pi)
  have hpi : (0:ℝ) < Real.pi / 2 := by positivity
  have e : θ - ((round (2 * θ / Real.pi) : ℝ)) * (Real.pi / 2)
      = (Real.pi / 2) * (2 * θ / Real.pi - round (2 * θ / Real.pi)) := by
    field_simp [Real.pi_pos.ne']
  rw [e, abs_mul, abs_of_pos hpi]
  calc Real.pi / 2 * |2 * θ / Real.pi - round (2 * θ / Real.pi)|
      ≤ Real.pi / 2 * (1 / 2) := mul_le_mul_of_nonneg_left hr hpi.le
    _ = Real.pi / 4 := by ring

/-- Draft (22), selection: if `|sin 2θ| ≤ δ`, then a multiple `θ₀ = k·π/2`
of `π/2` exists with `‖R_θ − R_θ₀‖ ≤ δ` — the (21) stability estimate of
`rot2_near_product_opNorm_le` closed into an explicit selection. -/
theorem rot2_near_product_select (θ δ : ℝ) (hδ : |Real.sin (2 * θ)| ≤ δ) :
    ∃ k : ℤ, ‖rot2 θ - rot2 ((k : ℝ) * (Real.pi / 2))‖ ≤ δ := by
  obtain ⟨k, hk⟩ := exists_half_pi_mul_near θ
  exact ⟨k, rot2_near_product_opNorm_le θ ((k : ℝ) * (Real.pi / 2)) δ k rfl hk hδ⟩

end Rot2Patch

/-! ## Draft (22) reference sector and the `θ ↔ (Ce, Se)` coordinate bridge

The draft's reference sector for the stable patch is a product parity
sector: a rotation angle `θ₀` that is a multiple of `π/2`, for which the
doubled-angle parameters `(cos 2θ₀, sin 2θ₀)` equal `((−1)^k, 0)` and the
sector has unit scale.  This section records (i) the exact bridge between
the rotation layer of (21) and the double-angle sector coordinates — the
draft's boundary matrix `J = s•Z + c•X` of (8) is the `X`-conjugate
`R_θᵀ·X·R_θ` — and (ii) the consumption of the (16) module cost bound at
the reference parameter point, the module form of the draft's reference
budget `B₀ = 24m⁻³` of (22): the module's own accounting
(`symSub_cost_bound`) applies verbatim at the reference because the
reference pair satisfies the double-angle normalization. -/

section RefSectorBridge

/-- Coordinate bridge, exact identity: the draft's sector boundary matrix
`J = s•Z + c•X` of (8) is the `X`-conjugated rotation
`R_θᵀ · X · R_θ = secJup (sin 2θ) (cos 2θ)`, where `secJup 0 1` is the
sector `X` and `(sin 2θ, cos 2θ)` are the doubled-angle sector
parameters.  This is the first formal link between the half-angle
rotation layer of (21) and the double-angle sector world of the rest of
the module. -/
theorem rot2_transpose_mul_secJup_mul_rot2 (θ : ℝ) :
    (rot2 θ)ᵀ * secJup 0 1 * rot2 θ
      = secJup (Real.sin (2 * θ)) (Real.cos (2 * θ)) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [rot2, secJup, transpose_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Real.sin_two_mul, Real.cos_two_mul]
  all_goals nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The doubled-angle pair of a rotation is normalized:
`(sin 2θ)² + (cos 2θ)² = 1` — every rotation lands on the parameter
surface of the sector world. -/
theorem rot2_double_angle_normalized (θ : ℝ) :
    Real.sin (2 * θ) * Real.sin (2 * θ)
      + Real.cos (2 * θ) * Real.cos (2 * θ) = 1 := by
  rw [← pow_two, ← pow_two]
  exact Real.sin_sq_add_cos_sq (2 * θ)

/-- Doubled-angle values at a product reference `θ₀ = k·π/2`: the sine
vanishes. -/
theorem sin_two_mul_half_pi_mul (k : ℤ) :
    Real.sin (2 * (k : ℝ) * (Real.pi / 2)) = 0 := by
  have h : 2 * (k : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by ring
  rw [h]
  exact Real.sin_int_mul_pi k

/-- Doubled-angle values at a product reference `θ₀ = k·π/2`: the cosine
is `(−1)^k`. -/
theorem cos_two_mul_half_pi_mul (k : ℤ) :
    Real.cos (2 * (k : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ (k : ℤ) := by
  have h : 2 * (k : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by ring
  rw [h]
  exact Real.cos_int_mul_pi k

/-- At a product reference the sector scale is exactly one (`k = 1`: the
normalized direction needs no square root) — the double-angle
realization of the draft's product sector. -/
theorem ref_sector_secScale (k : ℤ) (q : ℝ) :
    secScale (Real.cos (2 * (k : ℝ) * (Real.pi / 2))) q
        (Real.sin (2 * (k : ℝ) * (Real.pi / 2))) = 1 := by
  have hc : ((-1 : ℝ) ^ (k : ℤ)) * ((-1 : ℝ) ^ (k : ℤ)) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul k, zpow_mul]
    have h2 : ((-1 : ℝ) ^ ((2 : ℤ))) = 1 := by norm_num
    rw [h2, one_zpow]
  unfold secScale
  rw [sin_two_mul_half_pi_mul, cos_two_mul_half_pi_mul, mul_zero,
    zero_pow two_ne_zero, add_zero, pow_two]
  exact hc

/-- At a product reference the boundary matrix is the signed sector `X`:
`secJup (sin 2θ₀) (cos 2θ₀) = (−1)^k • X`. -/
theorem ref_sector_secJup (k : ℤ) :
    secJup (Real.sin (2 * (k : ℝ) * (Real.pi / 2)))
        (Real.cos (2 * (k : ℝ) * (Real.pi / 2)))
      = ((-1 : ℝ) ^ (k : ℤ)) • secJup 0 1 := by
  rw [sin_two_mul_half_pi_mul, cos_two_mul_half_pi_mul]
  ext p q
  fin_cases p <;> fin_cases q <;> simp [secJup, Matrix.smul_apply]

/-- Draft (22) reference budget, module form: at the product reference
parameter point the (16) subtraction-cost bound `24/m³` applies verbatim
— the module analogue of consuming the reference budget
`B₀ = 24m⁻³` of (22) in canonical axes, since the reference
`(cos 2θ₀, sin 2θ₀)` satisfies the double-angle normalization. -/
theorem ref_sector_cost_bound (m Co So qe qo u v x z : ℝ) (k : ℤ)
    (i j l r : Fin 2)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp2 : Co * Co + So * So = 1) :
    symSubCost (Real.cos (2 * (k : ℝ) * (Real.pi / 2)))
        (Real.sin (2 * (k : ℝ) * (Real.pi / 2))) Co So qe qo u v x z i j l r
      ≤ 24 / m ^ 3 := by
  refine symSub_cost_bound m _ _ Co So qe qo u v x z hm hm1 hqe hqe1 hqo hqo1
    hmu hmv hmx hmz hu1 hv1 hx1 hz1 ?_ hp2 i j l r
  rw [← pow_two, ← pow_two, add_comm]
  exact Real.sin_sq_add_cos_sq (2 * (k : ℝ) * (Real.pi / 2))

open scoped Matrix.Norms.L2Operator in
/-- Draft (23) full chain, angle form: with the even sector direction
realized as the doubled-angle pair `(Ce, Se) = (cos 2θ, sin 2θ)` of a
rotation `θ` — the table-side convention of `ref_sector_secScale` and
`ref_sector_cost_bound` — a rotation perturbation of op norm `d` moves
the `R₀/R₃` inversion-coefficient pair from its product-reference value
`(cos 2θ₀, sin 2θ₀) = ((−1)^k, 0)` by at most `32·d/(δ·m⁷)`.  This
chains the exact op-norm identity of `rot2_sub_opNorm`
(`d ≥ 2|sin((θ−θ₀)/2)|`) through the trigonometric entry bounds
`|sin 2θ| ≤ 2d` and `|cos 2θ − (−1)^k| ≤ 2d` into
`sym_inversion_coeff_sector_perturb_even`, closing the
rotation-angle → sector-direction → table → inversion-coefficient
propagation of (23) inside the module. -/
theorem rot2_angle_to_coeff_perturb_even (m θ Co So qe qo u v x z d δ : ℝ)
    (k : ℤ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hqe : m ≤ qe) (hqe1 : qe ≤ 1) (hqo : m ≤ qo) (hqo1 : qo ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp2 : Co * Co + So * So = 1)
    (hδ : 0 < δ) (hso : δ ≤ |So|)
    (hd : ‖rot2 θ - rot2 ((k : ℝ) * (Real.pi / 2))‖ ≤ d) :
    |2 * secScale (Real.cos (2 * θ)) qe (Real.sin (2 * θ)) * tabD Co qo So u v
        / (So * (tabA (Real.cos (2 * θ)) qe (Real.sin (2 * θ)) u x
            * tabD Co qo So u v
            + tabB Co qo So u v
              * tabC (Real.cos (2 * θ)) qe (Real.sin (2 * θ)) v z))
      - 2 * secScale (Real.cos (2 * (k : ℝ) * (Real.pi / 2))) qe (Real.sin (2 * (k : ℝ) * (Real.pi / 2))) * tabD Co qo So u v
        / (So * (tabA (Real.cos (2 * (k : ℝ) * (Real.pi / 2))) qe (Real.sin (2 * (k : ℝ) * (Real.pi / 2))) u x
            * tabD Co qo So u v
            + tabB Co qo So u v
              * tabC (Real.cos (2 * (k : ℝ) * (Real.pi / 2))) qe (Real.sin (2 * (k : ℝ) * (Real.pi / 2))) v z))|
    + |2 * secScale (Real.cos (2 * θ)) qe (Real.sin (2 * θ)) * tabB Co qo So u v
        / (So * (tabA (Real.cos (2 * θ)) qe (Real.sin (2 * θ)) u x
            * tabD Co qo So u v
            + tabB Co qo So u v
              * tabC (Real.cos (2 * θ)) qe (Real.sin (2 * θ)) v z))
      - 2 * secScale (Real.cos (2 * (k : ℝ) * (Real.pi / 2))) qe (Real.sin (2 * (k : ℝ) * (Real.pi / 2))) * tabB Co qo So u v
        / (So * (tabA (Real.cos (2 * (k : ℝ) * (Real.pi / 2))) qe (Real.sin (2 * (k : ℝ) * (Real.pi / 2))) u x
            * tabD Co qo So u v
            + tabB Co qo So u v
              * tabC (Real.cos (2 * (k : ℝ) * (Real.pi / 2))) qe (Real.sin (2 * (k : ℝ) * (Real.pi / 2))) v z))|
    ≤ 32 * d / (δ * m ^ 7) := by
  have hDhalf : 2 * |Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)| ≤ d := by
    have h3 := rot2_sub_opNorm θ ((k : ℝ) * (Real.pi / 2))
    rw [h3] at hd
    exact hd
  have hsplit : 2 * θ
      = (k : ℝ) * Real.pi + 2 * (θ - (k : ℝ) * (Real.pi / 2)) := by ring
  have hsin0 : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k
  have hcos0 : Real.cos ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ (k : ℤ) :=
    Real.cos_int_mul_pi k
  -- |sin 2θ| = |sin 2Δ| ≤ 2|sin Δ| ≤ 2 · 2|sin(Δ/2)| ≤ 2d
  have hsin : |Real.sin (2 * θ)| ≤ 2 * d := by
    have e : Real.sin (2 * θ)
        = (-1 : ℝ) ^ (k : ℤ)
          * Real.sin (2 * (θ - (k : ℝ) * (Real.pi / 2))) := by
      rw [hsplit, Real.sin_add, hsin0, zero_mul, hcos0, zero_add]
    have h1 : |Real.sin (2 * (θ - (k : ℝ) * (Real.pi / 2)))|
        ≤ 2 * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| := by
      have hsm := Real.sin_two_mul (θ - (k : ℝ) * (Real.pi / 2))
      rw [hsm, abs_mul, abs_mul, abs_two]
      calc (2:ℝ) * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))|
            * |Real.cos (θ - (k : ℝ) * (Real.pi / 2))|
          ≤ 2 * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = 2 * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| := by ring
    have h2 : |Real.sin (θ - (k : ℝ) * (Real.pi / 2))|
        ≤ 2 * |Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)| := by
      have hsm : Real.sin (θ - (k : ℝ) * (Real.pi / 2))
          = 2 * Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)
            * Real.cos ((θ - (k : ℝ) * (Real.pi / 2)) / 2) := by
        have h := Real.sin_two_mul ((θ - (k : ℝ) * (Real.pi / 2)) / 2)
        rw [show 2 * ((θ - (k : ℝ) * (Real.pi / 2)) / 2)
          = θ - (k : ℝ) * (Real.pi / 2) by ring] at h
        exact h
      rw [hsm, abs_mul, abs_mul, abs_two]
      calc (2:ℝ) * |Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)|
            * |Real.cos ((θ - (k : ℝ) * (Real.pi / 2)) / 2)|
          ≤ 2 * |Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = 2 * |Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)| := by ring
    rw [e, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    linarith
  -- |cos 2θ - (-1)^k| = 1 - cos 2Δ = 2 sin²Δ ≤ 2|sin Δ| ≤ 2d
  have hcos : |Real.cos (2 * θ) - (-1 : ℝ) ^ (k : ℤ)| ≤ 2 * d := by
    have e : Real.cos (2 * θ)
        = (-1 : ℝ) ^ (k : ℤ)
          * Real.cos (2 * (θ - (k : ℝ) * (Real.pi / 2))) := by
      rw [hsplit, Real.cos_add, hsin0, zero_mul, hcos0, sub_zero]
    have hle : Real.cos (2 * (θ - (k : ℝ) * (Real.pi / 2))) ≤ 1 :=
      Real.cos_le_one _
    have hsq : 1 - Real.cos (2 * (θ - (k : ℝ) * (Real.pi / 2)))
        = 2 * Real.sin (θ - (k : ℝ) * (Real.pi / 2))
          * Real.sin (θ - (k : ℝ) * (Real.pi / 2)) := by
      have h1 := Real.cos_two_mul (θ - (k : ℝ) * (Real.pi / 2))
      have h2 := Real.sin_sq_add_cos_sq (θ - (k : ℝ) * (Real.pi / 2))
      nlinarith [h1, h2]
    have h1 : |Real.sin (2 * (θ - (k : ℝ) * (Real.pi / 2)))|
        ≤ 2 * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| := by
      have hsm := Real.sin_two_mul (θ - (k : ℝ) * (Real.pi / 2))
      rw [hsm, abs_mul, abs_mul, abs_two]
      calc (2:ℝ) * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))|
            * |Real.cos (θ - (k : ℝ) * (Real.pi / 2))|
          ≤ 2 * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = 2 * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| := by ring
    have h2 : |Real.sin (θ - (k : ℝ) * (Real.pi / 2))|
        ≤ 2 * |Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)| := by
      have hsm : Real.sin (θ - (k : ℝ) * (Real.pi / 2))
          = 2 * Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)
            * Real.cos ((θ - (k : ℝ) * (Real.pi / 2)) / 2) := by
        have h := Real.sin_two_mul ((θ - (k : ℝ) * (Real.pi / 2)) / 2)
        rw [show 2 * ((θ - (k : ℝ) * (Real.pi / 2)) / 2)
          = θ - (k : ℝ) * (Real.pi / 2) by ring] at h
        exact h
      rw [hsm, abs_mul, abs_mul, abs_two]
      calc (2:ℝ) * |Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)|
            * |Real.cos ((θ - (k : ℝ) * (Real.pi / 2)) / 2)|
          ≤ 2 * |Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = 2 * |Real.sin ((θ - (k : ℝ) * (Real.pi / 2)) / 2)| := by ring
    have hs2 : 2 * Real.sin (θ - (k : ℝ) * (Real.pi / 2))
          * Real.sin (θ - (k : ℝ) * (Real.pi / 2))
        ≤ 2 * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| := by
      have hle1 : |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| ≤ 1 :=
        Real.abs_sin_le_one _
      have hnn : (0:ℝ) ≤ |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| :=
        abs_nonneg _
      have hkey : |Real.sin (θ - (k : ℝ) * (Real.pi / 2))|
          - |Real.sin (θ - (k : ℝ) * (Real.pi / 2))|
            * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| ≥ 0 := by
        have hp : (1 - |Real.sin (θ - (k : ℝ) * (Real.pi / 2))|)
            * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| ≥ 0 := by
          exact mul_nonneg (by linarith) hnn
        linarith
      have hsq2' : |Real.sin (θ - (k : ℝ) * (Real.pi / 2))|
          * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))|
          ≤ |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| := by linarith
      have heq : Real.sin (θ - (k : ℝ) * (Real.pi / 2))
          * Real.sin (θ - (k : ℝ) * (Real.pi / 2))
          = |Real.sin (θ - (k : ℝ) * (Real.pi / 2))|
            * |Real.sin (θ - (k : ℝ) * (Real.pi / 2))| :=
        (abs_mul_abs_self _).symm
      have hnorm : 2 * Real.sin (θ - (k : ℝ) * (Real.pi / 2))
            * Real.sin (θ - (k : ℝ) * (Real.pi / 2))
          = 2 * (Real.sin (θ - (k : ℝ) * (Real.pi / 2))
            * Real.sin (θ - (k : ℝ) * (Real.pi / 2))) := by ring
      rw [hnorm, heq]
      exact mul_le_mul_of_nonneg_left hsq2' (by norm_num)
    have habs1 : |(-1 : ℝ) ^ (k : ℤ)| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have e2 : (-1 : ℝ) ^ (k : ℤ) * Real.cos (2 * (θ - (k : ℝ) * (Real.pi / 2)))
          - (-1 : ℝ) ^ (k : ℤ)
        = (-1 : ℝ) ^ (k : ℤ)
          * (Real.cos (2 * (θ - (k : ℝ) * (Real.pi / 2))) - 1) := by ring
    rw [e, e2, abs_mul, habs1, one_mul]
    have habs2 : |Real.cos (2 * (θ - (k : ℝ) * (Real.pi / 2))) - 1|
        = 1 - Real.cos (2 * (θ - (k : ℝ) * (Real.pi / 2))) := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs2, hsq]
    linarith
  -- normalizations of the two doubled-angle pairs
  have hp1 : Real.cos (2 * θ) * Real.cos (2 * θ)
      + Real.sin (2 * θ) * Real.sin (2 * θ) = 1 := by
    rw [← pow_two, ← pow_two, add_comm]
    exact Real.sin_sq_add_cos_sq (2 * θ)
  have hp10 : Real.cos (2 * (k : ℝ) * (Real.pi / 2))
        * Real.cos (2 * (k : ℝ) * (Real.pi / 2))
      + Real.sin (2 * (k : ℝ) * (Real.pi / 2))
        * Real.sin (2 * (k : ℝ) * (Real.pi / 2)) = 1 := by
    have hc : ((-1 : ℝ) ^ (k : ℤ)) * ((-1 : ℝ) ^ (k : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul k, zpow_mul]
      have h2 : ((-1 : ℝ) ^ ((2 : ℤ))) = 1 := by norm_num
      rw [h2, one_zpow]
    rw [cos_two_mul_half_pi_mul, sin_two_mul_half_pi_mul, mul_zero, add_zero]
    exact hc
  have hmain := sym_inversion_coeff_sector_perturb_even m
    (Real.cos (2 * θ)) (Real.sin (2 * θ)) Co So qe qo u v x z
    (Real.cos (2 * (k : ℝ) * (Real.pi / 2)))
    (Real.sin (2 * (k : ℝ) * (Real.pi / 2))) (2 * d) δ
    hm hm1 hqe hqe1 hqo hqo1 hmu hmv hmx hmz hu1 hv1 hx1 hz1
    hp1 hp10 hp2
    (by rw [cos_two_mul_half_pi_mul]; exact hcos)
    (by rw [sin_two_mul_half_pi_mul, sub_zero]; exact hsin)
    hδ hso
  exact le_trans hmain (le_of_eq (by ring))

end RefSectorBridge

/-! ## The quality-semantics bridge: `wordMass` dominates the operator norm

The constant alignment audit (R9) recorded that the module's entrywise
`ℓ¹` mass bounds and the draft's operator-norm bounds are two
self-consistent worlds with no formalized bridge.  This section provides
that bridge: on 2×2 complex matrices, the entrywise `ℓ¹` mass dominates
Mathlib's L2 operator norm (via a Frobenius intermediate), so every
`wordMass` bound in this module can be read as a draft-side
operator-norm bound at the same constant.  Three consumers demonstrate
the conversion on existing accounting results: the (16)–(17) corner
blocks and the (22) Neumann budget. -/

section OpNormBridge

open scoped Matrix.Norms.L2Operator
open scoped Matrix

/-! ### Quality-semantics bridge -/

/-- The Frobenius intermediate: the L2 operator norm of a 2×2 complex
matrix is at most the square root of its entrywise squared mass. -/
theorem opNorm_le_sqrt_entry_sq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
  intro x
  -- per-row Cauchy–Schwarz through the Euclidean inner product
  have hsq : ∀ i : Fin 2, ‖(A.mulVec x.ofLp) i‖ ^ 2
      ≤ (∑ j, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
    intro i
    set u : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun j : Fin 2 => starRingEnd ℂ (A i j)) with hu
    have hrow : (A.mulVec x.ofLp) i = inner ℂ u x := by
      rw [show inner ℂ u x = ∑ j, inner ℂ (u.ofLp j) (x.ofLp j) from
          PiLp.inner_apply u x, hu]
      simp only [RCLike.inner_apply, starRingEnd_self_apply]
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hcs := norm_inner_le_norm (𝕜 := ℂ) u x
    have hun : ‖u‖ ^ 2 = ∑ j, ‖A i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hu]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun t => t ^ 2) (Complex.norm_conj (A i j))
    calc ‖(A.mulVec x.ofLp) i‖ ^ 2 ≤ (‖u‖ * ‖x‖) * (‖u‖ * ‖x‖) := by
          rw [hrow, pow_two]
          exact mul_self_le_mul_self (norm_nonneg _) hcs
      _ = ‖u‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ = (∑ j, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by rw [hun]

  -- assemble over the two rows
  have hsum : ∑ i : Fin 2, ‖(A.mulVec x.ofLp) i‖ ^ 2
      ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
    calc ∑ i : Fin 2, ‖(A.mulVec x.ofLp) i‖ ^ 2
        ≤ ∑ i : Fin 2, (∑ j, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hsq i
      _ = (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by rw [Finset.sum_mul]
  have hnorm : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A) x‖
      = Real.sqrt (∑ i : Fin 2, ‖(A.mulVec x.ofLp) i‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Matrix.ofLp_toEuclideanCLM]
  have hS : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by positivity
  have hrhs : Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖x‖
      = Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖x‖ ^ 2) := by
    rw [Real.sqrt_mul hS, Real.sqrt_sq (norm_nonneg x)]
  rw [hnorm, hrhs]
  exact Real.sqrt_le_sqrt hsum

/-- The quality-semantics bridge of the constant alignment audit: the
entrywise ℓ¹ mass of a 2×2 complex matrix dominates its L2 operator
norm, so every module `wordMass` bound can be read as a draft-side
operator-norm bound. -/
theorem opNorm_le_wordMass (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ ≤ wordMass A := by
  refine le_trans (opNorm_le_sqrt_entry_sq A) ?_
  have hnn : ∀ i j : Fin 2, 0 ≤ ‖A i j‖ := fun _ _ => norm_nonneg _
  have key : (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ (∑ i, ∑ j, ‖A i j‖) ^ 2 := by
    simp only [Fin.sum_univ_two]
    have h00 := hnn 0 0
    have h01 := hnn 0 1
    have h10 := hnn 1 0
    have h11 := hnn 1 1
    nlinarith [mul_nonneg h00 h01, mul_nonneg h00 h10, mul_nonneg h00 h11,
      mul_nonneg h01 h10, mul_nonneg h01 h11, mul_nonneg h10 h11]
  unfold wordMass
  exact Real.sqrt_le_sqrt key |>.trans_eq (Real.sqrt_sq (by positivity))


/-- Consumer (bridge to (17)): the even corner block's operator norm is
at most `2/m` — the draft's `‖W‖ ≤ m⁻²`-class entry read from the
module's `wordMass ≤ 2/m` corner accounting. -/
theorem weven_opNorm_le (m Ce Se Co So u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (i j k l : Fin 2) :
    ‖weven Ce Se Co So u v x z i j k l‖ ≤ 2 / m :=
  le_trans (opNorm_le_wordMass _)
    (weven_wordMass_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1 hx1 hz1
      hp1 hp2 i j k l)

/-- Consumer (bridge to (17)): the odd corner block's operator norm is
at most `2/m`. -/
theorem wodd_opNorm_le (m Ce Se Co So u v x z : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1)
    (hmu : m ≤ u) (hmv : m ≤ v) (hmx : m ≤ x) (hmz : m ≤ z)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hx1 : x ≤ 1) (hz1 : z ≤ 1)
    (hp1 : Ce * Ce + Se * Se = 1) (hp2 : Co * Co + So * So = 1)
    (i j k l : Fin 2) :
    ‖wodd Ce Se Co So u v x z i j k l‖ ≤ 2 / m :=
  le_trans (opNorm_le_wordMass _)
    (wodd_wordMass_le m Ce Se Co So u v x z hm hm1 hmu hmv hmx hmz hu1 hv1 hx1 hz1
      hp1 hp2 i j k l)

/-- Consumer (bridge to (22)): the Neumann recovery `2B₀ = 48/m³`,
previously stated for the entrywise mass, holds verbatim for the L2
operator norm. -/
theorem neumann_ref_budget_opNorm (E M : Matrix (Fin 2) (Fin 2) ℂ) (m : ℝ)
    (hE : ∀ k, ∑ i, ‖E i k‖ ≤ 1 / 2)
    (hM : wordMass M ≤ 24 / m ^ 3) :
    ‖(1 - E)⁻¹ * M‖ ≤ 48 / m ^ 3 :=
  le_trans (opNorm_le_wordMass _) (neumann_ref_budget E M m hE hM)

end OpNormBridge

/-! ## Draft (24), first block: the Gaussian improvement layer

The draft improves the (23) perturbation bounds when the multiplier is
Gaussian: `Φ` is unital completely positive, hence an operator-norm
contraction, giving `‖Q_a‖ ≤ 1`, `‖Q_a(U) − Q_a(U₀)‖ ≤ 4d`, and
`‖𝒯 − I‖ ≤ 8·B₀·d`; with `B₀ = 24/m³` the Gaussian patch radius
`δ = m³/384` makes the Neumann precondition `≤ 1/2`.

The module still carries neither the 4×4 target space nor the energy
basis unitaries of the source layer, so the full (24) chain is not
stated here; what it does carry exactly is the layer's algebraic core,
in the module world of 2×2 complex matrices with the L2 operator norm:

* the Bochner representation of a Gaussian filter as an average of
  unitary conjugations, in finite convex form — a contraction and a
  1-Lipschitz map (`gaussianMix_norm_le`, `gaussianMix_lipschitz`);
* the source map `Q_a(U) = U·Φ(U†P_aU)·U†` for an abstract contractive
  1-Lipschitz filter `φ` inside abstract contractions `U, U₀`, with the
  draft's exact constants: `‖Q_a‖ ≤ 1` (`qSource_norm_le`) and the
  three-telescoping-term bound `‖Q_a(U) − Q_a(U₀)‖ ≤ 4d` with the
  split `X − Y = (Uᴴ−U₀ᴴ)PU + U₀ᴴP(U−U₀)` inside (`qSource_sub_le`;
  the draft's non-Gaussian Schur bound `‖Φ‖ ≤ 2` gives `8d` by the same
  proof);
* the threshold arithmetic `8·(24/m³)·d ≤ 1/2` for `d ≤ m³/384`
  (`gaussian_threshold_le`) and its composition with the module's
  Neumann surrogate, recovering `2B₀ = 48/m³` (`gaussian_neumann_budget`).

Honest adaptations, recorded in the workspace README: the convex
combination is the module stand-in for "unital completely positive"
(the draft's CP premise is weaker than a finite Bochner average; the
contraction direction proved here is the one the draft uses), `U, U₀`
are abstract contractions rather than energy-basis unitaries, and the
word-level `4d` propagation plus the selection operator `𝒯` remain in
the missing source layer. -/

section GaussianLayer

open scoped Matrix.Norms.L2Operator
open scoped Matrix

/-- Three-factor product monotonicity (all factors nonnegative). -/
theorem mul_le_mul_of_triple {a b c x y z : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hz : 0 ≤ z)
    (hax : a ≤ x) (hby : b ≤ y) (hcz : c ≤ z) : a * b * c ≤ x * y * z := by
  have h1 : a * b ≤ x * y := mul_le_mul hax hby hb hx
  calc a * b * c ≤ (x * y) * c := mul_le_mul_of_nonneg_right h1 hc
    _ ≤ (x * y) * z := mul_le_mul_of_nonneg_left hcz (mul_nonneg hx hy)
    _ = x * y * z := rfl

/-- Packing: a nonnegative triple product whose last factor is at most
`t ≥ 0` and whose first two factors are at most one is at most `t`. -/
theorem pack3_last {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (ht : 0 ≤ t) (hct : c ≤ t) : a * b * c ≤ t := by
  have h1 := mul_le_mul_of_triple ha hb hc (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) ht ha1 hb1 hct
  simpa using h1

/-- Packing: a nonnegative triple product whose first factor is at most
`t` and whose other two factors are at most one is at most `t`. -/
theorem pack3_first {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (hat : a ≤ t) (hb1 : b ≤ 1) (hc1 : c ≤ 1) : a * b * c ≤ t := by
  have h1 : b * c ≤ 1 := by
    have h := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - b) (by linarith : (0:ℝ) ≤ 1 - c)
    nlinarith [h]
  calc a * b * c = a * (b * c) := mul_assoc a b c
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left h1 ha
    _ = a := by ring
    _ ≤ t := hat

/-- Packing: a nonnegative triple product whose middle factor is at
most `t ≥ 0` and whose outer factors are at most one is at most `t`. -/
theorem pack3_mid {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha1 : a ≤ 1) (hbt : b ≤ t) (hc1 : c ≤ 1) (ht : 0 ≤ t) : a * b * c ≤ t := by
  have h1 := mul_le_mul_of_triple ha hb hc (by norm_num : (0:ℝ) ≤ 1) ht
    (by norm_num : (0:ℝ) ≤ 1) ha1 hbt hc1
  simpa using h1

/-- Packing: a nonnegative triple product of factors at most one is at
most one. -/
theorem pack3_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) : a * b * c ≤ 1 :=
  pack3_last ha hb hc ha1 hb1 (by norm_num : (0:ℝ) ≤ 1) hc1

set_option maxHeartbeats 3200000 in
/-- Triple-product submultiplicativity for the L2 operator norm. -/
theorem opNorm_mul_mul_le (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := by
  have h1 := Matrix.l2_opNorm_mul (A * B) C
  have h2 := Matrix.l2_opNorm_mul A B
  calc ‖A * B * C‖ ≤ ‖A * B‖ * ‖C‖ := h1
    _ ≤ ‖A‖ * ‖B‖ * ‖C‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg C)

/-- An isometry (in particular a unitary: `Wᴴ * W = 1`) has L2 operator
norm at most one, via the C*-identity. -/
theorem isometry_opNorm_le_one {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : Wᴴ * W = 1) : ‖W‖ ≤ 1 := by
  have hn : 0 ≤ ‖W‖ := norm_nonneg W
  have key : (1:ℝ) = ‖W‖ * ‖W‖ := by
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self W
    rw [hW] at h2
    rw [norm_one] at h2
    exact h2
  nlinarith [sq_nonneg (‖W‖ - 1)]

/-- Draft (24), Gaussian core, module form: a convex combination of
unitary conjugations is a contraction for the L2 operator norm.  The
draft derives this from "a Gaussian multiplier is unital completely
positive, hence an operator-norm contraction"; the module form uses the
Bochner representation of the Gaussian filter as an average (here: a
finite convex combination) of unitary conjugations, where the
contraction is unitary invariance plus the triangle inequality plus
convexity. -/
theorem gaussianMix_norm_le {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ r, 0 ≤ c r)
    (hcs : ∑ r, c r = 1) (W : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ r, (W r)ᴴ * W r = 1) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖∑ r, ((c r : ℝ) : ℂ) • (W r * M * (W r)ᴴ)‖ ≤ ‖M‖ := by
  have hstep : ∀ r, ‖((c r : ℝ) : ℂ) • (W r * M * (W r)ᴴ)‖ ≤ c r * ‖M‖ := by
    intro r
    have hnormW : ‖W r‖ ≤ 1 := isometry_opNorm_le_one (hW r)
    have hnormWc : ‖(W r)ᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact hnormW
    have hmid := opNorm_mul_mul_le (W r) M ((W r)ᴴ)
    have hpack : ‖W r‖ * ‖M‖ * ‖(W r)ᴴ‖ ≤ ‖M‖ :=
      pack3_mid (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        hnormW (le_refl _) hnormWc (norm_nonneg _)
    calc ‖((c r : ℝ) : ℂ) • (W r * M * (W r)ᴴ)‖ = ‖((c r : ℝ) : ℂ)‖ * ‖W r * M * (W r)ᴴ‖ :=
          norm_smul _ _
      _ = c r * ‖W r * M * (W r)ᴴ‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc r)]
      _ ≤ c r * ‖M‖ := by
          refine le_trans (mul_le_mul_of_nonneg_left hmid (hc r)) ?_
          exact mul_le_mul_of_nonneg_left hpack (hc r)
  calc ‖∑ r, ((c r : ℝ) : ℂ) • (W r * M * (W r)ᴴ)‖
      ≤ ∑ r, ‖((c r : ℝ) : ℂ) • (W r * M * (W r)ᴴ)‖ := norm_sum_le _ _
    _ ≤ ∑ r, c r * ‖M‖ := Finset.sum_le_sum fun r _ => hstep r
    _ = ‖M‖ := by
        have hcomm : ∑ r, c r * ‖M‖ = ∑ r, ‖M‖ * c r :=
          Finset.sum_congr rfl fun r _ => mul_comm _ _
        rw [hcomm, ← Finset.mul_sum, hcs, mul_one]

/-- The convex-combination difference identity: applying the mix to `X`
and to `Y` and subtracting equals the mix applied to `X − Y`. -/
theorem gaussianMix_sub {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (W : ι → Matrix (Fin 2) (Fin 2) ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ r, ((c r : ℝ) : ℂ) • (W r * X * (W r)ᴴ)) - (∑ r, ((c r : ℝ) : ℂ) • (W r * Y * (W r)ᴴ))
      = ∑ r, ((c r : ℝ) : ℂ) • (W r * (X - Y) * (W r)ᴴ) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]

/-- Draft (24), Gaussian core, Lipschitz form: the convex-combination
conjugation is 1-Lipschitz for the L2 operator norm. -/
theorem gaussianMix_lipschitz {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ r, 0 ≤ c r)
    (hcs : ∑ r, c r = 1) (W : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ r, (W r)ᴴ * W r = 1) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖(∑ r, ((c r : ℝ) : ℂ) • (W r * X * (W r)ᴴ)) - (∑ r, ((c r : ℝ) : ℂ) • (W r * Y * (W r)ᴴ))‖
      ≤ ‖X - Y‖ := by
  rw [gaussianMix_sub]
  exact gaussianMix_norm_le c hc hcs W hW (X - Y)

/-- Draft (24) source map, module form: `Q_a(U) = U · Φ(U† P_a U) · U†`
on 2×2 complex matrices, with the filter `φ` kept abstract (contractive
and 1-Lipschitz in the L2 operator norm). -/
def qSource (φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (U P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U * φ (Uᴴ * P * U) * Uᴴ

/-- Draft (24), first bound: a contractive filter inside contractions
with a norm-one source word gives a source image of operator norm at
most one (the draft's `‖Q_a‖ ≤ 1` for the Gaussian multiplier). -/
theorem qSource_norm_le {φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖)
    (U P : Matrix (Fin 2) (Fin 2) ℂ) (hU : ‖U‖ ≤ 1) (hUc : ‖Uᴴ‖ ≤ 1)
    (hP : ‖P‖ ≤ 1) :
    ‖qSource φ U P‖ ≤ 1 := by
  have hpack : ‖Uᴴ * P * U‖ ≤ 1 :=
    le_trans (opNorm_mul_mul_le Uᴴ P U)
      (pack3_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hUc hP hU)
  have h3 : ‖φ (Uᴴ * P * U)‖ ≤ 1 := le_trans (hφ _) hpack
  refine le_trans (opNorm_mul_mul_le U (φ (Uᴴ * P * U)) Uᴴ) ?_
  refine le_trans (pack3_one (norm_nonneg U) (norm_nonneg _) (norm_nonneg _)
    hU h3 hUc) ?_
  norm_num

/-- Draft (24), second bound: for a contractive 1-Lipschitz filter
inside contractions, the source map moves by at most `4d` under a
perturbation `‖U − U₀‖ ≤ d` (three telescoping terms: `d + 2d + d`; the
non-Gaussian Schur bound `‖Φ‖ ≤ 2` of (23) gives `8d` instead). -/
theorem qSource_sub_le {φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖) (hφ2 : ∀ X Y, ‖φ X - φ Y‖ ≤ ‖X - Y‖)
    (U U₀ P : Matrix (Fin 2) (Fin 2) ℂ) (hU : ‖U‖ ≤ 1) (hUc : ‖Uᴴ‖ ≤ 1)
    (hU₀ : ‖U₀‖ ≤ 1) (hU₀c : ‖U₀ᴴ‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (d : ℝ) (hd : ‖U - U₀‖ ≤ d) (hdn : 0 ≤ d) :
    ‖qSource φ U P - qSource φ U₀ P‖ ≤ 4 * d := by
  have hdec : qSource φ U P - qSource φ U₀ P
      = U * φ (Uᴴ * P * U) * (Uᴴ - U₀ᴴ)
        + U * (φ (Uᴴ * P * U) - φ (U₀ᴴ * P * U₀)) * U₀ᴴ
        + (U - U₀) * φ (U₀ᴴ * P * U₀) * U₀ᴴ := by
    unfold qSource
    noncomm_ring
  have hct : ‖Uᴴ - U₀ᴴ‖ ≤ d := by
    rw [← Matrix.conjTranspose_sub U U₀, Matrix.l2_opNorm_conjTranspose]
    exact hd
  have hpackX : ‖Uᴴ * P * U‖ ≤ 1 :=
    le_trans (opNorm_mul_mul_le Uᴴ P U)
      (pack3_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hUc hP hU)
  have hpackY : ‖U₀ᴴ * P * U₀‖ ≤ 1 :=
    le_trans (opNorm_mul_mul_le U₀ᴴ P U₀)
      (pack3_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hU₀c hP hU₀)
  -- term 1: the right factor `Uᴴ − U₀ᴴ`
  have ht1 : ‖U * φ (Uᴴ * P * U) * (Uᴴ - U₀ᴴ)‖ ≤ d := by
    refine le_trans (opNorm_mul_mul_le U (φ (Uᴴ * P * U)) (Uᴴ - U₀ᴴ)) ?_
    exact pack3_last (norm_nonneg U) (norm_nonneg _) (norm_nonneg _)
      hU (le_trans (hφ _) hpackX) hdn hct
  -- term 2: the filter difference, via `X − Y = (Uᴴ−U₀ᴴ)PU + U₀ᴴP(U−U₀)`
  have hdec2 : Uᴴ * P * U - U₀ᴴ * P * U₀
      = (Uᴴ - U₀ᴴ) * P * U + U₀ᴴ * P * (U - U₀) := by
    noncomm_ring
  have hpart1 : ‖(Uᴴ - U₀ᴴ) * P * U‖ ≤ d := by
    refine le_trans (opNorm_mul_mul_le (Uᴴ - U₀ᴴ) P U) ?_
    exact pack3_first (norm_nonneg _) (norm_nonneg P) (norm_nonneg U)
      hct hP hU
  have hpart2 : ‖U₀ᴴ * P * (U - U₀)‖ ≤ d := by
    refine le_trans (opNorm_mul_mul_le U₀ᴴ P (U - U₀)) ?_
    exact pack3_last (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hU₀c hP hdn hd
  have hinner : ‖φ (Uᴴ * P * U) - φ (U₀ᴴ * P * U₀)‖ ≤ 2 * d := by
    refine le_trans (hφ2 _ _) ?_
    rw [hdec2]
    have hsum := norm_add_le ((Uᴴ - U₀ᴴ) * P * U) (U₀ᴴ * P * (U - U₀))
    exact le_trans hsum (by linarith)
  have ht2 : ‖U * (φ (Uᴴ * P * U) - φ (U₀ᴴ * P * U₀)) * U₀ᴴ‖ ≤ 2 * d := by
    refine le_trans (opNorm_mul_mul_le U
      (φ (Uᴴ * P * U) - φ (U₀ᴴ * P * U₀)) U₀ᴴ) ?_
    exact pack3_mid (norm_nonneg U) (norm_nonneg _) (norm_nonneg _)
      hU hinner hU₀c (by linarith)
  -- term 3: the left factor `U − U₀`
  have ht3 : ‖(U - U₀) * φ (U₀ᴴ * P * U₀) * U₀ᴴ‖ ≤ d := by
    refine le_trans (opNorm_mul_mul_le (U - U₀) (φ (U₀ᴴ * P * U₀)) U₀ᴴ) ?_
    exact pack3_first (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hd (le_trans (hφ _) hpackY) hU₀c
  -- triangle assembly
  have h12 : ‖U * φ (Uᴴ * P * U) * (Uᴴ - U₀ᴴ)
      + U * (φ (Uᴴ * P * U) - φ (U₀ᴴ * P * U₀)) * U₀ᴴ‖ ≤ d + 2 * d := by
    refine le_trans (norm_add_le _ _) ?_
    linarith
  rw [hdec]
  refine le_trans (norm_add_le
    (U * φ (Uᴴ * P * U) * (Uᴴ - U₀ᴴ)
      + U * (φ (Uᴴ * P * U) - φ (U₀ᴴ * P * U₀)) * U₀ᴴ)
    ((U - U₀) * φ (U₀ᴴ * P * U₀) * U₀ᴴ)) ?_
  linarith

/-- Draft (24) threshold arithmetic: with `B₀ = 24/m³` and the Gaussian
patch radius `d ≤ m³/384`, the improved Neumann precondition
`8·B₀·d ≤ 1/2` holds (the draft's `δ = m³/384` for Gaussian filters). -/
theorem gaussian_threshold_le (m d : ℝ) (hm : 0 < m) (_hd : 0 ≤ d)
    (hdm : d ≤ m ^ 3 / 384) :
    8 * (24 / m ^ 3) * d ≤ 1 / 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left hdm (by positivity)) ?_
  have hm3 : (0:ℝ) < m ^ 3 := pow_pos hm 3
  have hcancel : 8 * (24 / m ^ 3) * (m ^ 3 / 384) = 1 / 2 := by
    field_simp
    norm_num
  rw [hcancel]


/-- Draft (24) Neumann composition, module form: an error matrix whose
column-ℓ¹ mass obeys the Gaussian budget `≤ 8·B₀·d` at the Gaussian
patch radius `d ≤ m³/384` meets the Neumann precondition of
`neumann_ref_budget`, recovering the mass bound `2B₀ = 48/m³`. -/
theorem gaussian_neumann_budget (E M : Matrix (Fin 2) (Fin 2) ℂ) (m d : ℝ)
    (hm : 0 < m) (hd : 0 ≤ d) (hdm : d ≤ m ^ 3 / 384)
    (hE : ∀ k, ∑ i, ‖E i k‖ ≤ 8 * (24 / m ^ 3) * d)
    (hM : wordMass M ≤ 24 / m ^ 3) :
    wordMass ((1 - E)⁻¹ * M) ≤ 48 / m ^ 3 := by
  have hhalf : ∀ k, ∑ i, ‖E i k‖ ≤ 1 / 2 :=
    fun k => le_trans (hE k) (gaussian_threshold_le m d hm hd hdm)
  exact neumann_ref_budget E M m hhalf hM

end GaussianLayer

#print axioms sec_sym_decompose
#print axioms sec_sym_subtract
#print axioms sec_sym_decompose_complex
#print axioms sec_sym_subtract_complex
#print axioms wProd_eq
#print axioms weven_00_00
#print axioms wodd_00_00
#print axioms weven_01_01
#print axioms wodd_01_01
#print axioms traceS_W0000_even
#print axioms traceS_W0000_odd
#print axioms traceS_W0101_even
#print axioms traceS_W0101_odd
#print axioms traceK_W0000_even
#print axioms traceK_W0000_odd
#print axioms traceK_W0101_even
#print axioms traceK_W0101_odd
#print axioms traceW_W0000_even
#print axioms traceW_W0000_odd
#print axioms traceW_W0101_even
#print axioms traceW_W0101_odd
#print axioms trace_coeff_matrix
#print axioms weven_00_01
#print axioms wodd_00_01
#print axioms weven_01_10
#print axioms wodd_01_10
#print axioms traceS_W0001_even
#print axioms traceS_W0001_odd
#print axioms traceS_W0110_even
#print axioms traceS_W0110_odd
#print axioms traceK_W0001_even
#print axioms traceK_W0001_odd
#print axioms traceK_W0110_even
#print axioms traceK_W0110_odd
#print axioms traceW_W0001_even
#print axioms traceW_W0001_odd
#print axioms traceW_W0110_even
#print axioms traceW_W0110_odd
#print axioms ofReal_div_two_mul
#print axioms fromBlocks_smul_split
#print axioms symSubEven_eq
#print axioms symSub_00_00_decompose
#print axioms symSub_01_01_decompose
#print axioms pair_inversion_even
#print axioms pair_inversion_odd
#print axioms sym_inversion_scalar_even
#print axioms sym_inversion_scalar_odd
#print axioms sym_inversion_even
#print axioms sym_inversion_odd
#print axioms secScale_ge
#print axioms tab_type1_bounds
#print axioms tabA_bounds
#print axioms tabB_bounds
#print axioms tabC_bounds
#print axioms tabD_bounds
#print axioms wordMass_eq
#print axioms wordMass_nonneg
#print axioms wordMass_smul
#print axioms wordMass_add
#print axioms wordMass_transpose
#print axioms wordMass_one
#print axioms abs_trace_le_wordMass
#print axioms abs_trace_mul_le
#print axioms ratio_prod_abs_le
#print axioms neg_ratio_prod_abs_le
#print axioms prod_abs_le
#print axioms graphLower_unit_abs_le
#print axioms unitE_mul_apply
#print axioms mul_unitE_apply
#print axioms wordMass_unitE_mul
#print axioms wordMass_mul_unitE
#print axioms weven_abs_le
#print axioms wodd_abs_le
#print axioms weven_wordMass_le
#print axioms wodd_wordMass_le
#print axioms wordMass_secK_le
#print axioms secScale_nonneg
#print axioms subCost_nonneg
#print axioms symSubCost_nonneg
#print axioms symSub_sym_mass
#print axioms symSub_identity_mass
#print axioms symSub_secK_mass
#print axioms symSub_cost_bound
#print axioms sym_det_floor_even
#print axioms sym_det_floor_odd
#print axioms sym_inversion_coeff_mass_even
#print axioms sym_inversion_coeff_mass_odd
#print axioms sym_direction_budget_even
#print axioms sym_direction_budget_odd
#print axioms sym_inversion_even_scaled
#print axioms sym_inversion_odd_scaled
#print axioms rot2_zero
#print axioms rot2_add
#print axioms rot2_transpose_mul_self
#print axioms rot2_sub_transpose_mul_self
#print axioms rot2_sub_opNorm
#print axioms abs_cos_ge_sqrt_two_div_two
#print axioms two_abs_sin_half_le_abs_sin_two_mul
#print axioms abs_sin_two_mul_eq_of_half_pi_mul
#print axioms rot2_near_product_opNorm_le
#print axioms abs_ratio_sub_le
#print axioms secScale_le_one
#print axioms tab_type1_perturb
#print axioms tabA_perturb
#print axioms tabB_perturb
#print axioms tabC_perturb
#print axioms tabD_perturb
#print axioms tab_type1_sector_perturb
#print axioms tab_AD_BC_ge
#print axioms tab_AD_BC_perturb
#print axioms sym_inversion_coeff_perturb_even
#print axioms exists_half_pi_mul_near
#print axioms rot2_near_product_select
#print axioms rot2_transpose_mul_secJup_mul_rot2
#print axioms rot2_double_angle_normalized
#print axioms sin_two_mul_half_pi_mul
#print axioms cos_two_mul_half_pi_mul
#print axioms ref_sector_secScale
#print axioms ref_sector_secJup
#print axioms ref_sector_cost_bound
#print axioms weven_00_11
#print axioms wodd_00_11
#print axioms weven_11_00
#print axioms wodd_11_00
#print axioms traceS_W0011_even
#print axioms traceS_W0011_odd
#print axioms traceS_W1100_even
#print axioms traceS_W1100_odd
#print axioms traceK_W0011_even
#print axioms traceK_W0011_odd
#print axioms traceK_W1100_even
#print axioms traceK_W1100_odd
#print axioms traceW_W0011_even
#print axioms traceW_W0011_odd
#print axioms traceW_W1100_even
#print axioms traceW_W1100_odd
#print axioms neumann_inv_colMass_le
#print axioms wordMass_mul_colMass_le
#print axioms neumann_ref_budget
#print axioms sym_inversion_coeff_sector_perturb_even
#print axioms rot2_angle_to_coeff_perturb_even
#print axioms weven_01_11
#print axioms wodd_01_11
#print axioms traceS_W0111_even
#print axioms traceS_W0111_odd
#print axioms traceK_W0111_even
#print axioms traceK_W0111_odd
#print axioms traceW_W0111_even
#print axioms traceW_W0111_odd
#print axioms weven_10_00
#print axioms wodd_10_00
#print axioms traceS_W1000_even
#print axioms traceS_W1000_odd
#print axioms traceK_W1000_even
#print axioms traceK_W1000_odd
#print axioms traceW_W1000_even
#print axioms traceW_W1000_odd
#print axioms weven_10_01
#print axioms wodd_10_01
#print axioms traceS_W1001_even
#print axioms traceS_W1001_odd
#print axioms traceK_W1001_even
#print axioms traceK_W1001_odd
#print axioms traceW_W1001_even
#print axioms traceW_W1001_odd
#print axioms weven_10_10
#print axioms wodd_10_10
#print axioms traceS_W1010_even
#print axioms traceS_W1010_odd
#print axioms traceK_W1010_even
#print axioms traceK_W1010_odd
#print axioms traceW_W1010_even
#print axioms traceW_W1010_odd
#print axioms weven_10_11
#print axioms wodd_10_11
#print axioms traceS_W1011_even
#print axioms traceS_W1011_odd
#print axioms traceK_W1011_even
#print axioms traceK_W1011_odd
#print axioms traceW_W1011_even
#print axioms traceW_W1011_odd
#print axioms weven_11_01
#print axioms wodd_11_01
#print axioms traceS_W1101_even
#print axioms traceS_W1101_odd
#print axioms traceK_W1101_even
#print axioms traceK_W1101_odd
#print axioms traceW_W1101_even
#print axioms traceW_W1101_odd
#print axioms weven_11_10
#print axioms wodd_11_10
#print axioms traceS_W1110_even
#print axioms traceS_W1110_odd
#print axioms traceK_W1110_even
#print axioms traceK_W1110_odd
#print axioms traceW_W1110_even
#print axioms traceW_W1110_odd
#print axioms weven_11_11
#print axioms wodd_11_11
#print axioms traceS_W1111_even
#print axioms traceS_W1111_odd
#print axioms traceK_W1111_even
#print axioms traceK_W1111_odd
#print axioms traceW_W1111_even
#print axioms traceW_W1111_odd
#print axioms weven_00_10
#print axioms wodd_00_10
#print axioms traceS_W0010_even
#print axioms traceS_W0010_odd
#print axioms traceK_W0010_even
#print axioms traceK_W0010_odd
#print axioms traceW_W0010_even
#print axioms traceW_W0010_odd
#print axioms weven_01_00
#print axioms wodd_01_00
#print axioms traceS_W0100_even
#print axioms traceS_W0100_odd
#print axioms traceK_W0100_even
#print axioms traceK_W0100_odd
#print axioms opNorm_le_sqrt_entry_sq
#print axioms opNorm_le_wordMass
#print axioms weven_opNorm_le
#print axioms wodd_opNorm_le
#print axioms neumann_ref_budget_opNorm
#print axioms mul_le_mul_of_triple
#print axioms pack3_last
#print axioms pack3_first
#print axioms pack3_mid
#print axioms pack3_one
#print axioms opNorm_mul_mul_le
#print axioms isometry_opNorm_le_one
#print axioms gaussianMix_norm_le
#print axioms gaussianMix_sub
#print axioms gaussianMix_lipschitz
#print axioms qSource_norm_le
#print axioms qSource_sub_le
#print axioms gaussian_threshold_le
#print axioms gaussian_neumann_budget
#print axioms traceW_W0100_even
#print axioms traceW_W0100_odd

end

end QuantumAlgorithmResearch.GibbsParentHamiltonian.ParityCellWordTwo
