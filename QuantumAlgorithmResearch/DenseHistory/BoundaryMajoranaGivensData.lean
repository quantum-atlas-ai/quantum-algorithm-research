import QuantumAlgorithmResearch.DenseHistory.TaylorControlledNode
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

/-!
Finite signed half-packet data for one adjacent-Majorana elimination.
The constructor reads the actual public halfPacket and two Boolean signs.
It swaps the rational coordinates for a negative full cosine, then negates
the half-sine for a negative full sine. No semantic matrix, real root,
angle, or caller approximation certificate enters that constructor.

The comparison concerns the SQUARE of the actual finite rotation. Swapping
half coordinates changes that square to minus its adjoint; negating the
half-sine adjoints the square. The same operations act on the reference
plane rotation and preserve the operator distance. Thus the established
nodeRotation_error transfers without a square-root Holder argument or a
claim that this finite half packet is an exact ideal square root.
No CAR, tail-mass schedule, full measurement word, or AE is constructed.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGivensData

open Matrix TaylorTreeRotation TaylorControlledNode
open scoped Classical Matrix.Norms.L2Operator

def swapData (z : GaussianRat) : GaussianRat := (z.2,z.1)

def signedData (z : GaussianRat) (negCos negSin : Bool) : GaussianRat :=
  let z' := if negCos then swapData z else z
  if negSin then rotationDataAdjoint z' else z'

/-- Actual finite natural-number packet, followed only by rational swaps/signs. -/
def signedHalfData (A D b : ℕ) (negCos negSin : Bool) : GaussianRat :=
  signedData (halfPacket A D b).data negCos negSin

theorem signedData_circle (z : GaussianRat) (negCos negSin : Bool)
    (hz : z.1^2+z.2^2=1) :
    (signedData z negCos negSin).1^2+(signedData z negCos negSin).2^2=1 := by
  rcases z with ⟨c,s⟩
  cases negCos <;> cases negSin <;>
    simpa [signedData,swapData,rotationDataAdjoint,add_comm] using hz

theorem halfData_circle (A D b : ℕ) :
    (halfPacket A D b).data.1^2+(halfPacket A D b).data.2^2=1 := by
  dsimp only [halfPacket]
  exact packet_norm _ _ _

/-- Total in A,D,b; even D=0 requires no supplied unit-circle law. -/
theorem signedHalfData_circle (A D b : ℕ) (negCos negSin : Bool) :
    (signedHalfData A D b negCos negSin).1^2+
      (signedHalfData A D b negCos negSin).2^2=1 :=
  signedData_circle _ negCos negSin (halfData_circle A D b)

theorem signedHalfData_unitary (A D b : ℕ) (negCos negSin : Bool) :
    realRotation (signedHalfData A D b negCos negSin) ∈ Matrix.unitaryGroup Bool ℂ :=
  realRotation_unitary _ (signedHalfData_circle A D b negCos negSin)

theorem halfPacket_den_pos (A D b : ℕ) : 0<(halfPacket A D b).den := by
  dsimp only [halfPacket]
  exact packet_den_pos _ _ _

/-- The final raw packet, before rational reduction or signs, has linear
binary width. The bound is total since the secondary mass is always in [0,1]. -/
theorem halfPacket_raw_width (A D b : ℕ) :
    (halfPacket A D b).cNum.size≤2*b+7 ∧
    (halfPacket A D b).sNum.size≤2*b+7 ∧
    (halfPacket A D b).den.size≤2*b+7 := by
  let p := packet A D (b+1)
  have hc : p.cNum≤p.den := packet_cNum_le_den A D (b+1)
  have hAD : p.den+p.cNum≤2*p.den := by omega
  have hw := packet_raw_width (p.den+p.cNum) (2*p.den) (b+2) hAD
  simpa only [halfPacket,show 2*(b+2)+3=2*b+7 by omega] using hw

/-- Exact full-square transformation; no circle premise is required. -/
theorem swap_square (z : GaussianRat) :
    realRotation (swapData z)*realRotation (swapData z)=
      -(realRotation z*realRotation z)ᴴ := by
  ext i j
  cases i <;> cases j <;>
    simp [swapData,realRotation,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem adjointData_square (z : GaussianRat) :
    realRotation (rotationDataAdjoint z)*realRotation (rotationDataAdjoint z)=
      (realRotation z*realRotation z)ᴴ := by
  simp only [realRotation_dataAdjoint,Matrix.conjTranspose_mul]

/-- Proof-side matrix transform only. Its four cases are M, M†, -M†, -M. -/
noncomputable def signMatrix (negCos negSin : Bool) (M : Matrix Bool Bool ℂ) :
    Matrix Bool Bool ℂ :=
  let M' := if negCos then -Mᴴ else M
  if negSin then M'ᴴ else M'

theorem signedData_square (z : GaussianRat) (negCos negSin : Bool) :
    realRotation (signedData z negCos negSin)*realRotation (signedData z negCos negSin)=
      signMatrix negCos negSin (realRotation z*realRotation z) := by
  cases negCos with
  | false =>
    cases negSin with
    | false => rfl
    | true => exact adjointData_square z
  | true =>
    cases negSin with
    | false => exact swap_square z
    | true =>
      change realRotation (rotationDataAdjoint (swapData z))*
          realRotation (rotationDataAdjoint (swapData z))=
        (-(realRotation z*realRotation z)ᴴ)ᴴ
      rw [adjointData_square,swap_square]

theorem signedHalfData_square (A D b : ℕ) (negCos negSin : Bool) :
    realRotation (signedHalfData A D b negCos negSin)*realRotation (signedHalfData A D b negCos negSin)=
      signMatrix negCos negSin (nodeRotation A D b) :=
  signedData_square _ negCos negSin

/-- Distance is exactly unchanged; this is L2 operator norm, with no dimension factor. -/
theorem signMatrix_distance (negCos negSin : Bool) (M N : Matrix Bool Bool ℂ) :
    ‖signMatrix negCos negSin M-signMatrix negCos negSin N‖=‖M-N‖ := by
  cases negCos with
  | false =>
    cases negSin with
    | false => rfl
    | true =>
      change ‖Mᴴ-Nᴴ‖=‖M-N‖
      rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  | true =>
    cases negSin with
    | false =>
      change ‖-Mᴴ- -Nᴴ‖=‖M-N‖
      rw [neg_sub_neg,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose,norm_sub_rev]
    | true =>
      change ‖(-Mᴴ)ᴴ-(-Nᴴ)ᴴ‖=‖M-N‖
      rw [Matrix.conjTranspose_neg,Matrix.conjTranspose_neg,
        Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,neg_sub_neg,norm_sub_rev]

noncomputable def signReal (neg : Bool) : ℝ := if neg then -1 else 1

/-- The exact reference transformation uses the same full cosine/sine signs. -/
theorem signed_plane (a b : ℝ) (negCos negSin : Bool) :
    planeRotation (signReal negCos*a) (signReal negSin*b)=
      signMatrix negCos negSin (planeRotation a b) := by
  cases negCos <;> cases negSin <;> ext i j <;> cases i <;> cases j <;>
    simp [signReal,signMatrix,planeRotation,Matrix.conjTranspose_apply]

/-- Actual finite data to the signed full reference rotation. Only the
ordinary probability-domain conditions of nodeRotation_error are required. -/
theorem signedHalfData_square_error (A D b : ℕ) (negCos negSin : Bool)
    (hD : 0<D) (hAD : A≤D) :
    ‖realRotation (signedHalfData A D b negCos negSin)*
        realRotation (signedHalfData A D b negCos negSin)-
      planeRotation (signReal negCos*Real.sqrt ((A : ℝ)/D))
        (signReal negSin*Real.sqrt (1-(A : ℝ)/D))‖≤4/(2 : ℝ)^b := by
  rw [signedHalfData_square,signed_plane]
  change ‖signMatrix negCos negSin (nodeRotation A D b)-
      signMatrix negCos negSin (idealRotation A D)‖≤_
  rw [signMatrix_distance]
  exact nodeRotation_error A D b hD hAD

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaGivensData
