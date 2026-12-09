import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeBernstein
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePopulation
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables


set_option backward.isDefEq.respectTransparency false

/-!
# Literal source data for the canonical zero-gain boundary

The two population columns are the original ordered edges 01 and 12.
The other thirteen columns use the diagonal spectral filter and the existing
nonorthogonal fast basis. All 96 by 15 complex entries are checked below.
-/

open Matrix
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoefficientIncidenceData
open QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelWordDual

open ThreeLevelFullCubeBernstein

set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def diagonalReal : Fin 6 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![0, 0, 0, 0;
    0, 0, 0, 4/9;
    0, 0, 0, (-2/9);
    0, 4/9, (-2/9), 0],
    !![0, 0, 0, 0;
    0, (-28/81), (-20/81), 0;
    0, (-20/81), 32/81, 0;
    0, 0, 0, (-4/81)],
    !![1, 0, 0, 0;
    0, 49/81, (-28/81), 0;
    0, (-28/81), (-65/81), 0;
    0, 0, 0, (-65/81)],
    !![0, 0, 0, 0;
    0, 0, 0, (-2/9);
    0, 0, 0, 1/9;
    0, (-2/9), 1/9, 0],
    !![0, 0, 0, 0;
    0, 16/81, 14/81, 0;
    0, 14/81, (-8/81), 0;
    0, 0, 0, (-8/81)],
    !![1, 0, 0, 0;
    0, (-65/81), (-4/81), 0;
    0, (-4/81), 1/81, 0;
    0, 0, 0, (-17/81)]]

def diagonalImag : Fin 6 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![0, 0, 0, 0;
    0, 0, (-4/9), 0;
    0, 4/9, 0, 0;
    0, 0, 0, 0],
    !![0, 0, 0, 0;
    0, 0, 0, (-52/81);
    0, 0, 0, (-14/81);
    0, 52/81, 14/81, 0],
    !![0, 0, 0, 0;
    0, 0, 0, 28/81;
    0, 0, 0, (-16/81);
    0, (-28/81), 16/81, 0],
    !![0, 0, 0, 0;
    0, 0, 2/9, 0;
    0, (-2/9), 0, 0;
    0, 0, 0, 0],
    !![0, 0, 0, 0;
    0, 0, 0, (-14/81);
    0, 0, 0, (-73/81);
    0, 14/81, 73/81, 0],
    !![0, 0, 0, 0;
    0, 0, 0, (-32/81);
    0, 0, 0, 8/81;
    0, 32/81, (-8/81), 0]]

def zeroSourceReal : Matrix (Fin 96) (Fin 15) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2/9, 2/9, 0, 0, (-4/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-5/9), 4/9, 0, 0, 2/9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-4/9), 2/9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-2/9), (-2/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4/9, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-4/9), 0, 0, 0, 0, 0, 4/9;
    0, 0, 0, 0, 0, 0, 0, 0, 2/9, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-4/9), 2/9, 0, 0, 0, 0, 0, 0, 0;
    5/9, (-4/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2/9), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-4/9), 0, (-2/9);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2/9, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-4/9), 2/9, 0, 0, 0;
    0, 0, 0, 0, 0, 4/9, 0, 0, 0, (-2/9), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 4/9, 0, 0, 0, (-2/9), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 4/9, 0, 0, 0, (-2/9), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 4/9, 0, 0, 0, (-2/9), 0, (-4/9);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 28/81, 20/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 20/81, (-32/81), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-4/9), (-4/9), 0, 0, 4/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, (-28/81), 0, 0, 0, (-20/81), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 20/81, 0, 0, (-20/81), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 20/81, (-20/27), 0, 0, 0, (-20/81), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-8/27), 0, 0, 0, (-20/81), 0, 0;
    0, 0, 0, 0, 0, (-20/81), 0, 0, 0, 32/81, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-20/81), 0, 0, 0, 20/27, 20/81, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, (-20/81), 0, 0, 20/81, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-20/81), 0, 0, 0, 4/9, 0, 0;
    4/9, 4/9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-4/81), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8/27;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20/81;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 32/81, 28/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 28/81, 146/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 146/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, (-32/81), 0, 0, 0, (-28/81), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 28/81, 0, 0, (-28/81), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 28/81, 38/27, 0, 0, 0, (-28/81), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 38/27, 0, 0, 0, (-28/81), 0, 0;
    0, 0, 0, 0, 0, (-28/81), 0, 0, 0, (-146/81), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-28/81), 0, 0, 0, (-38/27), 28/81, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, (-28/81), 0, 0, 28/81, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-28/81), 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-146/81), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-38/27);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28/81;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-8/9), 1/9, 0, 0, 2/9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2/9, 2/9, 0, 0, (-1/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 2/9, (-1/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    8/9, (-1/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2/9), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2/9, 0, 0, 0, 0, 0, (-2/9);
    0, 0, 0, 0, 0, 0, 0, 0, (-1/9), 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 2/9, (-1/9), 0, 0, 0, 0, 0, 0, 0;
    (-2/9), (-2/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/9, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2/9, 0, 1/9;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1/9), 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2/9, (-1/9), 0, 0, 0;
    0, 0, 0, 0, 0, (-2/9), 0, 0, 0, 1/9, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-2/9), 0, 0, 0, 1/9, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, (-2/9), 0, 0, 0, 1/9, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-2/9), 0, 0, 0, 1/9, 0, 2/9;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-16/81), (-14/81), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-14/81), 8/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-2/9), (-2/9), 0, 0, 8/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 16/81, 0, 0, 0, 14/81, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, (-14/81), 0, 0, 14/81, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-14/81), 8/27, 0, 0, 0, 14/81, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 8/27, 0, 0, 0, 14/81, 0, 0;
    0, 0, 0, 0, 0, 14/81, 0, 0, 0, (-8/81), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 14/81, 0, 0, 0, (-8/27), (-14/81), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 14/81, 0, 0, (-14/81), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 14/81, 0, 0, 0, 0, 0, 0;
    2/9, 2/9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-8/81), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-8/27);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-14/81);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 146/81, 4/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 4/81, 80/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 98/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, (-146/81), 0, 0, 0, (-4/81), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 4/81, 0, 0, (-4/81), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 4/81, (-22/27), 0, 0, 0, (-4/81), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-16/27), 0, 0, 0, (-4/81), 0, 0;
    0, 0, 0, 0, 0, (-4/81), 0, 0, 0, (-80/81), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-4/81), 0, 0, 0, 22/27, 4/81, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, (-4/81), 0, 0, 4/81, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-4/81), 0, 0, 0, 2/9, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-98/81), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16/27;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4/81;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def zeroSourceImag : Matrix (Fin 96) (Fin 15) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, (-4/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 4/9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-4/9), (-4/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, (-4/9), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, (-4/9), 0, 0, (-4/9), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 4/9, 0, 0, 0, 0, (-4/9), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-4/9), 0, 0;
    0, 0, 0, 0, 0, 4/9, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 4/9, 0, 0, 0, 0, (-4/9), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 4/9, 0, 0, 4/9, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 4/9, 0, 0, 0, 0, 0, 0;
    (-4/9), (-4/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4/9;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-2/9), (-2/9), 0, 0, (-52/81), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    5/9, (-4/9), 0, 0, (-14/81), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 52/81, 14/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-2/9), (-2/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-52/81), 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-52/81), 0, 0, 0, 0, 0, (-52/81);
    0, 0, 0, 0, 0, 0, 0, 0, (-14/81), 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 52/81, 14/81, 0, 0, 0, 0, 0, 0, 0;
    5/9, (-4/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-14/81), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-52/81), 0, (-14/81);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-14/81), 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52/81, 14/81, 0, 0, 0;
    0, 0, 0, 0, 0, 52/81, 0, 0, 0, 14/81, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 52/81, 0, 0, 0, 14/81, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 52/81, 0, 0, 0, 14/81, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 52/81, 0, 0, 0, 14/81, 0, 52/81;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 28/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, (-16/81), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-28/81), 16/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28/81, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 28/81, 0, 0, 0, 0, 0, 28/81;
    0, 0, 0, 0, 0, 0, 0, 0, (-16/81), 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-28/81), 16/81, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-16/81), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28/81, 0, (-16/81);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-16/81), 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-28/81), 16/81, 0, 0, 0;
    0, 0, 0, 0, 0, (-28/81), 0, 0, 0, 16/81, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-28/81), 0, 0, 0, 16/81, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, (-28/81), 0, 0, 0, 16/81, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-28/81), 0, 0, 0, 16/81, 0, (-28/81);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 2/9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, (-2/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-2/9), (-2/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2/9, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2/9, 0, 0, 2/9, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-2/9), 0, 0, 0, 0, 2/9, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2/9, 0, 0;
    0, 0, 0, 0, 0, (-2/9), 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, (-2/9), 0, 0, 0, 0, 2/9, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, (-2/9), 0, 0, (-2/9), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-2/9), 0, 0, 0, 0, 0, 0;
    (-2/9), (-2/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-2/9);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    8/9, (-1/9), 0, 0, (-14/81), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    (-2/9), (-2/9), 0, 0, (-73/81), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 14/81, 73/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    8/9, (-1/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-14/81), 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-14/81), 0, 0, 0, 0, 0, (-14/81);
    0, 0, 0, 0, 0, 0, 0, 0, (-73/81), 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 14/81, 73/81, 0, 0, 0, 0, 0, 0, 0;
    (-2/9), (-2/9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-73/81), 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-14/81), 0, (-73/81);
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-73/81), 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14/81, 73/81, 0, 0, 0;
    0, 0, 0, 0, 0, 14/81, 0, 0, 0, 73/81, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 14/81, 0, 0, 0, 73/81, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 14/81, 0, 0, 0, 73/81, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 14/81, 0, 0, 0, 73/81, 0, 14/81;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, (-32/81), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 8/81, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 32/81, (-8/81), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-32/81), 0;
    0, 0, 0, 0, 0, 0, 0, 0, (-32/81), 0, 0, 0, 0, 0, (-32/81);
    0, 0, 0, 0, 0, 0, 0, 0, 8/81, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 32/81, (-8/81), 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8/81, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-32/81), 0, 8/81;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8/81, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32/81, (-8/81), 0, 0, 0;
    0, 0, 0, 0, 0, 32/81, 0, 0, 0, (-8/81), 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 32/81, 0, 0, 0, (-8/81), 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 32/81, 0, 0, 0, (-8/81), 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 32/81, 0, 0, 0, (-8/81), 0, 32/81]


def columnReal (k : Fin 6) (j : Fin 15) : Matrix (Fin 4) (Fin 4) ℚ :=
  if j = 0 then -Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02Real k
  else if j = 1 then Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge01Real k
  else
    (diagonalReal k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputMatrixReal j - diagonalImag k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputMatrixImag j) -
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputMatrixReal j * diagonalReal k - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputMatrixImag j * diagonalImag k)

def columnImag (k : Fin 6) (j : Fin 15) : Matrix (Fin 4) (Fin 4) ℚ :=
  if j = 0 then -Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02Imag k
  else if j = 1 then Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge01Imag k
  else
    (diagonalReal k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputMatrixImag j + diagonalImag k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputMatrixReal j) -
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputMatrixReal j * diagonalImag k + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.inputMatrixImag j * diagonalReal k)

theorem diagonal_parts (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts (diagonalReal k) (diagonalImag k) =
      ∑ j : Fin 3, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors (Equiv.refl (Fin 3)) j *
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors (Equiv.refl (Fin 3)) j := by
  have h : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts (diagonalReal k) (diagonalImag k) =
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filteredEntries 0 0 0 k := by
    ext i j : 2
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts, diagonalReal, diagonalImag, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filteredEntries] <;>
      ring
  have hf := Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered_eq_entries (0 : ℝ) 0 0 k
  norm_num only [Complex.ofReal_zero] at hf
  rw [h, ← hf]
  simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.filtered, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.weights,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors, Fin.sum_univ_succ]

theorem column_parts (k : Fin 6) (j : Fin 15) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts (columnReal k j) (columnImag k j) =
      pieceColumn (Equiv.refl (Fin 3)) 0 k j := by
  by_cases h0 : j = 0
  · subst j
    change Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts (-Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02Real k)
      (-Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02Imag k) =
        Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.baseEdge 0 k
    rw [ThreeLevelFullCubePopulation.baseEdge_parts]
    change Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts (-Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02Real k)
      (-Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02Imag k) =
        -Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02Real k)
          (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02Imag k)
    ext i j : 2
    simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts]
    ring
  · by_cases h1 : j = 1
    · subst j
      change Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge01Real k)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge01Imag k) =
          Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.baseEdge 1 k
      exact (ThreeLevelFullCubePopulation.baseEdge_parts 1 k).symm
    · simp only [columnReal, columnImag, pieceColumn, ite_eq_right h0, ite_eq_right h1,
        Matrix.cons_val_zero, diagonalBlock]
      rw [← diagonal_parts]
      change Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts _ _ = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts _ _ * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts _ _ - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts _ _ * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts _ _
      rw [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.parts_mul, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.parts_mul, ← Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_sub]

private theorem source_row_0 :
    (∀ j, zeroSourceReal 0 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 0) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 0) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 0)) ∧
    (∀ j, zeroSourceImag 0 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 0) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 0) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 0)) := by
  decide +kernel

private theorem source_row_1 :
    (∀ j, zeroSourceReal 1 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 1) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 1) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 1)) ∧
    (∀ j, zeroSourceImag 1 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 1) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 1) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 1)) := by
  decide +kernel

private theorem source_row_2 :
    (∀ j, zeroSourceReal 2 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 2) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 2) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 2)) ∧
    (∀ j, zeroSourceImag 2 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 2) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 2) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 2)) := by
  decide +kernel

private theorem source_row_3 :
    (∀ j, zeroSourceReal 3 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 3) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 3) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 3)) ∧
    (∀ j, zeroSourceImag 3 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 3) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 3) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 3)) := by
  decide +kernel

private theorem source_row_4 :
    (∀ j, zeroSourceReal 4 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 4) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 4) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 4)) ∧
    (∀ j, zeroSourceImag 4 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 4) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 4) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 4)) := by
  decide +kernel

private theorem source_row_5 :
    (∀ j, zeroSourceReal 5 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 5) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 5) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 5)) ∧
    (∀ j, zeroSourceImag 5 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 5) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 5) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 5)) := by
  decide +kernel

private theorem source_row_6 :
    (∀ j, zeroSourceReal 6 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 6) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 6) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 6)) ∧
    (∀ j, zeroSourceImag 6 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 6) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 6) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 6)) := by
  decide +kernel

private theorem source_row_7 :
    (∀ j, zeroSourceReal 7 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 7) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 7) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 7)) ∧
    (∀ j, zeroSourceImag 7 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 7) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 7) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 7)) := by
  decide +kernel

private theorem source_row_8 :
    (∀ j, zeroSourceReal 8 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 8) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 8) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 8)) ∧
    (∀ j, zeroSourceImag 8 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 8) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 8) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 8)) := by
  decide +kernel

private theorem source_row_9 :
    (∀ j, zeroSourceReal 9 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 9) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 9) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 9)) ∧
    (∀ j, zeroSourceImag 9 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 9) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 9) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 9)) := by
  decide +kernel

private theorem source_row_10 :
    (∀ j, zeroSourceReal 10 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 10) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 10) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 10)) ∧
    (∀ j, zeroSourceImag 10 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 10) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 10) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 10)) := by
  decide +kernel

private theorem source_row_11 :
    (∀ j, zeroSourceReal 11 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 11) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 11) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 11)) ∧
    (∀ j, zeroSourceImag 11 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 11) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 11) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 11)) := by
  decide +kernel

private theorem source_row_12 :
    (∀ j, zeroSourceReal 12 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 12) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 12) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 12)) ∧
    (∀ j, zeroSourceImag 12 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 12) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 12) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 12)) := by
  decide +kernel

private theorem source_row_13 :
    (∀ j, zeroSourceReal 13 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 13) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 13) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 13)) ∧
    (∀ j, zeroSourceImag 13 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 13) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 13) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 13)) := by
  decide +kernel

private theorem source_row_14 :
    (∀ j, zeroSourceReal 14 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 14) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 14) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 14)) ∧
    (∀ j, zeroSourceImag 14 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 14) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 14) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 14)) := by
  decide +kernel

private theorem source_row_15 :
    (∀ j, zeroSourceReal 15 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 15) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 15) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 15)) ∧
    (∀ j, zeroSourceImag 15 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 15) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 15) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 15)) := by
  decide +kernel

private theorem source_row_16 :
    (∀ j, zeroSourceReal 16 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 16) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 16) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 16)) ∧
    (∀ j, zeroSourceImag 16 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 16) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 16) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 16)) := by
  decide +kernel

private theorem source_row_17 :
    (∀ j, zeroSourceReal 17 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 17) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 17) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 17)) ∧
    (∀ j, zeroSourceImag 17 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 17) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 17) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 17)) := by
  decide +kernel

private theorem source_row_18 :
    (∀ j, zeroSourceReal 18 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 18) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 18) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 18)) ∧
    (∀ j, zeroSourceImag 18 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 18) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 18) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 18)) := by
  decide +kernel

private theorem source_row_19 :
    (∀ j, zeroSourceReal 19 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 19) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 19) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 19)) ∧
    (∀ j, zeroSourceImag 19 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 19) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 19) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 19)) := by
  decide +kernel

private theorem source_row_20 :
    (∀ j, zeroSourceReal 20 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 20) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 20) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 20)) ∧
    (∀ j, zeroSourceImag 20 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 20) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 20) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 20)) := by
  decide +kernel

private theorem source_row_21 :
    (∀ j, zeroSourceReal 21 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 21) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 21) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 21)) ∧
    (∀ j, zeroSourceImag 21 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 21) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 21) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 21)) := by
  decide +kernel

private theorem source_row_22 :
    (∀ j, zeroSourceReal 22 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 22) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 22) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 22)) ∧
    (∀ j, zeroSourceImag 22 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 22) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 22) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 22)) := by
  decide +kernel

private theorem source_row_23 :
    (∀ j, zeroSourceReal 23 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 23) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 23) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 23)) ∧
    (∀ j, zeroSourceImag 23 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 23) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 23) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 23)) := by
  decide +kernel

private theorem source_row_24 :
    (∀ j, zeroSourceReal 24 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 24) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 24) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 24)) ∧
    (∀ j, zeroSourceImag 24 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 24) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 24) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 24)) := by
  decide +kernel

private theorem source_row_25 :
    (∀ j, zeroSourceReal 25 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 25) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 25) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 25)) ∧
    (∀ j, zeroSourceImag 25 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 25) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 25) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 25)) := by
  decide +kernel

private theorem source_row_26 :
    (∀ j, zeroSourceReal 26 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 26) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 26) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 26)) ∧
    (∀ j, zeroSourceImag 26 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 26) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 26) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 26)) := by
  decide +kernel

private theorem source_row_27 :
    (∀ j, zeroSourceReal 27 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 27) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 27) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 27)) ∧
    (∀ j, zeroSourceImag 27 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 27) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 27) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 27)) := by
  decide +kernel

private theorem source_row_28 :
    (∀ j, zeroSourceReal 28 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 28) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 28) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 28)) ∧
    (∀ j, zeroSourceImag 28 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 28) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 28) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 28)) := by
  decide +kernel

private theorem source_row_29 :
    (∀ j, zeroSourceReal 29 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 29) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 29) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 29)) ∧
    (∀ j, zeroSourceImag 29 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 29) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 29) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 29)) := by
  decide +kernel

private theorem source_row_30 :
    (∀ j, zeroSourceReal 30 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 30) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 30) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 30)) ∧
    (∀ j, zeroSourceImag 30 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 30) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 30) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 30)) := by
  decide +kernel

private theorem source_row_31 :
    (∀ j, zeroSourceReal 31 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 31) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 31) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 31)) ∧
    (∀ j, zeroSourceImag 31 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 31) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 31) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 31)) := by
  decide +kernel

private theorem source_row_32 :
    (∀ j, zeroSourceReal 32 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 32) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 32) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 32)) ∧
    (∀ j, zeroSourceImag 32 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 32) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 32) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 32)) := by
  decide +kernel

private theorem source_row_33 :
    (∀ j, zeroSourceReal 33 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 33) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 33) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 33)) ∧
    (∀ j, zeroSourceImag 33 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 33) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 33) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 33)) := by
  decide +kernel

private theorem source_row_34 :
    (∀ j, zeroSourceReal 34 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 34) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 34) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 34)) ∧
    (∀ j, zeroSourceImag 34 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 34) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 34) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 34)) := by
  decide +kernel

private theorem source_row_35 :
    (∀ j, zeroSourceReal 35 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 35) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 35) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 35)) ∧
    (∀ j, zeroSourceImag 35 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 35) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 35) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 35)) := by
  decide +kernel

private theorem source_row_36 :
    (∀ j, zeroSourceReal 36 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 36) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 36) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 36)) ∧
    (∀ j, zeroSourceImag 36 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 36) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 36) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 36)) := by
  decide +kernel

private theorem source_row_37 :
    (∀ j, zeroSourceReal 37 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 37) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 37) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 37)) ∧
    (∀ j, zeroSourceImag 37 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 37) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 37) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 37)) := by
  decide +kernel

private theorem source_row_38 :
    (∀ j, zeroSourceReal 38 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 38) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 38) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 38)) ∧
    (∀ j, zeroSourceImag 38 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 38) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 38) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 38)) := by
  decide +kernel

private theorem source_row_39 :
    (∀ j, zeroSourceReal 39 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 39) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 39) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 39)) ∧
    (∀ j, zeroSourceImag 39 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 39) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 39) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 39)) := by
  decide +kernel

private theorem source_row_40 :
    (∀ j, zeroSourceReal 40 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 40) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 40) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 40)) ∧
    (∀ j, zeroSourceImag 40 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 40) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 40) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 40)) := by
  decide +kernel

private theorem source_row_41 :
    (∀ j, zeroSourceReal 41 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 41) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 41) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 41)) ∧
    (∀ j, zeroSourceImag 41 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 41) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 41) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 41)) := by
  decide +kernel

private theorem source_row_42 :
    (∀ j, zeroSourceReal 42 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 42) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 42) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 42)) ∧
    (∀ j, zeroSourceImag 42 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 42) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 42) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 42)) := by
  decide +kernel

private theorem source_row_43 :
    (∀ j, zeroSourceReal 43 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 43) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 43) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 43)) ∧
    (∀ j, zeroSourceImag 43 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 43) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 43) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 43)) := by
  decide +kernel

private theorem source_row_44 :
    (∀ j, zeroSourceReal 44 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 44) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 44) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 44)) ∧
    (∀ j, zeroSourceImag 44 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 44) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 44) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 44)) := by
  decide +kernel

private theorem source_row_45 :
    (∀ j, zeroSourceReal 45 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 45) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 45) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 45)) ∧
    (∀ j, zeroSourceImag 45 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 45) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 45) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 45)) := by
  decide +kernel

private theorem source_row_46 :
    (∀ j, zeroSourceReal 46 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 46) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 46) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 46)) ∧
    (∀ j, zeroSourceImag 46 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 46) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 46) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 46)) := by
  decide +kernel

private theorem source_row_47 :
    (∀ j, zeroSourceReal 47 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 47) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 47) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 47)) ∧
    (∀ j, zeroSourceImag 47 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 47) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 47) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 47)) := by
  decide +kernel

private theorem source_row_48 :
    (∀ j, zeroSourceReal 48 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 48) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 48) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 48)) ∧
    (∀ j, zeroSourceImag 48 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 48) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 48) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 48)) := by
  decide +kernel

private theorem source_row_49 :
    (∀ j, zeroSourceReal 49 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 49) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 49) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 49)) ∧
    (∀ j, zeroSourceImag 49 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 49) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 49) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 49)) := by
  decide +kernel

private theorem source_row_50 :
    (∀ j, zeroSourceReal 50 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 50) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 50) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 50)) ∧
    (∀ j, zeroSourceImag 50 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 50) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 50) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 50)) := by
  decide +kernel

private theorem source_row_51 :
    (∀ j, zeroSourceReal 51 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 51) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 51) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 51)) ∧
    (∀ j, zeroSourceImag 51 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 51) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 51) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 51)) := by
  decide +kernel

private theorem source_row_52 :
    (∀ j, zeroSourceReal 52 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 52) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 52) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 52)) ∧
    (∀ j, zeroSourceImag 52 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 52) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 52) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 52)) := by
  decide +kernel

private theorem source_row_53 :
    (∀ j, zeroSourceReal 53 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 53) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 53) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 53)) ∧
    (∀ j, zeroSourceImag 53 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 53) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 53) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 53)) := by
  decide +kernel

private theorem source_row_54 :
    (∀ j, zeroSourceReal 54 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 54) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 54) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 54)) ∧
    (∀ j, zeroSourceImag 54 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 54) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 54) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 54)) := by
  decide +kernel

private theorem source_row_55 :
    (∀ j, zeroSourceReal 55 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 55) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 55) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 55)) ∧
    (∀ j, zeroSourceImag 55 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 55) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 55) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 55)) := by
  decide +kernel

private theorem source_row_56 :
    (∀ j, zeroSourceReal 56 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 56) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 56) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 56)) ∧
    (∀ j, zeroSourceImag 56 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 56) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 56) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 56)) := by
  decide +kernel

private theorem source_row_57 :
    (∀ j, zeroSourceReal 57 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 57) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 57) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 57)) ∧
    (∀ j, zeroSourceImag 57 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 57) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 57) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 57)) := by
  decide +kernel

private theorem source_row_58 :
    (∀ j, zeroSourceReal 58 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 58) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 58) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 58)) ∧
    (∀ j, zeroSourceImag 58 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 58) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 58) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 58)) := by
  decide +kernel

private theorem source_row_59 :
    (∀ j, zeroSourceReal 59 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 59) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 59) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 59)) ∧
    (∀ j, zeroSourceImag 59 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 59) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 59) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 59)) := by
  decide +kernel

private theorem source_row_60 :
    (∀ j, zeroSourceReal 60 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 60) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 60) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 60)) ∧
    (∀ j, zeroSourceImag 60 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 60) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 60) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 60)) := by
  decide +kernel

private theorem source_row_61 :
    (∀ j, zeroSourceReal 61 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 61) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 61) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 61)) ∧
    (∀ j, zeroSourceImag 61 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 61) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 61) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 61)) := by
  decide +kernel

private theorem source_row_62 :
    (∀ j, zeroSourceReal 62 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 62) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 62) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 62)) ∧
    (∀ j, zeroSourceImag 62 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 62) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 62) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 62)) := by
  decide +kernel

private theorem source_row_63 :
    (∀ j, zeroSourceReal 63 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 63) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 63) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 63)) ∧
    (∀ j, zeroSourceImag 63 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 63) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 63) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 63)) := by
  decide +kernel

private theorem source_row_64 :
    (∀ j, zeroSourceReal 64 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 64) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 64) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 64)) ∧
    (∀ j, zeroSourceImag 64 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 64) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 64) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 64)) := by
  decide +kernel

private theorem source_row_65 :
    (∀ j, zeroSourceReal 65 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 65) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 65) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 65)) ∧
    (∀ j, zeroSourceImag 65 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 65) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 65) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 65)) := by
  decide +kernel

private theorem source_row_66 :
    (∀ j, zeroSourceReal 66 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 66) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 66) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 66)) ∧
    (∀ j, zeroSourceImag 66 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 66) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 66) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 66)) := by
  decide +kernel

private theorem source_row_67 :
    (∀ j, zeroSourceReal 67 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 67) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 67) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 67)) ∧
    (∀ j, zeroSourceImag 67 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 67) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 67) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 67)) := by
  decide +kernel

private theorem source_row_68 :
    (∀ j, zeroSourceReal 68 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 68) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 68) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 68)) ∧
    (∀ j, zeroSourceImag 68 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 68) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 68) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 68)) := by
  decide +kernel

private theorem source_row_69 :
    (∀ j, zeroSourceReal 69 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 69) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 69) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 69)) ∧
    (∀ j, zeroSourceImag 69 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 69) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 69) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 69)) := by
  decide +kernel

private theorem source_row_70 :
    (∀ j, zeroSourceReal 70 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 70) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 70) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 70)) ∧
    (∀ j, zeroSourceImag 70 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 70) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 70) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 70)) := by
  decide +kernel

private theorem source_row_71 :
    (∀ j, zeroSourceReal 71 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 71) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 71) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 71)) ∧
    (∀ j, zeroSourceImag 71 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 71) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 71) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 71)) := by
  decide +kernel

private theorem source_row_72 :
    (∀ j, zeroSourceReal 72 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 72) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 72) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 72)) ∧
    (∀ j, zeroSourceImag 72 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 72) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 72) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 72)) := by
  decide +kernel

private theorem source_row_73 :
    (∀ j, zeroSourceReal 73 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 73) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 73) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 73)) ∧
    (∀ j, zeroSourceImag 73 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 73) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 73) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 73)) := by
  decide +kernel

private theorem source_row_74 :
    (∀ j, zeroSourceReal 74 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 74) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 74) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 74)) ∧
    (∀ j, zeroSourceImag 74 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 74) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 74) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 74)) := by
  decide +kernel

private theorem source_row_75 :
    (∀ j, zeroSourceReal 75 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 75) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 75) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 75)) ∧
    (∀ j, zeroSourceImag 75 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 75) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 75) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 75)) := by
  decide +kernel

private theorem source_row_76 :
    (∀ j, zeroSourceReal 76 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 76) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 76) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 76)) ∧
    (∀ j, zeroSourceImag 76 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 76) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 76) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 76)) := by
  decide +kernel

private theorem source_row_77 :
    (∀ j, zeroSourceReal 77 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 77) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 77) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 77)) ∧
    (∀ j, zeroSourceImag 77 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 77) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 77) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 77)) := by
  decide +kernel

private theorem source_row_78 :
    (∀ j, zeroSourceReal 78 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 78) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 78) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 78)) ∧
    (∀ j, zeroSourceImag 78 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 78) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 78) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 78)) := by
  decide +kernel

private theorem source_row_79 :
    (∀ j, zeroSourceReal 79 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 79) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 79) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 79)) ∧
    (∀ j, zeroSourceImag 79 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 79) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 79) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 79)) := by
  decide +kernel

private theorem source_row_80 :
    (∀ j, zeroSourceReal 80 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 80) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 80) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 80)) ∧
    (∀ j, zeroSourceImag 80 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 80) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 80) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 80)) := by
  decide +kernel

private theorem source_row_81 :
    (∀ j, zeroSourceReal 81 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 81) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 81) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 81)) ∧
    (∀ j, zeroSourceImag 81 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 81) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 81) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 81)) := by
  decide +kernel

private theorem source_row_82 :
    (∀ j, zeroSourceReal 82 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 82) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 82) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 82)) ∧
    (∀ j, zeroSourceImag 82 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 82) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 82) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 82)) := by
  decide +kernel

private theorem source_row_83 :
    (∀ j, zeroSourceReal 83 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 83) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 83) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 83)) ∧
    (∀ j, zeroSourceImag 83 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 83) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 83) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 83)) := by
  decide +kernel

private theorem source_row_84 :
    (∀ j, zeroSourceReal 84 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 84) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 84) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 84)) ∧
    (∀ j, zeroSourceImag 84 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 84) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 84) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 84)) := by
  decide +kernel

private theorem source_row_85 :
    (∀ j, zeroSourceReal 85 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 85) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 85) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 85)) ∧
    (∀ j, zeroSourceImag 85 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 85) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 85) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 85)) := by
  decide +kernel

private theorem source_row_86 :
    (∀ j, zeroSourceReal 86 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 86) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 86) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 86)) ∧
    (∀ j, zeroSourceImag 86 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 86) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 86) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 86)) := by
  decide +kernel

private theorem source_row_87 :
    (∀ j, zeroSourceReal 87 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 87) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 87) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 87)) ∧
    (∀ j, zeroSourceImag 87 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 87) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 87) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 87)) := by
  decide +kernel

private theorem source_row_88 :
    (∀ j, zeroSourceReal 88 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 88) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 88) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 88)) ∧
    (∀ j, zeroSourceImag 88 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 88) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 88) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 88)) := by
  decide +kernel

private theorem source_row_89 :
    (∀ j, zeroSourceReal 89 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 89) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 89) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 89)) ∧
    (∀ j, zeroSourceImag 89 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 89) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 89) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 89)) := by
  decide +kernel

private theorem source_row_90 :
    (∀ j, zeroSourceReal 90 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 90) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 90) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 90)) ∧
    (∀ j, zeroSourceImag 90 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 90) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 90) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 90)) := by
  decide +kernel

private theorem source_row_91 :
    (∀ j, zeroSourceReal 91 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 91) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 91) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 91)) ∧
    (∀ j, zeroSourceImag 91 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 91) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 91) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 91)) := by
  decide +kernel

private theorem source_row_92 :
    (∀ j, zeroSourceReal 92 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 92) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 92) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 92)) ∧
    (∀ j, zeroSourceImag 92 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 92) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 92) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 92)) := by
  decide +kernel

private theorem source_row_93 :
    (∀ j, zeroSourceReal 93 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 93) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 93) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 93)) ∧
    (∀ j, zeroSourceImag 93 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 93) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 93) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 93)) := by
  decide +kernel

private theorem source_row_94 :
    (∀ j, zeroSourceReal 94 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 94) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 94) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 94)) ∧
    (∀ j, zeroSourceImag 94 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 94) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 94) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 94)) := by
  decide +kernel

private theorem source_row_95 :
    (∀ j, zeroSourceReal 95 j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 95) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 95) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 95)) ∧
    (∀ j, zeroSourceImag 95 j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex 95) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex 95) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex 95)) := by
  decide +kernel

theorem zeroSource_parts :
    (∀ a j, zeroSourceReal a j =
      columnReal (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a)) ∧
    (∀ a j, zeroSourceImag a j =
      columnImag (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) j (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a)) := by
  constructor
  · intro a j
    fin_cases a
    · exact source_row_0.1 j
    · exact source_row_1.1 j
    · exact source_row_2.1 j
    · exact source_row_3.1 j
    · exact source_row_4.1 j
    · exact source_row_5.1 j
    · exact source_row_6.1 j
    · exact source_row_7.1 j
    · exact source_row_8.1 j
    · exact source_row_9.1 j
    · exact source_row_10.1 j
    · exact source_row_11.1 j
    · exact source_row_12.1 j
    · exact source_row_13.1 j
    · exact source_row_14.1 j
    · exact source_row_15.1 j
    · exact source_row_16.1 j
    · exact source_row_17.1 j
    · exact source_row_18.1 j
    · exact source_row_19.1 j
    · exact source_row_20.1 j
    · exact source_row_21.1 j
    · exact source_row_22.1 j
    · exact source_row_23.1 j
    · exact source_row_24.1 j
    · exact source_row_25.1 j
    · exact source_row_26.1 j
    · exact source_row_27.1 j
    · exact source_row_28.1 j
    · exact source_row_29.1 j
    · exact source_row_30.1 j
    · exact source_row_31.1 j
    · exact source_row_32.1 j
    · exact source_row_33.1 j
    · exact source_row_34.1 j
    · exact source_row_35.1 j
    · exact source_row_36.1 j
    · exact source_row_37.1 j
    · exact source_row_38.1 j
    · exact source_row_39.1 j
    · exact source_row_40.1 j
    · exact source_row_41.1 j
    · exact source_row_42.1 j
    · exact source_row_43.1 j
    · exact source_row_44.1 j
    · exact source_row_45.1 j
    · exact source_row_46.1 j
    · exact source_row_47.1 j
    · exact source_row_48.1 j
    · exact source_row_49.1 j
    · exact source_row_50.1 j
    · exact source_row_51.1 j
    · exact source_row_52.1 j
    · exact source_row_53.1 j
    · exact source_row_54.1 j
    · exact source_row_55.1 j
    · exact source_row_56.1 j
    · exact source_row_57.1 j
    · exact source_row_58.1 j
    · exact source_row_59.1 j
    · exact source_row_60.1 j
    · exact source_row_61.1 j
    · exact source_row_62.1 j
    · exact source_row_63.1 j
    · exact source_row_64.1 j
    · exact source_row_65.1 j
    · exact source_row_66.1 j
    · exact source_row_67.1 j
    · exact source_row_68.1 j
    · exact source_row_69.1 j
    · exact source_row_70.1 j
    · exact source_row_71.1 j
    · exact source_row_72.1 j
    · exact source_row_73.1 j
    · exact source_row_74.1 j
    · exact source_row_75.1 j
    · exact source_row_76.1 j
    · exact source_row_77.1 j
    · exact source_row_78.1 j
    · exact source_row_79.1 j
    · exact source_row_80.1 j
    · exact source_row_81.1 j
    · exact source_row_82.1 j
    · exact source_row_83.1 j
    · exact source_row_84.1 j
    · exact source_row_85.1 j
    · exact source_row_86.1 j
    · exact source_row_87.1 j
    · exact source_row_88.1 j
    · exact source_row_89.1 j
    · exact source_row_90.1 j
    · exact source_row_91.1 j
    · exact source_row_92.1 j
    · exact source_row_93.1 j
    · exact source_row_94.1 j
    · exact source_row_95.1 j
  · intro a j
    fin_cases a
    · exact source_row_0.2 j
    · exact source_row_1.2 j
    · exact source_row_2.2 j
    · exact source_row_3.2 j
    · exact source_row_4.2 j
    · exact source_row_5.2 j
    · exact source_row_6.2 j
    · exact source_row_7.2 j
    · exact source_row_8.2 j
    · exact source_row_9.2 j
    · exact source_row_10.2 j
    · exact source_row_11.2 j
    · exact source_row_12.2 j
    · exact source_row_13.2 j
    · exact source_row_14.2 j
    · exact source_row_15.2 j
    · exact source_row_16.2 j
    · exact source_row_17.2 j
    · exact source_row_18.2 j
    · exact source_row_19.2 j
    · exact source_row_20.2 j
    · exact source_row_21.2 j
    · exact source_row_22.2 j
    · exact source_row_23.2 j
    · exact source_row_24.2 j
    · exact source_row_25.2 j
    · exact source_row_26.2 j
    · exact source_row_27.2 j
    · exact source_row_28.2 j
    · exact source_row_29.2 j
    · exact source_row_30.2 j
    · exact source_row_31.2 j
    · exact source_row_32.2 j
    · exact source_row_33.2 j
    · exact source_row_34.2 j
    · exact source_row_35.2 j
    · exact source_row_36.2 j
    · exact source_row_37.2 j
    · exact source_row_38.2 j
    · exact source_row_39.2 j
    · exact source_row_40.2 j
    · exact source_row_41.2 j
    · exact source_row_42.2 j
    · exact source_row_43.2 j
    · exact source_row_44.2 j
    · exact source_row_45.2 j
    · exact source_row_46.2 j
    · exact source_row_47.2 j
    · exact source_row_48.2 j
    · exact source_row_49.2 j
    · exact source_row_50.2 j
    · exact source_row_51.2 j
    · exact source_row_52.2 j
    · exact source_row_53.2 j
    · exact source_row_54.2 j
    · exact source_row_55.2 j
    · exact source_row_56.2 j
    · exact source_row_57.2 j
    · exact source_row_58.2 j
    · exact source_row_59.2 j
    · exact source_row_60.2 j
    · exact source_row_61.2 j
    · exact source_row_62.2 j
    · exact source_row_63.2 j
    · exact source_row_64.2 j
    · exact source_row_65.2 j
    · exact source_row_66.2 j
    · exact source_row_67.2 j
    · exact source_row_68.2 j
    · exact source_row_69.2 j
    · exact source_row_70.2 j
    · exact source_row_71.2 j
    · exact source_row_72.2 j
    · exact source_row_73.2 j
    · exact source_row_74.2 j
    · exact source_row_75.2 j
    · exact source_row_76.2 j
    · exact source_row_77.2 j
    · exact source_row_78.2 j
    · exact source_row_79.2 j
    · exact source_row_80.2 j
    · exact source_row_81.2 j
    · exact source_row_82.2 j
    · exact source_row_83.2 j
    · exact source_row_84.2 j
    · exact source_row_85.2 j
    · exact source_row_86.2 j
    · exact source_row_87.2 j
    · exact source_row_88.2 j
    · exact source_row_89.2 j
    · exact source_row_90.2 j
    · exact source_row_91.2 j
    · exact source_row_92.2 j
    · exact source_row_93.2 j
    · exact source_row_94.2 j
    · exact source_row_95.2 j

noncomputable def zeroSource : Matrix (Fin 96) (Fin 15) ℂ :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts zeroSourceReal zeroSourceImag

theorem zeroSource_eq_sourcePiece :
    zeroSource = sourcePiece (Equiv.refl (Fin 3)) 0 := by
  ext a j : 2
  change Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts zeroSourceReal zeroSourceImag a j = _
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts, zeroSource_parts.1, zeroSource_parts.2, sourcePiece]
  exact congrArg (fun X : Matrix (Fin 4) (Fin 4) ℂ => X (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.rowIndex a) (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.columnIndex a))
    (column_parts (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificateCorner.sourceIndex a) j)

#print axioms diagonal_parts
#print axioms column_parts
#print axioms zeroSource_parts
#print axioms zeroSource_eq_sourcePiece

end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubeCoefficientIncidenceData
