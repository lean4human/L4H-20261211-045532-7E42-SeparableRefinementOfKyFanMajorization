import PartialTraceCap
import OrderedEigenvalueBounds
import PositiveTraceRearrangement

open Matrix
open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder

namespace SeparableKyFan

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem projected_trace_le_capacity
    (E : Matrix (ι × κ) (ι × κ) ℂ) (hE : 0 ≤ E) (hEI : E ≤ 1)
    (P : Matrix ι ι ℂ) (hP : P.IsHermitian) (hPP : P * P = P)
    (r : ℝ) (hr : P.trace = (r : ℂ))
    (B : Matrix κ κ ℂ) (hB : B.PosSemidef) :
    (E * (P ⊗ₖ B)).trace.re ≤
      ∑ j, min r
        ((partialTraceLeft_posSemidef (Matrix.nonneg_iff_posSemidef.mp hE)).isHermitian.eigenvalues₀ j)
        * hB.isHermitian.eigenvalues₀ j := by
  let R := partialTraceLeft E
  let RP := projectedPartialTrace E P
  have hR : R.PosSemidef := partialTraceLeft_posSemidef (Matrix.nonneg_iff_posSemidef.mp hE)
  have hRP : RP.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (projectedPartialTrace_nonneg hE hP hPP)
  have hRcap : (R - RP).PosSemidef :=
    Matrix.le_iff.mp (projectedPartialTrace_le_partialTraceLeft hE hP hPP)
  have hrCap : ((r : ℂ) • (1 : Matrix κ κ ℂ) - RP).PosSemidef := by
    apply Matrix.le_iff.mp
    rw [← hr]
    exact projectedPartialTrace_le_trace_smul_one hEI hP hPP
  rw [trace_mul_kronecker_eq_trace_projectedPartialTrace_mul]
  apply le_trans (trace_mul_re_le_sum_sorted_spectra hRP.isHermitian hB.isHermitian)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right
  · exact le_min (eigenvalues₀_le_of_posSemidef_scalar_sub hRP.isHermitian r hrCap j)
       (eigenvalues₀_le_of_posSemidef_sub hRP.isHermitian hR.isHermitian hRcap j)
  · have hj : 0 ≤ hB.isHermitian.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) j) :=
      hB.eigenvalues_nonneg _
    simpa [Matrix.IsHermitian.eigenvalues] using hj

end SeparableKyFan
